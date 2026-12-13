(*!m2pim+mocka*)

(* ------------------------------------------------------------------------ *
 * MOCKA Modula-2 Source Code Formatter, Version 1.0                        *
 *                                                                          *
 * Copyright (C) 2026 Benjamin Kowarsch                                     *
 *                                                                          *
 * Licensed under the GNU General Public License Ver 2 (GPL2)               *
 *                                                                          *
 * This utility program was created with the aid of Google Gemini           *
 * ------------------------------------------------------------------------ *)

MODULE Formatter;


(* Modula-2 Source Code Formatter *)

(* Reformats a given Modula-2 source file with given indentation.

   It replaces synonyms '~', '&' and '<>' with NOT, AND and '#',
   and it converts any octal literals to hexadecimal literals.
   TAB is expanded, CRLF replaced with LF, FF passed through.
   Any other control codes are stripped out.
   
   Usage: Formatter filename [indentation]
   
   Valid indentation values are 1 to 8, default is 2.
   The original file is saved with file suffix .OLD *)

FROM SYSTEM IMPORT BYTE, ADR;
FROM InOut IMPORT WriteString, WriteLn;
FROM ByteIO IMPORT File, OpenInput, OpenOutput, Close, GetByte, PutByte, Done;
FROM Arguments IMPORT ArgTable, GetArgs;
FROM libc IMPORT rename;
FROM Strings IMPORT Assign, Append, Length;

CONST
  MaxTokLen = 4096;
  MaxStack = 256;
  MinIndent = 1;
  MaxIndent = 8;
  DefaultIndent = 2;
  MaxLineLen = 80;
  UseCRLF = FALSE;
  NUL = CHR(0);
  TAB = CHR(9);
  LF = CHR(10);
  FF = CHR(12);
  CR = CHR(13);
  DEL = CHR(7FH);

TYPE
  TokKind = (
    tkEOF, tkIdent, tkKeyword, tkNumber, tkString,
    tkLParen, tkRParen, tkLBrack, tkRBrack, tkLBrace, tkRBrace,
    tkSemi, tkComma, tkDot, tkRange, tkCaret, tkColon, tkAssign,
    tkBar, tkOp, tkComment, tkNewline, tkFormFeed
    );
  Token = RECORD
    kind : TokKind;
    text : ARRAY[0 .. MaxTokLen - 1] OF CHAR;
  END; (* RECORD *)

VAR
  inFile : File;
  outFile : File;
  inName : ARRAY[0 .. 255] OF CHAR;
  indentStep : CARDINAL;
  curChar : CHAR;
  hasChar : BOOLEAN;
  hasPushback : BOOLEAN;
  pushbackChar : CHAR;
  inCol : CARDINAL;
  outCol : CARDINAL;
  wrapIndent : INTEGER;
  lastBreakCol : CARDINAL;
  pendingSpaces : CARDINAL;


(* Formatting State *)
  indentLevel : INTEGER;
  atLineStart : BOOLEAN;
  prevTok : Token;
  prevTok2 : Token;
  curTok : Token;


(* Scope stack:
     'M'=Module, 'P'=Proc, 'I'=If, 'C'=Case, 'V'=VariantCaseInRecord,
     'W'=While, 'F'=For, 'L'=Loop, 'H'=With, 'R'=Record, 'U'=Repeat *)
  scopeStack : ARRAY[0 .. MaxStack - 1] OF CHAR;
  scopeTop : INTEGER;


(* Context flags *)
  inDefModule : BOOLEAN;
  inProcHeader : BOOLEAN;
  inImport : BOOLEAN;
  inCaseHeader : BOOLEAN;
  afterEndLine : BOOLEAN;
  endScopeKind : CHAR;
  pendingComment : Token;
  hasEndComment : BOOLEAN;
  parenDepth : INTEGER;


(* --- Character Reader & Sanitizer --- *)

PROCEDURE NextChar;
VAR
  b : BYTE;
  raw : CHAR;

BEGIN
  IF hasPushback THEN
    curChar := pushbackChar;
    hasChar := TRUE;
    hasPushback := FALSE;
    RETURN;
  END; (* IF *)
  IF pendingSpaces > 0 THEN
    DEC(pendingSpaces);
    curChar := ' ';
    hasChar := TRUE;
    INC(inCol);
    RETURN;
  END; (* IF *)
  LOOP
    GetByte(inFile, b);
    IF NOT Done() THEN
      hasChar := FALSE;
      RETURN;
    END; (* IF *)
    raw := CHAR(b);
    IF raw = TAB THEN
      (* Expand TAB to spaces using indentStep as tab-stop width *)
      pendingSpaces := (indentStep - ((inCol - 1) MOD indentStep))
        - 1;
      curChar := ' ';
      hasChar := TRUE;
      INC(inCol);
      RETURN;
    ELSIF (raw = LF) OR (raw = FF) THEN
      (* Pass LF and Form Feed through; reset column *)
      curChar := raw;
      hasChar := TRUE;
      inCol := 1;
      RETURN;
    ELSIF (raw >= ' ') AND (raw # DEL) THEN
      (* Printable character *)
      curChar := raw;
      hasChar := TRUE;
      INC(inCol);
      RETURN;
    END; (* IF *)


    (* All other control characters are stripped *)
  END; (* LOOP *)
END NextChar;


PROCEDURE UnreadChar(ch : CHAR);
BEGIN
  pushbackChar := ch;
  hasPushback := TRUE;
END UnreadChar;


PROCEDURE WriteCh(ch : CHAR);
BEGIN
  PutByte(outFile, BYTE(ch));
END WriteCh;


(* --- String Helpers --- *)

PROCEDURE StrEqual(a, b : ARRAY OF CHAR) : BOOLEAN;
VAR i : CARDINAL;

BEGIN
  i := 0;
  WHILE (i <= HIGH(a)) AND (i <= HIGH(b)) AND (a[i] # NUL)
    AND (b[i] # NUL) DO
    IF a[i] # b[i] THEN
      RETURN FALSE
    END; (* IF *)
    INC(i);
  END; (* WHILE *)
  RETURN ((i > HIGH(a)) OR (a[i] = NUL)) AND ((i > HIGH(b))
    OR (b[i] = NUL));
END StrEqual;


PROCEDURE IsAlpha(ch : CHAR) : BOOLEAN;
BEGIN
  RETURN ((ch >= 'A') AND (ch <= 'Z')) OR ((ch >= 'a')
    AND (ch <= 'z')) OR (ch = '_');
END IsAlpha;


PROCEDURE IsDigit(ch : CHAR) : BOOLEAN;
BEGIN
  RETURN (ch >= '0') AND (ch <= '9');
END IsDigit;


PROCEDURE IsHexDigit(ch : CHAR) : BOOLEAN;
BEGIN
  RETURN IsDigit(ch) OR ((ch >= 'A') AND (ch <= 'F'));
END IsHexDigit;


PROCEDURE IsKeyword(VAR s : ARRAY OF CHAR) : BOOLEAN;
BEGIN
  RETURN StrEqual(s, "AND") OR StrEqual(s, "ARRAY")
    OR StrEqual(s, "BEGIN") OR StrEqual(s, "BY") OR StrEqual(s, "CASE")
    OR StrEqual(s, "CONST") OR StrEqual(s, "DEFINITION")
    OR StrEqual(s, "DIV") OR StrEqual(s, "DO") OR StrEqual(s, "ELSE")
    OR StrEqual(s, "ELSIF") OR StrEqual(s, "END") OR StrEqual(s, "EXIT")
    OR StrEqual(s, "EXPORT") OR StrEqual(s, "FOR") OR StrEqual(s,
    "FOREIGN") OR StrEqual(s, "FROM") OR StrEqual(s, "IF")
    OR StrEqual(s, "IMPLEMENTATION") OR StrEqual(s, "IMPORT")
    OR StrEqual(s, "IN") OR StrEqual(s, "LOOP") OR StrEqual(s, "MOD")
    OR StrEqual(s, "MODULE") OR StrEqual(s, "NOT") OR StrEqual(s, "OF")
    OR StrEqual(s, "OR") OR StrEqual(s, "POINTER") OR StrEqual(s,
    "PRIVATE") OR StrEqual(s, "PROCEDURE") OR StrEqual(s, "QUALIFIED")
    OR StrEqual(s, "RECORD") OR StrEqual(s, "REPEAT")
    OR StrEqual(s, "RETURN") OR StrEqual(s, "SET") OR StrEqual(s, "THEN")
    OR StrEqual(s, "TO") OR StrEqual(s, "TYPE") OR StrEqual(s, "UNTIL")
    OR StrEqual(s, "VAR") OR StrEqual(s, "WHILE") OR StrEqual(s, "WITH");
END IsKeyword;


(* --- Lexer --- *)

PROCEDURE AppendChar(VAR tok : Token; VAR idx : CARDINAL; ch : CHAR);
BEGIN
  IF idx < MaxTokLen - 1 THEN
    tok.text[idx] := ch;
    INC(idx);
    tok.text[idx] := NUL;
  END; (* IF *)
END AppendChar;


PROCEDURE ReadComment(VAR tok : Token);
VAR
  depth : CARDINAL;
  idx : CARDINAL;

BEGIN
  tok.kind := tkComment;
  idx := 0;
  AppendChar(tok, idx, '(');
  AppendChar(tok, idx, '*');
  NextChar;
  depth := 1;
  WHILE hasChar AND (depth > 0) DO
    IF curChar = '(' THEN
      NextChar;
      IF hasChar AND (curChar = '*') THEN
        AppendChar(tok, idx, '(');
        AppendChar(tok, idx, '*');
        INC(depth);
        NextChar;
      ELSE
        AppendChar(tok, idx, '(');
      END; (* IF *)
    ELSIF curChar = '*' THEN
      NextChar;
      IF hasChar AND (curChar = ')') THEN
        AppendChar(tok, idx, '*');
        AppendChar(tok, idx, ')');
        DEC(depth);
        NextChar;
      ELSE
        AppendChar(tok, idx, '*');
      END; (* IF *)
    ELSE
      AppendChar(tok, idx, curChar);
      NextChar;
    END; (* IF *)
  END; (* WHILE *)
END ReadComment;


PROCEDURE OctalToHexToken(VAR tok : Token; isChar : BOOLEAN);
VAR
  i, len, d : CARDINAL;
  val : LONGCARD;
  nibbles : ARRAY[0 .. 15] OF CHAR;
  nCount : CARDINAL;
  idx : CARDINAL;

BEGIN
  val := 0;
  len := 0;
  WHILE (tok.text[len] # NUL) AND (tok.text[len] # 'B')
    AND (tok.text[len] # 'C') DO
    d := ORD(tok.text[len]) - ORD('0');
    val := val * 8 + LONGCARD(d);
    INC(len);
  END; (* WHILE *)
  nCount := 0;
  REPEAT
    d := CARDINAL(val MOD 16);
    IF d < 10 THEN
      nibbles[nCount] := CHR(ORD('0') + d);
    ELSE
      nibbles[nCount] := CHR(ORD('A') + (d - 10));
    END; (* IF *)
    INC(nCount);
    val := val DIV 16;
  UNTIL val = 0;
  idx := 0;
  tok.text[0] := NUL;
  IF isChar THEN
    AppendChar(tok, idx, 'C');
    AppendChar(tok, idx, 'H');
    AppendChar(tok, idx, 'R');
    AppendChar(tok, idx, '(');
  END; (* IF *)
  IF nibbles[nCount - 1] >= 'A' THEN
    AppendChar(tok, idx, '0');
  END; (* IF *)
  FOR i := nCount TO 1 BY -1 DO
    AppendChar(tok, idx, nibbles[i - 1]);
  END; (* FOR *)
  AppendChar(tok, idx, 'H');
  IF isChar THEN
    AppendChar(tok, idx, ')');
    tok.kind := tkIdent;
  ELSE
    tok.kind := tkNumber;
  END; (* IF *)
END OctalToHexToken;


PROCEDURE GetToken(VAR tok : Token);
VAR
  idx : CARDINAL;
  quote : CHAR;

BEGIN
  tok.text[0] := NUL;
  idx := 0;
  WHILE hasChar AND (curChar = ' ') DO
    NextChar;
  END; (* WHILE *)
  IF NOT hasChar THEN
    tok.kind := tkEOF;
    RETURN;
  END; (* IF *)
  IF curChar = LF THEN
    tok.kind := tkNewline;
    AppendChar(tok, idx, LF);
    NextChar;
    RETURN;
  END; (* IF *)
  IF curChar = FF THEN
    tok.kind := tkFormFeed;
    AppendChar(tok, idx, FF);
    NextChar;
    RETURN;
  END; (* IF *)


  (* Identifier or Keyword *)
  IF IsAlpha(curChar) THEN
    WHILE hasChar AND (IsAlpha(curChar) OR IsDigit(curChar)) DO
      AppendChar(tok, idx, curChar);
      NextChar;
    END; (* WHILE *)
    IF IsKeyword(tok.text) THEN
      tok.kind := tkKeyword;
    ELSE
      tok.kind := tkIdent;
    END; (* IF *)
    RETURN;
  END; (* IF *)


  (* Number: Decimal, Hex (...H), Octal (...B -> ...H), Octal Char (...C -> *)
  (*CHR(...H)), Real *)
  IF IsDigit(curChar) THEN
    tok.kind := tkNumber;
    WHILE hasChar AND (IsHexDigit(curChar) OR (curChar
      = 'H')) DO
      AppendChar(tok, idx, curChar);
      NextChar;
    END; (* WHILE *)
    IF (idx >= 2) AND (tok.text[idx - 1] = 'B') THEN
      OctalToHexToken(tok, FALSE);
      RETURN;
    ELSIF (idx >= 2) AND (tok.text[idx - 1] = 'C') THEN
      OctalToHexToken(tok, TRUE);
      RETURN;
    END; (* IF *)
    IF hasChar AND (curChar = '.') THEN
      NextChar;
      IF hasChar AND (curChar = '.') THEN
        UnreadChar('.');
        curChar := '.';
        hasChar := TRUE;
      ELSE
        AppendChar(tok, idx, '.');
        WHILE hasChar AND (IsDigit(curChar) OR (curChar
          = 'E') OR (curChar = '+') OR (curChar = '-')) DO
          AppendChar(tok, idx, curChar);
          NextChar;
        END; (* WHILE *)
      END; (* IF *)
    END; (* IF *)
    RETURN;
  END; (* IF *)


  (* String Literal *)
  IF (curChar = '"') OR (curChar = "'") THEN
    tok.kind := tkString;
    quote := curChar;
    AppendChar(tok, idx, curChar);
    NextChar;
    WHILE hasChar AND (curChar # quote) AND (curChar
      >= ' ') DO
      AppendChar(tok, idx, curChar);
      NextChar;
    END; (* WHILE *)
    IF hasChar AND (curChar = quote) THEN
      AppendChar(tok, idx, curChar);
      NextChar;
    END; (* IF *)
    RETURN;
  END; (* IF *)


  (* Punctuation, Operators, & Legacy Synonym Normalization (~, &, <>) *)
  CASE curChar OF
    '(' :
    NextChar;
    IF hasChar AND (curChar = '*') THEN
      ReadComment(tok);
    ELSE
      tok.kind := tkLParen;
      AppendChar(tok, idx, '(');
    END; (* IF *)
  | ')' : tok.kind := tkRParen;
    AppendChar(tok, idx, ')');
    NextChar;
  | '[' : tok.kind := tkLBrack;
    AppendChar(tok, idx, '[');
    NextChar;
  | ']' : tok.kind := tkRBrack;
    AppendChar(tok, idx, ']');
    NextChar;
  | '{' : tok.kind := tkLBrace;
    AppendChar(tok, idx, '{');
    NextChar;
  | '}' : tok.kind := tkRBrace;
    AppendChar(tok, idx, '}');
    NextChar;
  | ';' : tok.kind := tkSemi;
    AppendChar(tok, idx, ';');
    NextChar;
  | ',' : tok.kind := tkComma;
    AppendChar(tok, idx, ',');
    NextChar;
  | '^' : tok.kind := tkCaret;
    AppendChar(tok, idx, '^');
    NextChar;
  | '|' : tok.kind := tkBar;
    AppendChar(tok, idx, '|');
    NextChar;
  | '~' :
    tok.kind := tkKeyword;
    Assign(tok.text, "NOT");
    NextChar;
  | '&' :
    tok.kind := tkKeyword;
    Assign(tok.text, "AND");
    NextChar;
  | '.' :
    NextChar;
    IF hasChar AND (curChar = '.') THEN
      tok.kind := tkRange;
      AppendChar(tok, idx, '.');
      AppendChar(tok, idx, '.');
      NextChar;
    ELSE
      tok.kind := tkDot;
      AppendChar(tok, idx, '.');
    END; (* IF *)
  | ':' :
    NextChar;
    IF hasChar AND (curChar = '=') THEN
      tok.kind := tkAssign;
      AppendChar(tok, idx, ':');
      AppendChar(tok, idx, '=');
      NextChar;
    ELSE
      tok.kind := tkColon;
      AppendChar(tok, idx, ':');
    END; (* IF *)
  | '<' :
    NextChar;
    IF hasChar AND (curChar = '>') THEN
      tok.kind := tkOp;
      AppendChar(tok, idx, '#');
      NextChar;
    ELSIF hasChar AND (curChar = '=') THEN
      tok.kind := tkOp;
      AppendChar(tok, idx, '<');
      AppendChar(tok, idx, '=');
      NextChar;
    ELSE
      tok.kind := tkOp;
      AppendChar(tok, idx, '<');
    END; (* IF *)
  | '>' :
    NextChar;
    tok.kind := tkOp;
    AppendChar(tok, idx, '>');
    IF hasChar AND (curChar = '=') THEN
      AppendChar(tok, idx, curChar);
      NextChar;
    END; (* IF *)
  ELSE
    tok.kind := tkOp;
    AppendChar(tok, idx, curChar);
    NextChar;
  END; (* CASE *)
END GetToken;


(* --- Scope & Output Helpers --- *)

PROCEDURE PushScope(kind : CHAR);
BEGIN
  IF scopeTop < MaxStack - 1 THEN
    INC(scopeTop);
    scopeStack[scopeTop] := kind;
  END; (* IF *)
END PushScope;


PROCEDURE PopScope() : CHAR;
BEGIN
  IF scopeTop >= 0 THEN
    DEC(scopeTop);
    RETURN scopeStack[scopeTop + 1];
  END; (* IF *)
  RETURN 'M';
END PopScope;


PROCEDURE TopScope() : CHAR;
BEGIN
  IF scopeTop >= 0 THEN
    RETURN scopeStack[scopeTop];
  END; (* IF *)
  RETURN 'M';
END TopScope;


PROCEDURE EmitNewline;
BEGIN
  IF NOT atLineStart THEN
    IF UseCRLF THEN
      WriteCh(CR);
    END; (* IF *)
    WriteCh(LF);
    atLineStart := TRUE;
    afterEndLine := FALSE;
    hasEndComment := FALSE;
    outCol := 1;
    wrapIndent := 0;
  END; (* IF *)
END EmitNewline;


PROCEDURE EmitIndent(level : INTEGER);
VAR i, spaces : INTEGER;

BEGIN
  IF level < 0 THEN
    level := 0
  END; (* IF *)
  spaces := level * INTEGER(indentStep);
  FOR i := 1 TO spaces DO
    WriteCh(' ');
  END; (* FOR *)
  outCol := CARDINAL(spaces) + 1;
END EmitIndent;


PROCEDURE EmitText(VAR s : ARRAY OF CHAR);
VAR i : CARDINAL;

BEGIN
  i := 0;
  WHILE (i <= HIGH(s)) AND (s[i] # NUL) DO
    WriteCh(s[i]);
    INC(i);
    INC(outCol);
  END; (* WHILE *)
  atLineStart := FALSE;
END EmitText;


PROCEDURE EmitScopeEndComment(kind : CHAR);
VAR label : ARRAY[0 .. 15] OF CHAR;

BEGIN
  IF (kind = 'P') OR (kind = 'M') THEN
    RETURN;
  END; (* IF *)
  IF hasEndComment THEN
    WriteCh(' ');
    EmitText(pendingComment.text);
    hasEndComment := FALSE;
    RETURN;
  END; (* IF *)
  CASE kind OF
    'I' : Assign(label, " (* IF *)");
  | 'C' : Assign(label, " (* CASE *)");
  | 'W' : Assign(label, " (* WHILE *)");
  | 'F' : Assign(label, " (* FOR *)");
  | 'L' : Assign(label, " (* LOOP *)");
  | 'H' : Assign(label, " (* WITH *)");
  | 'R' : Assign(label, " (* RECORD *)");
  ELSE
    RETURN;
  END; (* CASE *)
  EmitText(label);
END EmitScopeEndComment;


PROCEDURE EmitWrappedComment(VAR s : ARRAY OF CHAR; indentLv : INTEGER);
VAR
  i, len, wordEnd : CARDINAL;
  hasNL : BOOLEAN;
  firstOnLine : BOOLEAN;

BEGIN
  len := Length(s);
  hasNL := FALSE;
  FOR i := 0 TO len - 1 DO
    IF s[i] = LF THEN
      hasNL := TRUE
    END; (* IF *)
  END; (* FOR *)


  (* Leave multi-line box comments untouched; wrap long single-line comments *)
  IF hasNL OR ((outCol + len) <= MaxLineLen) OR (len
    < 6) THEN
    EmitText(s);
    RETURN;
  END; (* IF *)
  firstOnLine := TRUE;
  i := 0;
  LOOP
    IF (i >= len) OR (s[i] = NUL) THEN
      EXIT;
    END; (* IF *)
    IF (i + 1 < len) AND (s[i] = '*') AND (s[i + 1] = ')') THEN
      EXIT;
    END; (* IF *)
    IF s[i] = ' ' THEN
      INC(i);
    ELSE
      wordEnd := i;
      WHILE (wordEnd < len) AND (s[wordEnd] # ' ')
        AND NOT ((wordEnd + 1 < len) AND (s[wordEnd]
        = '*') AND (s[wordEnd + 1] = ')')) DO
        INC(wordEnd);
      END; (* WHILE *)
      IF (NOT firstOnLine) AND ((outCol + 1 + (wordEnd
        - i)) > MaxLineLen - 3) THEN
        WriteCh(' ');
        WriteCh('*');
        WriteCh(')');
        atLineStart := FALSE;
        EmitNewline;
        EmitIndent(indentLv);
        WriteCh('(');
        WriteCh('*');
        outCol := outCol + 2;
        firstOnLine := TRUE;
      END; (* IF *)
      IF NOT firstOnLine THEN
        WriteCh(' ');
        INC(outCol);
      END; (* IF *)
      WHILE i < wordEnd DO
        WriteCh(s[i]);
        INC(i);
        INC(outCol);
      END; (* WHILE *)
      firstOnLine := FALSE;
      atLineStart := FALSE;
    END; (* IF *)
  END; (* LOOP *)
  WriteCh(' ');
  WriteCh('*');
  WriteCh(')');
  outCol := outCol + 3;
  atLineStart := FALSE;
END EmitWrappedComment;


(* --- Spacing Rules --- *)

PROCEDURE IsUnarySign(prev, cur : Token) : BOOLEAN;
BEGIN
  IF (cur.kind # tkOp) OR ((NOT StrEqual(cur.text, "-"))
    AND (NOT StrEqual(cur.text, "+"))) THEN
    RETURN FALSE;
  END; (* IF *)
  RETURN (prev.kind = tkNewline) OR (prev.kind = tkLParen)
    OR (prev.kind = tkLBrack) OR (prev.kind = tkComma)
    OR (prev.kind = tkAssign) OR (prev.kind = tkOp)
    OR ((prev.kind = tkKeyword) AND (StrEqual(prev.text, "BY")
    OR StrEqual(prev.text, "TO") OR StrEqual(prev.text, "OF")
    OR StrEqual(prev.text, "RETURN") OR StrEqual(prev.text, "IF")
    OR StrEqual(prev.text, "ELSIF") OR StrEqual(prev.text, "WHILE")
    OR StrEqual(prev.text, "UNTIL") OR StrEqual(prev.text, "CASE")));
END IsUnarySign;


PROCEDURE NeedsSpaceBetween(prev, cur : Token) : BOOLEAN;
BEGIN
  IF (cur.kind = tkNewline) OR (cur.kind = tkFormFeed) THEN
    RETURN FALSE
  END; (* IF *)
  IF (prev.kind = tkComment) OR (cur.kind = tkComment) THEN
    RETURN TRUE;
  END; (* IF *)
  IF inImport AND (cur.kind = tkOp) AND StrEqual(cur.text, "+") THEN
    RETURN FALSE;
  END; (* IF *)


  (* Keep unary +/- attached to its operand, e.g. BY -1 *)
  IF IsUnarySign(prevTok2, prev) AND ((cur.kind = tkNumber)
    OR (cur.kind = tkIdent) OR (cur.kind = tkLParen)) THEN
    RETURN FALSE;
  END; (* IF *)
  IF cur.kind = tkSemi THEN
    RETURN FALSE
  END; (* IF *)
  IF (cur.kind = tkLBrack) OR (prev.kind = tkLBrack) THEN
    RETURN FALSE
  END; (* IF *)
  IF cur.kind = tkRBrack THEN
    RETURN FALSE
  END; (* IF *)
  IF (cur.kind = tkLParen) AND (prev.kind = tkIdent) THEN
    RETURN FALSE
  END; (* IF *)
  IF cur.kind = tkRParen THEN
    RETURN FALSE
  END; (* IF *)
  IF prev.kind = tkLParen THEN
    RETURN FALSE
  END; (* IF *)
  IF (cur.kind = tkDot) OR (prev.kind = tkDot) THEN
    RETURN FALSE
  END; (* IF *)
  IF (cur.kind = tkCaret) OR (prev.kind = tkCaret) THEN
    RETURN FALSE
  END; (* IF *)
  IF cur.kind = tkComma THEN
    RETURN FALSE
  END; (* IF *)
  RETURN TRUE;
END NeedsSpaceBetween;


PROCEDURE IsBreakBeforeTok(prev, cur : Token) : BOOLEAN;
BEGIN
  (* Break BEFORE boolean/relational/arithmetic operators so they lead the *)
  (*continuation line *)
  IF (cur.kind = tkKeyword) AND (StrEqual(cur.text, "AND")
    OR StrEqual(cur.text, "OR") OR StrEqual(cur.text, "DIV")
    OR StrEqual(cur.text, "MOD") OR StrEqual(cur.text, "IN")) THEN
    RETURN TRUE;
  END; (* IF *)
  IF (cur.kind = tkOp) AND (NOT IsUnarySign(prev, cur)) THEN
    RETURN TRUE;
  END; (* IF *)
  RETURN FALSE;
END IsBreakBeforeTok;


(* --- Main Formatter Loop --- *)

(* --- Main Formatter Loop --- *)

PROCEDURE FormatFile;
VAR
  effectiveIndent : INTEGER;
  isSectionKw : BOOLEAN;
  blankLines : CARDINAL;
  decAfterEnd : BOOLEAN;
  followsProcHeader : BOOLEAN;
  inExpr : BOOLEAN;
  commentIndent : INTEGER;

BEGIN
  indentLevel := 0;
  scopeTop := -1;
  atLineStart := TRUE;
  inDefModule := FALSE;
  inProcHeader := FALSE;
  inImport := FALSE;
  inCaseHeader := FALSE;
  afterEndLine := FALSE;
  endScopeKind := 'M';
  hasEndComment := FALSE;
  parenDepth := 0;
  blankLines := 0;
  decAfterEnd := FALSE;
  outCol := 1;
  wrapIndent := 0;
  followsProcHeader := FALSE;
  inExpr := FALSE;
  prevTok.kind := tkNewline;
  prevTok.text[0] := NUL;
  prevTok2 := prevTok;
  GetToken(curTok);
  WHILE curTok.kind # tkEOF DO
    IF curTok.kind = tkNewline THEN
      IF afterEndLine AND (prevTok.kind # tkSemi) AND (prevTok.kind
        # tkDot) THEN
        (* Wait briefly in case ';' follows on the next line *)
      ELSIF NOT atLineStart THEN
        IF NOT IsBreakBeforeTok(prevTok2, prevTok) THEN
          EmitNewline;
          IF inExpr OR (parenDepth > 0) THEN
            wrapIndent := 1;
          END; (* IF *)
          blankLines := 0;
          prevTok2 := prevTok;
          prevTok := curTok;
        END; (* IF *)
      ELSIF prevTok.kind = tkNewline THEN
        IF blankLines < 1 THEN
          IF UseCRLF THEN
            WriteCh(CR)
          END; (* IF *)
          WriteCh(LF);
          INC(blankLines);
        END; (* IF *)
      END; (* IF *)
    ELSIF curTok.kind = tkFormFeed THEN
      IF afterEndLine THEN
        EmitScopeEndComment(endScopeKind);
        IF decAfterEnd AND (indentLevel > 0) THEN
          DEC(indentLevel);
          decAfterEnd := FALSE;
        END; (* IF *)
      END; (* IF *)
      EmitNewline;
      WriteCh(FF);
      atLineStart := TRUE;
      blankLines := 0;
      prevTok2 := prevTok;
      prevTok.kind := tkNewline;
    ELSIF curTok.kind = tkComment THEN
      IF afterEndLine THEN
        IF (endScopeKind # 'P') AND (endScopeKind # 'M') THEN
          IF (prevTok.kind = tkSemi) OR (prevTok.kind
            = tkDot) THEN
            WriteCh(' ');
            EmitText(curTok.text);
            IF decAfterEnd AND (indentLevel > 0) THEN
              DEC(indentLevel);
              decAfterEnd := FALSE;
            END; (* IF *)
            EmitNewline;
            blankLines := 0;
            prevTok2 := prevTok;
            prevTok.kind := tkNewline;
          ELSE
            pendingComment := curTok;
            hasEndComment := TRUE;
          END; (* IF *)
        END; (* IF *)
      ELSE
        IF scopeTop <= 0 THEN
          commentIndent := indentLevel;
        ELSE
          commentIndent := indentLevel + 1;
        END; (* IF *)
        IF atLineStart THEN
          IF (scopeTop >= 0) AND (prevTok.kind = tkSemi) THEN
            IF UseCRLF THEN
              WriteCh(CR)
            END; (* IF *)
            WriteCh(LF);
            IF UseCRLF THEN
              WriteCh(CR)
            END; (* IF *)
            WriteCh(LF);
          END; (* IF *)
          EmitIndent(commentIndent);
        ELSIF NeedsSpaceBetween(prevTok, curTok) THEN
          WriteCh(' ');
          INC(outCol);
        END; (* IF *)
        EmitWrappedComment(curTok.text, commentIndent);
        blankLines := 0;
        prevTok2 := prevTok;
        prevTok := curTok;
      END; (* IF *)
    ELSE
      IF afterEndLine THEN
        IF (curTok.kind # tkSemi) AND (curTok.kind # tkDot)
          AND NOT ((prevTok.kind = tkKeyword) AND StrEqual(prevTok.text,
          "END")
          AND (curTok.kind = tkIdent)) THEN
          EmitScopeEndComment(endScopeKind);
          IF decAfterEnd AND (indentLevel > 0) THEN
            DEC(indentLevel);
            decAfterEnd := FALSE;
          END; (* IF *)
          EmitNewline;
          blankLines := 0;
        END; (* IF *)
      END; (* IF *)


      (* 1. Pre-token line breaks *)
      IF (curTok.kind = tkKeyword) AND StrEqual(curTok.text, "BEGIN") THEN
        inExpr := FALSE;
        EmitNewline;
        IF (NOT followsProcHeader) AND (blankLines = 0) THEN
          IF UseCRLF THEN
            WriteCh(CR)
          END; (* IF *)
          WriteCh(LF);
        END; (* IF *)
      ELSIF (curTok.kind = tkKeyword) AND StrEqual(curTok.text, "ELSE") THEN
        inExpr := FALSE;
        EmitNewline;
      ELSIF (curTok.kind = tkKeyword) AND (NOT inProcHeader)
        AND (StrEqual(curTok.text, "CONST") OR StrEqual(curTok.text,
        "TYPE") OR StrEqual(curTok.text, "VAR")) THEN
        inExpr := FALSE;
        EmitNewline;
        IF (NOT followsProcHeader) AND (blankLines = 0) THEN
          IF UseCRLF THEN
            WriteCh(CR)
          END; (* IF *)
          WriteCh(LF);
        END; (* IF *)
      ELSIF (curTok.kind = tkKeyword) AND StrEqual(curTok.text,
        "PROCEDURE") AND (parenDepth = 0) THEN
        inExpr := FALSE;
        EmitNewline;
        IF NOT followsProcHeader THEN
          IF (prevTok.kind = tkComment) OR ((prevTok.kind
            = tkNewline) AND (prevTok2.kind = tkComment)) THEN
            IF blankLines < 1 THEN
              IF UseCRLF THEN
                WriteCh(CR)
              END; (* IF *)
              WriteCh(LF);
            END; (* IF *)
          ELSE
            WHILE blankLines < 2 DO
              IF UseCRLF THEN
                WriteCh(CR)
              END; (* IF *)
              WriteCh(LF);
              INC(blankLines);
            END; (* WHILE *)
          END; (* IF *)
        END; (* IF *)
      ELSIF (curTok.kind = tkBar) AND ((TopScope() = 'C')
        OR (TopScope() = 'V')) THEN
        inExpr := FALSE;
        EmitNewline;
      END; (* IF *)
      followsProcHeader := FALSE;


      (* 2. Adjust indentation BEFORE printing PROCEDURE or closing block *)
      (*tokens *)
      IF curTok.kind = tkKeyword THEN
        IF StrEqual(curTok.text, "PROCEDURE") AND (parenDepth
          = 0) THEN
          IF TopScope() = 'P' THEN
            INC(indentLevel);
          END; (* IF *)
        ELSIF StrEqual(curTok.text, "END") THEN
          inExpr := FALSE;
          IF TopScope() = 'V' THEN
            endScopeKind := PopScope();
            IF indentLevel > 0 THEN
              DEC(indentLevel);
            END; (* IF *)
          END; (* IF *)
          endScopeKind := PopScope();
          IF endScopeKind = 'P' THEN
            decAfterEnd := (TopScope() = 'P');
          ELSIF endScopeKind = 'M' THEN
            indentLevel := 0;
            decAfterEnd := FALSE;
          ELSE
            decAfterEnd := TRUE;
          END; (* IF *)
          EmitNewline;
          afterEndLine := TRUE;
          hasEndComment := FALSE;
        ELSIF StrEqual(curTok.text, "ELSIF") OR StrEqual(curTok.text,
          "ELSE") THEN
          inExpr := FALSE;
          EmitNewline;
        ELSIF StrEqual(curTok.text, "UNTIL") THEN
          inExpr := TRUE;
          endScopeKind := PopScope();
          decAfterEnd := TRUE;
          EmitNewline;
        END; (* IF *)
      END; (* IF *)


      (* Soft line-wrap check with lookahead margin *)
      IF (NOT atLineStart) AND (NOT afterEndLine) AND (curTok.kind
        # tkSemi) AND (curTok.kind # tkRParen) THEN
        IF (IsBreakBeforeTok(prevTok, curTok) AND ((outCol
          + 1 + Length(curTok.text) + 26) > MaxLineLen))
          OR ((prevTok.kind = tkComma) AND (parenDepth
          > 0) AND ((outCol + 1 + Length(curTok.text)
          + 6) > MaxLineLen)) THEN
          IF UseCRLF THEN
            WriteCh(CR);
          END; (* IF *)
          WriteCh(LF);
          atLineStart := TRUE;
          outCol := 1;
          wrapIndent := 1;
        END; (* IF *)
      END; (* IF *)


      (* 3. Emit indentation or inter-token space *)
      IF atLineStart THEN
        IF (curTok.kind = tkKeyword) AND (StrEqual(curTok.text, "FOREIGN")
          OR StrEqual(curTok.text, "DEFINITION") OR StrEqual(curTok.text,
          "IMPLEMENTATION") OR StrEqual(curTok.text, "MODULE"))
          AND (scopeTop < 0) THEN
          effectiveIndent := 0;
        ELSIF (curTok.kind = tkBar) AND ((TopScope()
          = 'C') OR (TopScope() = 'V')) THEN
          effectiveIndent := indentLevel;
        ELSE
          isSectionKw := (curTok.kind = tkKeyword)
            AND (StrEqual(curTok.text, "FROM") OR StrEqual(curTok.text,
            "IMPORT") OR StrEqual(curTok.text, "CONST")
            OR StrEqual(curTok.text, "TYPE") OR StrEqual(curTok.text,
            "VAR") OR StrEqual(curTok.text, "PROCEDURE")
            OR StrEqual(curTok.text, "BEGIN") OR StrEqual(curTok.text,
            "END") OR StrEqual(curTok.text, "ELSIF")
            OR StrEqual(curTok.text, "ELSE") OR StrEqual(curTok.text,
            "UNTIL"));
          IF isSectionKw AND (NOT inProcHeader) THEN
            effectiveIndent := indentLevel;
          ELSE
            IF inExpr THEN
              wrapIndent := 1;
            END; (* IF *)
            effectiveIndent := indentLevel + 1 + wrapIndent;
          END; (* IF *)
        END; (* IF *)
        EmitIndent(effectiveIndent);
      ELSE
        IF NeedsSpaceBetween(prevTok, curTok) THEN
          WriteCh(' ');
          INC(outCol);
        END; (* IF *)
      END; (* IF *)


      (* 4. Emit the token itself *)
      EmitText(curTok.text);
      blankLines := 0;


      (* Track parentheses *)
      IF curTok.kind = tkLParen THEN
        INC(parenDepth);
      END; (* IF *)
      IF curTok.kind = tkRParen THEN
        IF parenDepth > 0 THEN
          DEC(parenDepth);
        END; (* IF *)
      END; (* IF *)


      (* 5. Post-token state updates & forced line breaks *)
      IF curTok.kind = tkKeyword THEN
        IF StrEqual(curTok.text, "DEFINITION") AND (scopeTop
          < 0) THEN
          inDefModule := TRUE;
        ELSIF StrEqual(curTok.text, "MODULE") THEN
          IF scopeTop < 0 THEN
            PushScope('M');
            indentLevel := 0;
          END; (* IF *)
        ELSIF StrEqual(curTok.text, "FROM") OR StrEqual(curTok.text,
          "IMPORT") THEN
          inImport := TRUE;
        ELSIF StrEqual(curTok.text, "PROCEDURE") AND (parenDepth
          = 0) THEN
          IF NOT inDefModule THEN
            PushScope('P');
            inProcHeader := TRUE;
          END; (* IF *)
        ELSIF StrEqual(curTok.text, "BEGIN") THEN
          inExpr := FALSE;
          EmitNewline;
        ELSIF StrEqual(curTok.text, "ELSIF") THEN
          inExpr := TRUE;
          IF indentLevel > 0 THEN
            DEC(indentLevel);
          END; (* IF *)
        ELSIF StrEqual(curTok.text, "ELSE") THEN
          inExpr := FALSE;
          EmitNewline;
        ELSIF StrEqual(curTok.text, "THEN") THEN
          inExpr := FALSE;
          INC(indentLevel);
          EmitNewline;
        ELSIF StrEqual(curTok.text, "DO") THEN
          inExpr := FALSE;
          INC(indentLevel);
          EmitNewline;
        ELSIF StrEqual(curTok.text, "IF") THEN
          inExpr := TRUE;
          PushScope('I');
        ELSIF StrEqual(curTok.text, "WHILE") THEN
          inExpr := TRUE;
          PushScope('W');
        ELSIF StrEqual(curTok.text, "FOR") THEN
          inExpr := TRUE;
          PushScope('F');
        ELSIF StrEqual(curTok.text, "WITH") THEN
          inExpr := TRUE;
          PushScope('H');
        ELSIF StrEqual(curTok.text, "RETURN") THEN
          inExpr := TRUE;
        ELSIF StrEqual(curTok.text, "LOOP") THEN
          inExpr := FALSE;
          PushScope('L');
          INC(indentLevel);
          EmitNewline;
        ELSIF StrEqual(curTok.text, "REPEAT") THEN
          inExpr := FALSE;
          PushScope('U');
          INC(indentLevel);
          EmitNewline;
        ELSIF StrEqual(curTok.text, "RECORD") THEN
          inExpr := FALSE;
          PushScope('R');
          INC(indentLevel);
          EmitNewline;
        ELSIF StrEqual(curTok.text, "CASE") THEN
          inExpr := TRUE;
          IF TopScope() = 'R' THEN
            PushScope('V');
          ELSE
            PushScope('C');
          END; (* IF *)
          inCaseHeader := TRUE;
        ELSIF StrEqual(curTok.text, "OF") AND inCaseHeader THEN
          inExpr := FALSE;
          inCaseHeader := FALSE;
          INC(indentLevel);
          EmitNewline;
        END; (* IF *)
      ELSIF curTok.kind = tkAssign THEN
        inExpr := TRUE;
      ELSIF curTok.kind = tkSemi THEN
        inImport := FALSE;
        inExpr := FALSE;
        IF inProcHeader AND (parenDepth = 0) THEN
          inProcHeader := FALSE;
          followsProcHeader := TRUE;
        END; (* IF *)
        IF afterEndLine THEN
          EmitScopeEndComment(endScopeKind);
          EmitNewline;
        ELSIF parenDepth = 0 THEN
          EmitNewline;
        END; (* IF *)
        IF decAfterEnd AND (indentLevel > 0) THEN
          DEC(indentLevel);
          decAfterEnd := FALSE;
        END; (* IF *)
      ELSIF curTok.kind = tkDot THEN
        IF afterEndLine THEN
          EmitNewline;
        END; (* IF *)
      END; (* IF *)
      prevTok2 := prevTok;
      prevTok := curTok;
    END; (* IF *)
    GetToken(curTok);
  END; (* WHILE *)
  IF afterEndLine THEN
    EmitScopeEndComment(endScopeKind);
  END; (* IF *)
  EmitNewline;
END FormatFile;


(* --- CLI Argument Helper --- *)

PROCEDURE ParseCard(VAR s : ARRAY OF CHAR; VAR val : CARDINAL) : BOOLEAN;
VAR
  i, digit : CARDINAL;

BEGIN
  i := 0;
  val := 0;
  IF (i > HIGH(s)) OR (s[0] = NUL) THEN
    RETURN FALSE;
  END; (* IF *)
  WHILE (i <= HIGH(s)) AND (s[i] # NUL) DO
    IF (s[i] < '0') OR (s[i] > '9') THEN
      RETURN FALSE;
    END; (* IF *)
    digit := CARDINAL(ORD(s[i]) - ORD('0'));
    IF val > (MAX(CARDINAL) - digit) DIV 10 THEN
      RETURN FALSE;
    END; (* IF *)
    val := val * 10 + digit;
    INC(i);
  END; (* WHILE *)
  RETURN TRUE;
END ParseCard;


(* --- Entry Point --- *)

VAR
  argc : SHORTCARD;
  argv : ArgTable;
  bakName : ARRAY[0 .. 255] OF CHAR;
  renameOk : BOOLEAN;

BEGIN
  GetArgs(argc, argv);
  IF (argc < 2) OR (argc > 3) THEN
    WriteString("Usage: Formatter <filename> [indent]");
    WriteLn;
    HALT;
  END; (* IF *)
  Assign(inName, argv^[1]^);
  IF (argc = 3) AND ParseCard(argv^[2]^, indentStep)
    AND (indentStep >= MinIndent) AND (indentStep <= MaxIndent) THEN
    (* Use parsed indentStep *)
  ELSE
    indentStep := DefaultIndent;
  END; (* IF *)


(* Rename original file to <filename>.OLD before formatting in place *)
  Assign(bakName, inName);
  Append(bakName, ".OLD");
  IF rename(ADR(inName), ADR(bakName)) # 0 THEN
    WriteString("Error: cannot rename ");
    WriteString(inName);
    WriteString(" to ");
    WriteString(bakName);
    WriteLn;
    HALT;
  END; (* IF *)
  OpenInput(inFile, bakName);
  IF NOT Done() THEN
    WriteString("Error: cannot open ");
    WriteString(bakName);
    WriteLn;
    HALT;
  END; (* IF *)
  OpenOutput(outFile, inName);
  IF NOT Done() THEN
    Close(inFile);
    WriteString("Error: cannot create ");
    WriteString(inName);
    WriteLn;
    HALT;
  END; (* IF *)
  hasPushback := FALSE;
  inCol := 1;
  pendingSpaces := 0;
  NextChar;
  FormatFile;
  Close(inFile);
  Close(outFile);
  WriteString("re-formatted file : ");
  WriteString(inName);
  WriteLn;
  WriteString("original saved as : ");
  WriteString(bakName);
  WriteLn;
END Formatter.
