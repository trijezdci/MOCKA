(*!m2pim+mocka*)

(* ------------------------------------------------------------------------ *
 * MOCKA Modula-2 Source Code Delouser, Version 1.4                         *
 *                                                                          *
 * Copyright (C) 2026 Benjamin Kowarsch                                     *
 *                                                                          *
 * Licensed under the GNU General Public License Ver 2 (GPL2)               *
 * ------------------------------------------------------------------------ *)

MODULE Delouser;

(* Modula-2 Legacy Source Code Converter *)

(* Scrubs removed & simple deprecated PIM3 features ("lice"):
   - Replaces '~', '&' and '<>' with NOT, AND and '#'
   - Converts octal literals (...B) to hex literals (...H)
   - Converts octal char literals (...C) to CHR(...H)
   - Converts TRUNC(expr) to VAL(CARDINAL, expr)
   - Converts FLOAT(expr) to VAL(REAL, expr)
   - Converts unqualified built-in type casts Type(expr) to
     SYSTEM.CAST(Type, expr) and inserts IMPORT SYSTEM; if not imported

   Counts remaining deprecated features ("ticks") that require manual work:
   - Local MODULE declarations (candidates for external PRIVATE TO modules)
   - Qualified SYSTEM type casts (SYSTEM.WORD(x), SYSTEM.BYTE(x), SYSTEM.ADDRESS(x))

   Preserves existing whitespace, comments, and formatting.
   
   Usage: Delouser filename
   
   The original file is saved with file suffix .OLD *)

FROM SYSTEM IMPORT BYTE, ADR;
FROM InOut IMPORT WriteString, WriteCard, WriteLn;
FROM ByteIO IMPORT File, OpenInput, OpenOutput, Close, GetByte, PutByte, Done;
FROM Arguments IMPORT ArgTable, GetArgs;
FROM libc IMPORT rename;
FROM Strings IMPORT Assign, Append;

CONST
  MaxTokLen = 4096;
  NUL       = CHR(0);
  DEL       = CHR(7FH);

TYPE
  TokKind =
    ( tkEOF, tkSpace, tkIdent, tkNumber, tkString,
      tkComment, tkReplacedWord, tkLParen, tkSemi, tkDot, tkOther );

  PendingKind =
    ( pkNone, pkFloat, pkTrunc, pkCastType );

  Token = RECORD
    kind : TokKind;
    text : ARRAY [0..MaxTokLen-1] OF CHAR;
  END;

VAR
  inFile           : File;
  outFile          : File;
  inName           : ARRAY [0..255] OF CHAR;
  bakName          : ARRAY [0..255] OF CHAR;
  curChar          : CHAR;
  hasChar          : BOOLEAN;
  hasPushback      : BOOLEAN;
  pushbackChar     : CHAR;

  liceCount        : CARDINAL;
  tickCount        : CARDINAL;
  seenTopMod       : BOOLEAN;
  needSystemImport : BOOLEAN;
  hasSystemImport  : BOOLEAN;

(* --- Character Reader & Writer --- *)

PROCEDURE NextChar;
VAR
  b : BYTE;
BEGIN
  IF hasPushback THEN
    curChar := pushbackChar;
    hasChar := TRUE;
    hasPushback := FALSE;
    RETURN;
  END;

  GetByte(inFile, b);
  IF NOT Done() THEN
    hasChar := FALSE;
    RETURN;
  END;
  curChar := CHAR(b);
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

PROCEDURE EmitText(s : ARRAY OF CHAR);
VAR i : CARDINAL;
BEGIN
  i := 0;
  WHILE (i <= HIGH(s)) AND (s[i] # NUL) DO
    WriteCh(s[i]);
    INC(i);
  END;
END EmitText;

(* --- String & Character Helpers --- *)

PROCEDURE StrEqual(a, b : ARRAY OF CHAR) : BOOLEAN;
VAR i : CARDINAL;
BEGIN
  i := 0;
  WHILE (i <= HIGH(a)) AND (i <= HIGH(b)) AND (a[i] # NUL) AND (b[i] # NUL) DO
    IF a[i] # b[i] THEN RETURN FALSE END;
    INC(i);
  END;
  RETURN ((i > HIGH(a)) OR (a[i] = NUL)) AND ((i > HIGH(b)) OR (b[i] = NUL));
END StrEqual;

PROCEDURE IsAlpha(ch : CHAR) : BOOLEAN;
BEGIN
  RETURN ((ch >= 'A') AND (ch <= 'Z')) OR ((ch >= 'a') AND (ch <= 'z')) OR (ch = '_');
END IsAlpha;

PROCEDURE IsDigit(ch : CHAR) : BOOLEAN;
BEGIN
  RETURN (ch >= '0') AND (ch <= '9');
END IsDigit;

PROCEDURE IsHexDigit(ch : CHAR) : BOOLEAN;
BEGIN
  RETURN IsDigit(ch) OR ((ch >= 'A') AND (ch <= 'F'));
END IsHexDigit;

PROCEDURE IsWhitespace(ch : CHAR) : BOOLEAN;
BEGIN
  RETURN (ch <= ' ') OR (ch = DEL);
END IsWhitespace;

PROCEDURE IsConvertibleCastType(VAR s : ARRAY OF CHAR) : BOOLEAN;
BEGIN
  RETURN StrEqual(s, "INTEGER") OR StrEqual(s, "CARDINAL") OR
         StrEqual(s, "SHORTINT") OR StrEqual(s, "SHORTCARD") OR
         StrEqual(s, "LONGINT") OR StrEqual(s, "LONGCARD") OR
         StrEqual(s, "REAL") OR StrEqual(s, "LONGREAL") OR
         StrEqual(s, "CHAR") OR StrEqual(s, "BOOLEAN") OR
         StrEqual(s, "BITSET") OR StrEqual(s, "PROC") OR
         StrEqual(s, "BYTE") OR StrEqual(s, "WORD") OR StrEqual(s, "ADDRESS");
END IsConvertibleCastType;

PROCEDURE IsQualifiedTickType(VAR s : ARRAY OF CHAR) : BOOLEAN;
BEGIN
  RETURN StrEqual(s, "BYTE") OR StrEqual(s, "WORD") OR StrEqual(s, "ADDRESS");
END IsQualifiedTickType;

PROCEDURE AppendChar(VAR tok : Token; VAR idx : CARDINAL; ch : CHAR);
BEGIN
  IF idx < MaxTokLen - 1 THEN
    tok.text[idx] := ch;
    INC(idx);
    tok.text[idx] := NUL;
  END;
END AppendChar;

PROCEDURE ReadComment(VAR tok : Token);
VAR
  depth : CARDINAL;
  idx   : CARDINAL;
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
      END;
    ELSIF curChar = '*' THEN
      NextChar;
      IF hasChar AND (curChar = ')') THEN
        AppendChar(tok, idx, '*');
        AppendChar(tok, idx, ')');
        DEC(depth);
        NextChar;
      ELSE
        AppendChar(tok, idx, '*');
      END;
    ELSE
      AppendChar(tok, idx, curChar);
      NextChar;
    END;
  END;
END ReadComment;

PROCEDURE OctalToHexToken(VAR tok : Token; isChar : BOOLEAN);
VAR
  i, len, d : CARDINAL;
  val       : LONGCARD;
  nibbles   : ARRAY [0..15] OF CHAR;
  nCount    : CARDINAL;
  idx       : CARDINAL;
BEGIN
  val := 0;
  len := 0;
  WHILE (tok.text[len] # NUL) AND (tok.text[len] # 'B') AND (tok.text[len] # 'C') DO
    d := ORD(tok.text[len]) - ORD('0');
    val := val * 8 + LONGCARD(d);
    INC(len);
  END;

  nCount := 0;
  REPEAT
    d := CARDINAL(val MOD 16);
    IF d < 10 THEN
      nibbles[nCount] := CHR(ORD('0') + d);
    ELSE
      nibbles[nCount] := CHR(ORD('A') + (d - 10));
    END;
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
  END;

  IF nibbles[nCount - 1] >= 'A' THEN
    AppendChar(tok, idx, '0');
  END;

  FOR i := nCount TO 1 BY -1 DO
    AppendChar(tok, idx, nibbles[i - 1]);
  END;
  AppendChar(tok, idx, 'H');

  IF isChar THEN
    AppendChar(tok, idx, ')');
    tok.kind := tkIdent;
  ELSE
    tok.kind := tkNumber;
  END;
END OctalToHexToken;

PROCEDURE GetToken(VAR tok : Token);
VAR
  idx   : CARDINAL;
  quote : CHAR;
BEGIN
  tok.text[0] := NUL;
  idx := 0;

  IF NOT hasChar THEN
    tok.kind := tkEOF;
    RETURN;
  END;

  (* preserve whitespace *)
  IF IsWhitespace(curChar) THEN
    tok.kind := tkSpace;
    WHILE hasChar AND IsWhitespace(curChar) DO
      AppendChar(tok, idx, curChar);
      NextChar;
    END;
    RETURN;
  END;

  (* identifier or resword *)
  IF IsAlpha(curChar) THEN
    tok.kind := tkIdent;
    WHILE hasChar AND (IsAlpha(curChar) OR IsDigit(curChar)) DO
      AppendChar(tok, idx, curChar);
      NextChar;
    END;

    IF StrEqual(tok.text, "MODULE") THEN
      IF seenTopMod THEN
        (* local module detected -> tick *)
        INC(tickCount);
      ELSE
        seenTopMod := TRUE;
      END;
    END;
    RETURN;
  END;

  (* Number: 0x... Hex, Decimal, ...H Hex, ...B Octal, ...C Octal Char, Real *)
  IF IsDigit(curChar) THEN
    tok.kind := tkNumber;
    IF curChar = '0' THEN
      AppendChar(tok, idx, curChar);
      NextChar;
      IF hasChar AND (curChar = 'x') THEN
        AppendChar(tok, idx, 'x');
        NextChar;
        WHILE hasChar AND IsHexDigit(curChar) DO
          AppendChar(tok, idx, curChar);
          NextChar;
        END;
        RETURN;
      END;
    END;

    WHILE hasChar AND (IsHexDigit(curChar) OR (curChar = 'H')) DO
      AppendChar(tok, idx, curChar);
      NextChar;
    END;

    IF (idx >= 2) AND (tok.text[idx - 1] = 'B') THEN
      (* in Delouser.mod, keep INC(liceCount) and OctalToHexToken(tok, FALSE) here;
         in Formatter.mod, simply RETURN *)
      ...
    ELSIF (idx >= 2) AND (tok.text[idx - 1] = 'C') THEN
      (* in Delouser.mod, keep INC(liceCount) and OctalToHexToken(tok, TRUE) here;
         in Formatter.mod, simply RETURN *)
      ...
    END;

    IF hasChar AND (curChar = '.') THEN
      NextChar;
      IF hasChar AND (curChar = '.') THEN
        UnreadChar('.');
        curChar := '.';
        hasChar := TRUE;
      ELSE
        AppendChar(tok, idx, '.');
        WHILE hasChar AND (IsDigit(curChar)
          OR (curChar = 'E') OR (curChar = '+') OR (curChar = '-')) DO
          AppendChar(tok, idx, curChar);
          NextChar;
        END;
      END;
    END;
    RETURN;
  END;

(* string Literal *)
  IF (curChar = '"') OR (curChar = "'") THEN
    tok.kind := tkString;
    quote := curChar;
    AppendChar(tok, idx, curChar);
    NextChar;
    WHILE hasChar AND (curChar # quote) AND (curChar >= ' ') DO
      AppendChar(tok, idx, curChar);
      NextChar;
    END;
    IF hasChar AND (curChar = quote) THEN
      AppendChar(tok, idx, curChar);
      NextChar;
    END;
    RETURN;
  END;

  (* comments & synonyms *)
  CASE curChar OF
    '(' :
      NextChar;
      IF hasChar AND (curChar = '*') THEN
        ReadComment(tok);
      ELSE
        tok.kind := tkLParen;
        AppendChar(tok, idx, '(');
      END;
  | ';' :
      tok.kind := tkSemi;
      AppendChar(tok, idx, ';');
      NextChar;
  | '.' :
      tok.kind := tkDot;
      AppendChar(tok, idx, '.');
      NextChar;
  | '~' :
      INC(liceCount);
      tok.kind := tkReplacedWord;
      Assign(tok.text, "NOT");
      NextChar;
  | '&' :
      INC(liceCount);
      tok.kind := tkReplacedWord;
      Assign(tok.text, "AND");
      NextChar;
  | '<' :
      NextChar;
      IF hasChar AND (curChar = '>') THEN
        INC(liceCount);
        tok.kind := tkOther;
        AppendChar(tok, idx, '#');
        NextChar;
      ELSE
        tok.kind := tkOther;
        AppendChar(tok, idx, '<');
      END;
  ELSE
    tok.kind := tkOther;
    AppendChar(tok, idx, curChar);
    NextChar;
  END;
END GetToken;

PROCEDURE NeedsSpace(prev, cur : Token) : BOOLEAN;
BEGIN
  IF (prev.kind = tkSpace) OR (cur.kind = tkSpace) OR
     (prev.kind = tkEOF) OR (cur.kind = tkEOF) THEN
    RETURN FALSE;
  END;
  IF (prev.kind = tkReplacedWord) AND ((cur.kind = tkIdent) OR (cur.kind = tkNumber)) THEN
    RETURN TRUE;
  END;
  IF (cur.kind = tkReplacedWord) AND ((prev.kind = tkIdent) OR (prev.kind = tkNumber)) THEN
    RETURN TRUE;
  END;
  RETURN FALSE;
END NeedsSpace;


PROCEDURE RunPass(writeOutput, injectSysImport : BOOLEAN);
VAR
  prevNonSpace  : Token;
  prevNonSpace2 : Token;
  prevTok       : Token;
  curTok        : Token;
  pendingKind   : PendingKind;
  pendingTok    : Token;
  pendingSpace  : ARRAY [0..MaxTokLen-1] OF CHAR;
  hasPendingSp  : BOOLEAN;
  consumedLParen: BOOLEAN;
  inUnqualImp   : BOOLEAN;
  inModHeader   : BOOLEAN;
  headerDone    : BOOLEAN;
BEGIN
  liceCount := 0;
  tickCount := 0;
  seenTopMod := FALSE;
  hasPushback := FALSE;
  pendingKind := pkNone;
  pendingTok.kind := tkEOF;
  pendingTok.text[0] := NUL;
  pendingSpace[0] := NUL;
  hasPendingSp := FALSE;
  inUnqualImp := FALSE;
  inModHeader := FALSE;
  headerDone := FALSE;

  IF NOT writeOutput THEN
    needSystemImport := FALSE;
    hasSystemImport := FALSE;
  END;

  NextChar;

  prevNonSpace.kind := tkEOF;
  prevNonSpace.text[0] := NUL;
  prevNonSpace2 := prevNonSpace;
  prevTok := prevNonSpace;

  GetToken(curTok);
  WHILE curTok.kind # tkEOF DO
    consumedLParen := FALSE;

    IF pendingKind # pkNone THEN
      IF curTok.kind = tkSpace THEN
        Assign(pendingSpace, curTok.text);
        hasPendingSp := TRUE;
        prevTok := curTok;
        consumedLParen := TRUE;
      ELSIF curTok.kind = tkLParen THEN
        INC(liceCount);
        IF pendingKind = pkCastType THEN
          needSystemImport := TRUE;
        END;
        IF writeOutput THEN
          CASE pendingKind OF
            pkFloat    : EmitText("VAL(REAL, ");
          | pkTrunc    : EmitText("VAL(CARDINAL, ");
          | pkCastType : EmitText("SYSTEM.CAST(");
                         EmitText(pendingTok.text);
                         EmitText(", ");
          ELSE
          END;
        END;
        pendingKind := pkNone;
        hasPendingSp := FALSE;
        consumedLParen := TRUE;
        prevNonSpace2 := prevNonSpace;
        prevNonSpace := curTok;
        prevTok := curTok;
      ELSE
        (* not a cast/call -> flush original identifier and any buffered space *)
        IF writeOutput THEN
          EmitText(pendingTok.text);
          IF hasPendingSp THEN
            EmitText(pendingSpace);
          END;
        END;
        pendingKind := pkNone;
        hasPendingSp := FALSE;
      END;
    END;

    IF NOT consumedLParen THEN
      IF (curTok.kind = tkIdent) AND (prevNonSpace.kind # tkDot) AND
         (StrEqual(curTok.text, "FLOAT") OR StrEqual(curTok.text, "TRUNC")) THEN
        IF writeOutput AND NeedsSpace(prevTok, curTok) THEN
          WriteCh(' ');
        END;
        IF StrEqual(curTok.text, "FLOAT") THEN
          pendingKind := pkFloat;
        ELSE
          pendingKind := pkTrunc;
        END;
        pendingTok := curTok;
        prevNonSpace2 := prevNonSpace;
        prevNonSpace := curTok;
        prevTok := curTok;
      ELSIF (curTok.kind = tkIdent) AND (prevNonSpace.kind # tkDot) AND
            IsConvertibleCastType(curTok.text) THEN
        IF writeOutput AND NeedsSpace(prevTok, curTok) THEN
          WriteCh(' ');
        END;
        pendingKind := pkCastType;
        pendingTok := curTok;
        prevNonSpace2 := prevNonSpace;
        prevNonSpace := curTok;
        prevTok := curTok;
      ELSE
        (* track top-level module header (including PRIVATE TO ...) & IMPORT SYSTEM; *)
        IF (curTok.kind = tkIdent) AND StrEqual(curTok.text, "MODULE")
          AND (NOT headerDone) THEN
          inModHeader := TRUE;
        ELSIF headerDone AND (curTok.kind = tkIdent)
          AND StrEqual(curTok.text, "IMPORT") AND
              (prevNonSpace.kind = tkSemi) THEN
          inUnqualImp := TRUE;
        ELSIF inUnqualImp AND (curTok.kind = tkIdent)
          AND StrEqual(curTok.text, "SYSTEM") THEN
          hasSystemImport := TRUE;
        ELSIF curTok.kind = tkSemi THEN
          inUnqualImp := FALSE;
        END;

        (* qualified SYSTEM.BYTE(x), SYSTEM.WORD(x), SYSTEM.ADDRESS(x) -> tick *)
        IF (curTok.kind = tkLParen) AND (prevNonSpace.kind = tkIdent) AND
           (prevNonSpace2.kind = tkDot) AND IsQualifiedTickType(prevNonSpace.text) THEN
          INC(tickCount);
        END;

        IF writeOutput THEN
          IF NeedsSpace(prevTok, curTok) THEN
            WriteCh(' ');
          END;
          EmitText(curTok.text);

          (* insert IMPORT SYSTEM; right after top-level module header ';' *)
          IF inModHeader AND (curTok.kind = tkSemi) THEN
            inModHeader := FALSE;
            headerDone := TRUE;
            IF injectSysImport THEN
              WriteCh(CHR(10));
              EmitText("IMPORT SYSTEM;");
            END;
          END;
        ELSIF inModHeader AND (curTok.kind = tkSemi) THEN
          inModHeader := FALSE;
          headerDone := TRUE;
        END;

        IF (curTok.kind # tkSpace) AND (curTok.kind # tkComment) THEN
          prevNonSpace2 := prevNonSpace;
          prevNonSpace := curTok;
        END;
        prevTok := curTok;
      END;
    END;

    GetToken(curTok);
  END;

  (* flush any trailing pending identifier at EOF *)
  IF pendingKind # pkNone THEN
    IF writeOutput THEN
      EmitText(pendingTok.text);
      IF hasPendingSp THEN
        EmitText(pendingSpace);
      END;
    END;
  END;
END RunPass;

PROCEDURE WritePestCount(count : CARDINAL; singular, plural : ARRAY OF CHAR);
BEGIN
  WriteCard(count, 1);
  WriteString(" ");
  IF count = 1 THEN
    WriteString(singular);
  ELSE
    WriteString(plural);
  END;
END WritePestCount;

(* --- Entry Point --- *)

VAR
  argc : SHORTCARD;
  argv : ArgTable;
BEGIN
  GetArgs(argc, argv);

  IF argc # 2 THEN
    WriteString("Usage: Delouser <filename>");
    WriteLn;
    HALT;
  END;

  Assign(inName, argv^[1]^);

  (* Pass 1: inspect original file and count lice & ticks *)
  OpenInput(inFile, inName);
  IF NOT Done() THEN
    WriteString("Error: cannot open ");
    WriteString(inName);
    WriteLn;
    HALT;
  END;

  RunPass(FALSE, FALSE);
  Close(inFile);

  WritePestCount(liceCount, "louse", "lice");
  WriteString(" found");
  IF liceCount > 0 THEN
    WriteString(", scrubbing ...");
  END;
  WriteLn;

  IF liceCount = 0 THEN
    WriteString("0 lice removed, ");
    WritePestCount(tickCount, "tick", "ticks");
    IF tickCount = 1 THEN
      WriteString(" remains");
    ELSE
      WriteString(" remain");
    END;
    WriteLn;
    HALT;
  END;

  (* rename original file to <filename>.OLD before scrubbing in place *)
  Assign(bakName, inName);
  Append(bakName, ".OLD");
  IF rename(ADR(inName), ADR(bakName)) # 0 THEN
    WriteString("Error: cannot rename ");
    WriteString(inName);
    WriteString(" to ");
    WriteString(bakName);
    WriteLn;
    HALT;
  END;

  OpenInput(inFile, bakName);
  IF NOT Done() THEN
    WriteString("Error: cannot open ");
    WriteString(bakName);
    WriteLn;
    HALT;
  END;

  OpenOutput(outFile, inName);
  IF NOT Done() THEN
    Close(inFile);
    WriteString("Error: cannot create ");
    WriteString(inName);
    WriteLn;
    HALT;
  END;

  (* Pass 2: scrub lice and write clean file *)
  RunPass(TRUE, needSystemImport AND (NOT hasSystemImport));

  Close(inFile);
  Close(outFile);

  WritePestCount(liceCount, "louse", "lice");
  WriteString(" removed, ");
  WritePestCount(tickCount, "tick", "ticks");
  IF tickCount = 1 THEN
    WriteString(" remains");
  ELSE
    WriteString(" remain");
  END;
  WriteLn;
  WriteString("deloused file written to   : "); WriteString(inName); WriteLn;
  WriteString("original file preserved as : "); WriteString(bakName); WriteLn;
END Delouser.
