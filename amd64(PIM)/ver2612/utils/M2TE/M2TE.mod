(*!m2pim+mocka*)

(* ------------------------------------------------------------------------ *
 * MOCKA Modula-2 Template Engine, Version 1.2                              *
 *                                                                          *
 * Copyright (C) 2026 Benjamin Kowarsch                                     *
 *                                                                          *
 * Licensed under the GNU General Public License Ver 2 (GPL2)               *
 * ------------------------------------------------------------------------ *)

MODULE M2TE;

(* Modula-2 Template Engine *)


(* -------------------------------------------------------------------------
   Synopsis:

   Expands placeholders <# Ident #> in a template file using key = value
   definitions from a parameter file, strips /* ... */ template comments,
   and prepends a (*$GENERATED ... *) pragma to the output file.

   Usage:

   m2te library-filename template-name

   Examples:

   m2te IntegerStack.def Stacks
   => reads key/value list from IntegerStack.def.args
   => reads template from Stacks.gen.def
   => generates library IntegerStack.def

   m2te IntegerStack.mod Stacks
   => reads key/value list from IntegerStack.mod.args
   => reads template from Stacks.gen.mod
   => generates library IntegerStack.mod
   ------------------------------------------------------------------------- *)

FROM SYSTEM IMPORT BYTE, ADR;
FROM InOut IMPORT WriteString, WriteLn;
FROM ByteIO IMPORT File, OpenInput, OpenOutput, Close, GetByte, PutByte, Done;
FROM Arguments IMPORT ArgTable, GetArgs;
FROM Strings IMPORT Assign, Append, Length;

CONST
  MaxParams   = 128;
  MaxKeyLen   = 128;
  MaxValLen   = 8192;
  MaxNameLen  = 256;
  MaxTokLen   = 4096;

  NUL = CHR(0);
  TAB = CHR(9);
  LF  = CHR(10);
  CR  = CHR(13);
  DEL = CHR(7FH);

TYPE ParamEntry = RECORD
  key         : ARRAY [0..MaxKeyLen-1] OF CHAR;
  val         : ARRAY [0..MaxValLen-1] OF CHAR;
  isTokenList : BOOLEAN;
END; (* ParamEntry *)

VAR
  inFile       : File;
  outFile      : File;
  paramName    : ARRAY [0..MaxNameLen-1] OF CHAR;
  tmplName     : ARRAY [0..MaxNameLen-1] OF CHAR;
  outName      : ARRAY [0..MaxNameLen-1] OF CHAR;

  curChar      : CHAR;
  hasChar      : BOOLEAN;
  hasPushback  : BOOLEAN;
  pushbackChar : CHAR;

  params       : ARRAY [0..MaxParams-1] OF ParamEntry;
  paramCount   : CARDINAL;
  hasEOL       : BOOLEAN;
  eolSymbol    : ARRAY [0..MaxKeyLen-1] OF CHAR;

(* --- Error Reporting --- *)

PROCEDURE Abort(msg : ARRAY OF CHAR);
BEGIN
  WriteString("Error: ");
  WriteString(msg);
  WriteLn;
  HALT;
END Abort;

(* --- Character Reader & Writer --- *)

PROCEDURE InitReader(VAR f : File);
BEGIN
  hasChar := FALSE;
  hasPushback := FALSE;
  pushbackChar := NUL;
END InitReader;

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
  hasChar := TRUE;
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

PROCEDURE WriteText(VAR s : ARRAY OF CHAR);
VAR
  i : CARDINAL;
BEGIN
  i := 0;
  WHILE (i <= HIGH(s)) AND (s[i] # NUL) DO
    WriteCh(s[i]);
    INC(i);
  END;
END WriteText;

(* --- String Helpers --- *)

PROCEDURE StrEqual(a, b : ARRAY OF CHAR) : BOOLEAN;
VAR
  i : CARDINAL;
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
  RETURN ((ch >= 'A') AND (ch <= 'Z')) OR ((ch >= 'a') AND (ch <= 'z'));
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
  RETURN (ch = ' ') OR (ch = TAB) OR (ch = LF) OR (ch = CR);
END IsWhitespace;

PROCEDURE AppendCh(VAR buf : ARRAY OF CHAR; VAR idx : CARDINAL; ch : CHAR);
BEGIN
  IF idx < HIGH(buf) THEN
    buf[idx] := ch;
    INC(idx);
    buf[idx] := NUL;
  ELSE
    Abort("buffer overflow");
  END;
END AppendCh;

PROCEDURE ContainsSubstr(VAR haystack, needle : ARRAY OF CHAR) : BOOLEAN;
VAR
  hLen, nLen, i, j : CARDINAL;
  match            : BOOLEAN;
BEGIN
  hLen := Length(haystack);
  nLen := Length(needle);
  IF (nLen = 0) OR (nLen > hLen) THEN
    RETURN FALSE;
  END;

  FOR i := 0 TO hLen - nLen DO
    match := TRUE;
    FOR j := 0 TO nLen - 1 DO
      IF haystack[i + j] # needle[j] THEN
        match := FALSE;
      END;
    END;
    IF match THEN
      RETURN TRUE;
    END;
  END;
  RETURN FALSE;
END ContainsSubstr;

(* --- Output & Parameter Filename Construction --- *)

PROCEDURE BuildFilenames(VAR out, tmplBase, param, tmpl : ARRAY OF CHAR);
VAR
  len, i, dotPos : CARDINAL;
  found          : BOOLEAN;
  suffix         : ARRAY [0..MaxNameLen-1] OF CHAR;
BEGIN
  len := Length(out);
  found := FALSE;
  dotPos := 0;

  (* Find the last '.' in library-filename (ignore '.' inside directory names) *)
  IF len >= 2 THEN
    FOR i := 1 TO len - 1 DO
      IF out[i] = '.' THEN
        dotPos := i;
        found := TRUE;
      ELSIF out[i] = '/' THEN
        found := FALSE;
      END;
    END;
  END;

  IF (NOT found) OR (dotPos + 1 >= len) THEN
    Abort("library filename must include a suffix (e.g. '.def' or '.mod')");
  END;

  (* Extract suffix including leading '.', e.g. ".def" or ".mod" *)
  FOR i := dotPos TO len - 1 DO
    suffix[i - dotPos] := out[i];
  END;
  suffix[len - dotPos] := NUL;

  (* Parameter filename: <library-filename>.args, e.g. IntegerStack.def.args *)
  Assign(param, out);
  Append(param, ".args");

  (* Template filename: <template-name>.gen<suffix>, e.g. Stacks.gen.def *)
  Assign(tmpl, tmplBase);
  Append(tmpl, ".gen");
  Append(tmpl, suffix);
END BuildFilenames;

(* --- Parameter File Parser --- *)

PROCEDURE SkipSpaceAndComments;
VAR
  depth : CARDINAL;
BEGIN
  LOOP
    WHILE hasChar AND IsWhitespace(curChar) DO
      NextChar;
    END;

    IF hasChar AND (curChar = '(') THEN
      NextChar;
      IF hasChar AND (curChar = '*') THEN
        NextChar;
        depth := 1;
        WHILE hasChar AND (depth > 0) DO
          IF curChar = '(' THEN
            NextChar;
            IF hasChar AND (curChar = '*') THEN
              INC(depth);
              NextChar;
            END;
          ELSIF curChar = '*' THEN
            NextChar;
            IF hasChar AND (curChar = ')') THEN
              DEC(depth);
              NextChar;
            END;
          ELSE
            NextChar;
          END;
        END;
        IF depth > 0 THEN
          Abort("unterminated comment in parameter file");
        END;
      ELSE
        UnreadChar(curChar);
        curChar := '(';
        hasChar := TRUE;
        RETURN;
      END;
    ELSE
      RETURN;
    END;
  END;
END SkipSpaceAndComments;

PROCEDURE ParseIdent(VAR buf : ARRAY OF CHAR);
VAR
  idx : CARDINAL;
BEGIN
  idx := 0;
  buf[0] := NUL;
  IF (NOT hasChar) OR (NOT IsAlpha(curChar)) THEN
    Abort("identifier expected in parameter file");
  END;

  WHILE hasChar AND (IsAlpha(curChar) OR IsDigit(curChar)) DO
    AppendCh(buf, idx, curChar);
    NextChar;
  END;
END ParseIdent;

PROCEDURE ParseLiteral(VAR buf : ARRAY OF CHAR);
VAR
  idx   : CARDINAL;
  quote : CHAR;
BEGIN
  idx := 0;
  buf[0] := NUL;
  IF IsDigit(curChar) THEN
    IF curChar = '0' THEN
      AppendCh(buf, idx, curChar);
      NextChar;
      IF hasChar AND (curChar = 'x') THEN
        AppendCh(buf, idx, curChar);
        NextChar;
        IF (NOT hasChar) OR (NOT IsHexDigit(curChar)) THEN
          Abort("hexadecimal digit expected after '0x'");
        END;
        WHILE hasChar AND IsHexDigit(curChar) DO
          AppendCh(buf, idx, curChar);
          NextChar;
        END;
        RETURN;
      END;
    END;
    WHILE hasChar AND (IsHexDigit(curChar) OR (curChar = 'H')) DO
      AppendCh(buf, idx, curChar);
      NextChar;
    END;
    IF hasChar AND (curChar = '.') THEN
      NextChar;
      IF hasChar AND (curChar = '.') THEN
        UnreadChar('.');
        curChar := '.';
        hasChar := TRUE;
      ELSE
        AppendCh(buf, idx, '.');
        WHILE hasChar AND IsDigit(curChar) DO
          AppendCh(buf, idx, curChar);
          NextChar;
        END;
        IF hasChar AND (curChar = 'E') THEN
          AppendCh(buf, idx, curChar);
          NextChar;
          IF hasChar AND ((curChar = '+') OR (curChar = '-')) THEN
            AppendCh(buf, idx, curChar);
            NextChar;
          END;
          IF (NOT hasChar) OR (NOT IsDigit(curChar)) THEN
            Abort("exponent digits expected in numeric literal");
          END;
          WHILE hasChar AND IsDigit(curChar) DO
            AppendCh(buf, idx, curChar);
            NextChar;
          END;
        END;
      END;
    END;
  ELSIF (curChar = '"') OR (curChar = "'") THEN
    quote := curChar;
    AppendCh(buf, idx, curChar);
    NextChar;
    WHILE hasChar AND (curChar # quote) AND (curChar # LF) AND (curChar # CR) DO
      AppendCh(buf, idx, curChar);
      NextChar;
    END;
    IF (NOT hasChar) OR (curChar # quote) THEN
      Abort("unterminated string literal in parameter file");
    END;
    AppendCh(buf, idx, curChar);
    NextChar;
  ELSE
    Abort("identifier, literal, or '<<' token list expected in parameter file");
  END;
END ParseLiteral;

PROCEDURE ParseTokenList(VAR buf : ARRAY OF CHAR);
VAR
  idx        : CARDINAL;
  quote      : CHAR;
  depth      : CARDINAL;
  tokenCount : CARDINAL;
BEGIN
  idx := 0;
  buf[0] := NUL;
  tokenCount := 0;

  (* Expect opening "<<" *)
  IF (NOT hasChar) OR (curChar # '<') THEN
    Abort("'<<' expected");
  END;
  NextChar;
  IF (NOT hasChar) OR (curChar # '<') THEN
    Abort("'<<' expected");
  END;
  NextChar;

  LOOP
    IF NOT hasChar THEN
      Abort("unterminated '<<' token list in parameter file");
    END;

    (* Check for closing ">>" *)
    IF curChar = '>' THEN
      NextChar;
      IF hasChar AND (curChar = '>') THEN
        NextChar;
        EXIT;
      ELSE
        AppendCh(buf, idx, '>');
        INC(tokenCount);
      END;

    (* Check for disallowed nested "<<" and forbidden "<>" synonym *)
    ELSIF curChar = '<' THEN
      NextChar;
      IF hasChar AND (curChar = '<') THEN
        Abort("'<<' is not permitted inside a token list");
      ELSIF hasChar AND (curChar = '>') THEN
        Abort("legacy synonym '<>' is not permitted in MOCKA token list");
      ELSE
        AppendCh(buf, idx, '<');
        INC(tokenCount);
      END;

    (* Disallow legacy PIM synonyms '~' and '&' *)
    ELSIF (curChar = '~') OR (curChar = '&') THEN
      Abort("legacy synonyms '~' and '&' are not permitted in MOCKA token list");

    (* Preserve string literals verbatim *)
    ELSIF (curChar = '"') OR (curChar = "'") THEN
      quote := curChar;
      AppendCh(buf, idx, curChar);
      NextChar;
      WHILE hasChar AND (curChar # quote) AND (curChar # LF) AND (curChar # CR) DO
        AppendCh(buf, idx, curChar);
        NextChar;
      END;
      IF (NOT hasChar) OR (curChar # quote) THEN
        Abort("unterminated string literal in token list");
      END;
      AppendCh(buf, idx, curChar);
      NextChar;
      INC(tokenCount);

    (* Preserve nested Modula-2 comments inside token list *)
    ELSIF curChar = '(' THEN
      NextChar;
      IF hasChar AND (curChar = '*') THEN
        AppendCh(buf, idx, '(');
        AppendCh(buf, idx, '*');
        NextChar;
        depth := 1;
        WHILE hasChar AND (depth > 0) DO
          IF curChar = '(' THEN
            NextChar;
            IF hasChar AND (curChar = '*') THEN
              AppendCh(buf, idx, '(');
              AppendCh(buf, idx, '*');
              INC(depth);
              NextChar;
            ELSE
              AppendCh(buf, idx, '(');
            END;
          ELSIF curChar = '*' THEN
            NextChar;
            IF hasChar AND (curChar = ')') THEN
              AppendCh(buf, idx, '*');
              AppendCh(buf, idx, ')');
              DEC(depth);
              NextChar;
            ELSE
              AppendCh(buf, idx, '*');
            END;
          ELSE
            AppendCh(buf, idx, curChar);
            NextChar;
          END;
        END;
        IF depth > 0 THEN
          Abort("unterminated comment inside token list");
        END;
      ELSE
        AppendCh(buf, idx, '(');
        INC(tokenCount);
      END;

    ELSE
      IF NOT IsWhitespace(curChar) THEN
        INC(tokenCount);
      END;
      AppendCh(buf, idx, curChar);
      NextChar;
    END;
  END;

  IF tokenCount = 0 THEN
    Abort("token list '<< >>' must contain at least one PIM Modula-2 token");
  END;
END ParseTokenList;

PROCEDURE ParseEOLValue(VAR buf : ARRAY OF CHAR);
VAR
  idx : CARDINAL;
BEGIN
  idx := 0;
  buf[0] := NUL;

  (* Read until ';' or whitespace *)
  WHILE hasChar AND (curChar # ';') AND (NOT IsWhitespace(curChar)) DO
    IF curChar = '<' THEN
      NextChar;
      IF hasChar AND (curChar = '<') THEN
        Abort("'<<' may not occur within EOL definition");
      END;
      AppendCh(buf, idx, '<');
    ELSIF curChar = '>' THEN
      NextChar;
      IF hasChar AND (curChar = '>') THEN
        Abort("'>>' may not occur within EOL definition");
      END;
      AppendCh(buf, idx, '>');
    ELSE
      AppendCh(buf, idx, curChar);
      NextChar;
    END;
  END;

  IF idx = 0 THEN
    Abort("empty EOL symbol definition");
  END;
END ParseEOLValue;

PROCEDURE ParseParamFile;
VAR
  kBuf  : ARRAY [0..MaxKeyLen-1] OF CHAR;
  vBuf  : ARRAY [0..MaxValLen-1] OF CHAR;
  isTok : BOOLEAN;
BEGIN
  OpenInput(inFile, paramName);
  IF NOT Done() THEN
    Abort("cannot open parameter file");
  END;

  InitReader(inFile);
  NextChar;
  paramCount := 0;
  hasEOL := FALSE;
  eolSymbol[0] := NUL;

  LOOP
    SkipSpaceAndComments;
    IF NOT hasChar THEN
      EXIT;
    END;

    ParseIdent(kBuf);
    SkipSpaceAndComments;

    IF (NOT hasChar) OR (curChar # '=') THEN
      Abort("'=' expected after key in parameter file");
    END;
    NextChar;
    SkipSpaceAndComments;

    IF NOT hasChar THEN
      Abort("value expected after '=' in parameter file");
    END;

    IF StrEqual(kBuf, "EOL") THEN
      ParseEOLValue(eolSymbol);
      hasEOL := TRUE;
    ELSE
      IF curChar = '<' THEN
        ParseTokenList(vBuf);
        isTok := TRUE;
      ELSIF IsAlpha(curChar) THEN
        ParseIdent(vBuf);
        isTok := FALSE;
      ELSE
        ParseLiteral(vBuf);
        isTok := FALSE;
      END;

      IF hasEOL AND (ContainsSubstr(vBuf, "<<") OR ContainsSubstr(vBuf, ">>")) THEN
        Abort("'<<' or '>>' not allowed in value");
      END;

      IF paramCount >= MaxParams THEN
        Abort("too many parameters in parameter file");
      END;

      Assign(params[paramCount].key, kBuf);
      Assign(params[paramCount].val, vBuf);
      params[paramCount].isTokenList := isTok;
      INC(paramCount);
    END;

    SkipSpaceAndComments;
    IF NOT hasChar THEN
      EXIT;
    END;

    IF curChar = ';' THEN
      NextChar;
      SkipSpaceAndComments;
      IF NOT hasChar THEN
        Abort("unexpected trailing ';' in parameter file");
      END;
    ELSE
      Abort("';' expected between key-value pairs");
    END;
  END;

  Close(inFile);
END ParseParamFile;

(* --- Pragma Header Generator --- *)

PROCEDURE EmitPragma;
VAR
  i : CARDINAL;
BEGIN
  WriteText("(*$GENERATED FROM ");
  WriteText(tmplName);
  WriteText(" WITH");
  WriteCh(LF);
  WriteText("     ");

  IF hasEOL THEN
    WriteText("EOL = ");
    WriteText(eolSymbol);
    IF paramCount > 0 THEN
      WriteText("; ");
    END;
  END;

  FOR i := 0 TO paramCount - 1 DO
    WriteText(params[i].key);
    WriteText(" = ");
    IF params[i].isTokenList THEN
      WriteText("<<");
      WriteText(params[i].val);
      WriteText(">>");
    ELSE
      WriteText(params[i].val);
    END;
    IF i + 1 < paramCount THEN
      WriteText("; ");
    END;
  END;

  WriteText(" *)");
  WriteCh(LF);
END EmitPragma;

(* --- Template Expansion Engine --- *)

PROCEDURE EmitExpandedValue(idx : CARDINAL);
VAR
  vLen, eolLen, i, j : CARDINAL;
  match              : BOOLEAN;
BEGIN
  IF (NOT params[idx].isTokenList) OR (NOT hasEOL) THEN
    WriteText(params[idx].val);
    RETURN;
  END;

  vLen := Length(params[idx].val);
  eolLen := Length(eolSymbol);
  i := 0;

  WHILE i < vLen DO
    match := FALSE;
    IF (eolLen > 0) AND (i + eolLen <= vLen) THEN
      match := TRUE;
      FOR j := 0 TO eolLen - 1 DO
        IF params[idx].val[i + j] # eolSymbol[j] THEN
          match := FALSE;
        END;
      END;
    END;

    IF match THEN
      WriteCh(LF);
      i := i + eolLen;
    ELSE
      WriteCh(params[idx].val[i]);
      INC(i);
    END;
  END;
END EmitExpandedValue;

PROCEDURE ExpandPlaceholder;
VAR
  identBuf : ARRAY [0..MaxKeyLen-1] OF CHAR;
  idx, i   : CARDINAL;
  found    : BOOLEAN;
BEGIN
  (* Skip optional spaces/tabs inside <# Ident #> *)
  WHILE hasChar AND ((curChar = ' ') OR (curChar = TAB)) DO
    NextChar;
  END;

  IF (NOT hasChar) OR (NOT IsAlpha(curChar)) THEN
    Abort("identifier expected inside placeholder '<# ... #>'");
  END;

  idx := 0;
  identBuf[0] := NUL;
  WHILE hasChar AND (IsAlpha(curChar) OR IsDigit(curChar)) DO
    AppendCh(identBuf, idx, curChar);
    NextChar;
  END;

  WHILE hasChar AND ((curChar = ' ') OR (curChar = TAB)) DO
    NextChar;
  END;

  IF (NOT hasChar) OR (curChar # '#') THEN
    Abort("'#>' expected to close placeholder");
  END;
  NextChar;
  IF (NOT hasChar) OR (curChar # '>') THEN
    Abort("'#>' expected to close placeholder");
  END;
  NextChar;

  (* Lookup key in parameter list *)
  found := FALSE;
  FOR i := 0 TO paramCount - 1 DO
    IF StrEqual(params[i].key, identBuf) THEN
      EmitExpandedValue(i);
      found := TRUE;
    END;
  END;

  IF NOT found THEN
    Abort("undefined placeholder identifier in template");
  END;
END ExpandPlaceholder;

PROCEDURE SkipTemplateComment;
BEGIN
  (* Consume characters until closing "*/" *)
  LOOP
    IF NOT hasChar THEN
      Abort("unterminated template comment '/* ... */'");
    END;

    IF curChar = '*' THEN
      NextChar;
      IF hasChar AND (curChar = '/') THEN
        NextChar;
        RETURN;
      END;
    ELSE
      NextChar;
    END;
  END;
END SkipTemplateComment;

PROCEDURE ProcessTemplate;
BEGIN
  OpenInput(inFile, tmplName);
  IF NOT Done() THEN
    Abort("cannot open template file");
  END;

  OpenOutput(outFile, outName);
  IF NOT Done() THEN
    Close(inFile);
    Abort("cannot create output file");
  END;

  EmitPragma;

  InitReader(inFile);
  NextChar;

  WHILE hasChar DO
    IF curChar = '<' THEN
      NextChar;
      IF hasChar AND (curChar = '#') THEN
        NextChar;
        ExpandPlaceholder;
      ELSE
        WriteCh('<');
      END;
    ELSIF curChar = '/' THEN
      NextChar;
      IF hasChar AND (curChar = '*') THEN
        NextChar;
        SkipTemplateComment;
      ELSE
        WriteCh('/');
      END;
    ELSE
      WriteCh(curChar);
      NextChar;
    END;
  END;

  Close(inFile);
  Close(outFile);
END ProcessTemplate;

(* --- Main Entry Point --- *)

PROCEDURE ParseArgs;
VAR
  argc      : SHORTCARD;
  argv     : ArgTable;
  tmplBase : ARRAY [0..MaxNameLen-1] OF CHAR;
BEGIN
  GetArgs(argc, argv);
  IF argc # 3 THEN
    WriteString("Usage: m2te library-filename template-name");
    WriteLn;
    HALT;
  END;

  Assign(outName, argv^[1]^);
  Assign(tmplBase, argv^[2]^);

  IF (outName[0] = NUL) OR (tmplBase[0] = NUL) THEN
    Abort("missing library filename or template name");
  END;

  BuildFilenames(outName, tmplBase, paramName, tmplName);
END ParseArgs;

BEGIN
  ParseArgs;
  ParseParamFile;
  ProcessTemplate;
END M2TE.
