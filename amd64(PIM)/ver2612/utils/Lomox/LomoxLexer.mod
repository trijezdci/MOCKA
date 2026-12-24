(*!m2pim+mocka*)
IMPLEMENTATION MODULE LomoxLexer;

(* Lexical Analyzer & Source Buffer Manager for Lomox *)

FROM SYSTEM IMPORT BYTE, TSIZE;
FROM Storage IMPORT ALLOCATE;
FROM BinaryIO IMPORT File, OpenInput, OpenOutput, Close, GetByte, PutByte, Done;
FROM Strings IMPORT Assign, Append;

VAR
  srcBuf : SrcBuf;
  srcLen : CARDINAL;
  pos    : CARDINAL;

PROCEDURE LoadAndBackup(
  VAR fileName : ARRAY OF CHAR;
  VAR buf      : SrcBuf;
  VAR len      : CARDINAL;
  VAR ok       : BOOLEAN);
VAR
  inFile, outFile : File;
  bakName         : ARRAY [0 .. 260] OF CHAR;
  b               : BYTE;
  i               : CARDINAL;
BEGIN
  ok := FALSE;
  buf := NIL;
  len := 0;
  OpenInput(inFile, fileName);
  IF NOT Done() THEN
    RETURN;
  END; (* IF *)
  ALLOCATE(buf, MaxFileSize + 1);
  IF buf = NIL THEN
    Close(inFile);
    RETURN;
  END; (* IF *)
  i := 0;
  LOOP
    GetByte(inFile, b);
    IF NOT Done() OR (i >= MaxFileSize) THEN
      EXIT;
    END; (* IF *)
    buf^[i] := CHAR(b);
    INC(i);
  END; (* LOOP *)
  buf^[i] := NUL;
  len := i;
  Close(inFile);

  Assign(bakName, fileName);
  Append(bakName, ".OLD");
  OpenOutput(outFile, bakName);
  IF NOT Done() THEN
    RETURN;
  END; (* IF *)
  i := 0;
  WHILE i < len DO
    PutByte(outFile, BYTE(buf^[i]));
    INC(i);
  END; (* WHILE *)
  Close(outFile);
  ok := TRUE;
END LoadAndBackup;

PROCEDURE InitLexer(buf : SrcBuf; len : CARDINAL);
BEGIN
  srcBuf := buf;
  srcLen := len;
  pos := 0;
END InitLexer;

PROCEDURE StrEqual(VAR a, b : ARRAY OF CHAR) : BOOLEAN;
VAR
  i : CARDINAL;
BEGIN
  i := 0;
  WHILE (i <= HIGH(a)) AND (i <= HIGH(b)) AND (a[i] # NUL) AND (b[i] # NUL) DO
    IF a[i] # b[i] THEN
      RETURN FALSE;
    END; (* IF *)
    INC(i);
  END; (* WHILE *)
  RETURN ((i > HIGH(a)) OR (a[i] = NUL)) AND ((i > HIGH(b)) OR (b[i] = NUL));
END StrEqual;

PROCEDURE IsAlpha(ch : CHAR) : BOOLEAN;
BEGIN
  RETURN ((ch >= 'A') AND (ch <= 'Z'))
      OR ((ch >= 'a') AND (ch <= 'z'))
      OR (ch = '_');
END IsAlpha;

PROCEDURE IsDigit(ch : CHAR) : BOOLEAN;
BEGIN
  RETURN (ch >= '0') AND (ch <= '9');
END IsDigit;

PROCEDURE IsHexDigit(ch : CHAR) : BOOLEAN;
BEGIN
  RETURN IsDigit(ch)
      OR ((ch >= 'A') AND (ch <= 'F'))
      OR ((ch >= 'a') AND (ch <= 'f'));
END IsHexDigit;

PROCEDURE IsKeyword(VAR s : ARRAY OF CHAR) : BOOLEAN;
BEGIN
  CASE s[0] OF
    'A': RETURN StrEqual(s, "AND") OR StrEqual(s, "ARRAY");
  | 'B': RETURN StrEqual(s, "BEGIN") OR StrEqual(s, "BY");
  | 'C': RETURN StrEqual(s, "CASE") OR StrEqual(s, "CONST");
  | 'D': RETURN StrEqual(s, "DEFINITION") OR StrEqual(s, "DIV")
             OR StrEqual(s, "DO");
  | 'E': RETURN StrEqual(s, "ELSE") OR StrEqual(s, "ELSIF")
             OR StrEqual(s, "END") OR StrEqual(s, "EXIT")
             OR StrEqual(s, "EXPORT");
  | 'F': RETURN StrEqual(s, "FOR") OR StrEqual(s, "FROM");
  | 'I': RETURN StrEqual(s, "IF") OR StrEqual(s, "IMPLEMENTATION")
             OR StrEqual(s, "IMPORT") OR StrEqual(s, "IN");
  | 'L': RETURN StrEqual(s, "LOOP");
  | 'M': RETURN StrEqual(s, "MOD") OR StrEqual(s, "MODULE");
  | 'N': RETURN StrEqual(s, "NOT");
  | 'O': RETURN StrEqual(s, "OF") OR StrEqual(s, "OR");
  | 'P': RETURN StrEqual(s, "POINTER") OR StrEqual(s, "PRIVATE")
             OR StrEqual(s, "PROCEDURE");
  | 'Q': RETURN StrEqual(s, "QUALIFIED");
  | 'R': RETURN StrEqual(s, "RECORD") OR StrEqual(s, "REPEAT")
             OR StrEqual(s, "RETURN");
  | 'S': RETURN StrEqual(s, "SET");
  | 'T': RETURN StrEqual(s, "THEN") OR StrEqual(s, "TO")
             OR StrEqual(s, "TYPE");
  | 'U': RETURN StrEqual(s, "UNTIL");
  | 'V': RETURN StrEqual(s, "VAR");
  | 'W': RETURN StrEqual(s, "WHILE") OR StrEqual(s, "WITH");
  ELSE
    RETURN FALSE;
  END; (* CASE *)
END IsKeyword;

PROCEDURE SkipWhitespace;
BEGIN
  WHILE (pos < srcLen) AND (srcBuf^[pos] <= ' ') DO
    INC(pos);
  END; (* WHILE *)
END SkipWhitespace;

PROCEDURE ReadComment(VAR tok : Token);
VAR
  depth : CARDINAL;
  tIdx  : CARDINAL;
BEGIN
  tok.kind := tkComment;
  tok.startPos := pos;
  depth := 1;
  tIdx := 0;
  IF tIdx < MaxTokLen - 2 THEN
    tok.text[0] := '(';
    tok.text[1] := '*';
    tIdx := 2;
  END; (* IF *)
  INC(pos, 2);

  WHILE (pos < srcLen) AND (depth > 0) DO
    IF (pos + 1 < srcLen)
       AND (srcBuf^[pos] = '(') AND (srcBuf^[pos + 1] = '*') THEN
      INC(depth);
      IF tIdx + 2 < MaxTokLen THEN
        tok.text[tIdx] := '(';
        tok.text[tIdx + 1] := '*';
        INC(tIdx, 2);
      END; (* IF *)
      INC(pos, 2);
    ELSIF (pos + 1 < srcLen)
          AND (srcBuf^[pos] = '*') AND (srcBuf^[pos + 1] = ')') THEN
      DEC(depth);
      IF tIdx + 2 < MaxTokLen THEN
        tok.text[tIdx] := '*';
        tok.text[tIdx + 1] := ')';
        INC(tIdx, 2);
      END; (* IF *)
      INC(pos, 2);
    ELSE
      IF tIdx + 1 < MaxTokLen THEN
        tok.text[tIdx] := srcBuf^[pos];
        INC(tIdx);
      END; (* IF *)
      INC(pos);
    END; (* IF *)
  END; (* WHILE *)

  tok.text[tIdx] := NUL;
  tok.endPos := pos;
END ReadComment;

PROCEDURE NextToken(VAR tok : Token);
VAR
  ch, quote : CHAR;
  tIdx      : CARDINAL;
BEGIN
  SkipWhitespace;
  tok.startPos := pos;
  tok.text[0] := NUL;

  IF pos >= srcLen THEN
    tok.kind := tkEOF;
    tok.endPos := pos;
    RETURN;
  END; (* IF *)

  ch := srcBuf^[pos];

  (* Nested comments (* ... *) *)
  IF (ch = '(') AND (pos + 1 < srcLen) AND (srcBuf^[pos + 1] = '*') THEN
    ReadComment(tok);
    RETURN;
  END; (* IF *)

  (* MOCKA pragmas <* ... *> *)
  IF (ch = '<') AND (pos + 1 < srcLen) AND (srcBuf^[pos + 1] = '*') THEN
    tok.kind := tkComment;
    tIdx := 0;
    WHILE (pos < srcLen)
          AND NOT ((pos + 1 < srcLen)
                   AND (srcBuf^[pos] = '*') AND (srcBuf^[pos + 1] = '>')) DO
      IF tIdx + 1 < MaxTokLen THEN
        tok.text[tIdx] := srcBuf^[pos];
        INC(tIdx);
      END; (* IF *)
      INC(pos);
    END; (* WHILE *)
    IF pos + 1 < srcLen THEN
      IF tIdx + 2 < MaxTokLen THEN
        tok.text[tIdx] := '*';
        tok.text[tIdx + 1] := '>';
        INC(tIdx, 2);
      END; (* IF *)
      INC(pos, 2);
    END; (* IF *)
    tok.text[tIdx] := NUL;
    tok.endPos := pos;
    RETURN;
  END; (* IF *)

  (* Legacy GMD conditional compilation directives %( ... %) *)
  IF (ch = '%') AND (pos + 1 < srcLen) AND (srcBuf^[pos + 1] = '(') THEN
    tok.kind := tkComment;
    tIdx := 0;
    WHILE (pos < srcLen)
          AND NOT ((pos + 1 < srcLen)
                   AND (srcBuf^[pos] = '%') AND (srcBuf^[pos + 1] = ')')) DO
      IF tIdx + 1 < MaxTokLen THEN
        tok.text[tIdx] := srcBuf^[pos];
        INC(tIdx);
      END; (* IF *)
      INC(pos);
    END; (* WHILE *)
    IF pos + 1 < srcLen THEN
      IF tIdx + 2 < MaxTokLen THEN
        tok.text[tIdx] := '%';
        tok.text[tIdx + 1] := ')';
        INC(tIdx, 2);
      END; (* IF *)
      INC(pos, 2);
    END; (* IF *)
    tok.text[tIdx] := NUL;
    tok.endPos := pos;
    RETURN;
  END; (* IF *)

  (* Legacy GMD % compiler pragmas (e.g. % norange) *)
  IF ch = '%' THEN
    tok.kind := tkComment;
    tIdx := 0;
    WHILE (pos < srcLen)
          AND (srcBuf^[pos] # LF) AND (srcBuf^[pos] # CR) DO
      IF tIdx + 1 < MaxTokLen THEN
        tok.text[tIdx] := srcBuf^[pos];
        INC(tIdx);
      END; (* IF *)
      INC(pos);
    END; (* WHILE *)
    tok.text[tIdx] := NUL;
    tok.endPos := pos;
    RETURN;
  END; (* IF *)

  (* Identifiers and Keywords *)
  IF IsAlpha(ch) THEN
    tIdx := 0;
    WHILE (pos < srcLen)
          AND (IsAlpha(srcBuf^[pos]) OR IsDigit(srcBuf^[pos])) DO
      IF tIdx + 1 < MaxTokLen THEN
        tok.text[tIdx] := srcBuf^[pos];
        INC(tIdx);
      END; (* IF *)
      INC(pos);
    END; (* WHILE *)
    tok.text[tIdx] := NUL;
    tok.endPos := pos;
    IF IsKeyword(tok.text) THEN
      tok.kind := tkKeyword;
    ELSE
      tok.kind := tkIdent;
    END; (* IF *)
    RETURN;
  END; (* IF *)

  (* Numbers: decimal, octal (B/C), hex (0x... or ...H) *)
  IF IsDigit(ch) THEN
    tIdx := 0;
    IF (ch = '0') AND (pos + 1 < srcLen)
       AND ((srcBuf^[pos + 1] = 'x') OR (srcBuf^[pos + 1] = 'X')) THEN
      tok.text[0] := '0';
      tok.text[1] := srcBuf^[pos + 1];
      tIdx := 2;
      INC(pos, 2);
      WHILE (pos < srcLen) AND IsHexDigit(srcBuf^[pos]) DO
        IF tIdx + 1 < MaxTokLen THEN
          tok.text[tIdx] := srcBuf^[pos];
          INC(tIdx);
        END; (* IF *)
        INC(pos);
      END; (* WHILE *)
    ELSE
      WHILE (pos < srcLen) AND IsHexDigit(srcBuf^[pos]) DO
        IF tIdx + 1 < MaxTokLen THEN
          tok.text[tIdx] := srcBuf^[pos];
          INC(tIdx);
        END; (* IF *)
        INC(pos);
      END; (* WHILE *)
      IF (pos < srcLen)
         AND ((srcBuf^[pos] = 'H') OR (srcBuf^[pos] = 'B')
              OR (srcBuf^[pos] = 'C')) THEN
        IF tIdx + 1 < MaxTokLen THEN
          tok.text[tIdx] := srcBuf^[pos];
          INC(tIdx);
        END; (* IF *)
        INC(pos);
      ELSIF (pos + 1 < srcLen) AND (srcBuf^[pos] = '.')
            AND (srcBuf^[pos + 1] # '.') THEN
        IF tIdx + 1 < MaxTokLen THEN
          tok.text[tIdx] := '.';
          INC(tIdx);
        END; (* IF *)
        INC(pos);
        WHILE (pos < srcLen) AND IsDigit(srcBuf^[pos]) DO
          IF tIdx + 1 < MaxTokLen THEN
            tok.text[tIdx] := srcBuf^[pos];
            INC(tIdx);
          END; (* IF *)
          INC(pos);
        END; (* WHILE *)
        IF (pos < srcLen)
           AND ((srcBuf^[pos] = 'E') OR (srcBuf^[pos] = 'D')) THEN
          IF tIdx + 1 < MaxTokLen THEN
            tok.text[tIdx] := srcBuf^[pos];
            INC(tIdx);
          END; (* IF *)
          INC(pos);
          IF (pos < srcLen)
             AND ((srcBuf^[pos] = '+') OR (srcBuf^[pos] = '-')) THEN
            IF tIdx + 1 < MaxTokLen THEN
              tok.text[tIdx] := srcBuf^[pos];
              INC(tIdx);
            END; (* IF *)
            INC(pos);
          END; (* IF *)
          WHILE (pos < srcLen) AND IsDigit(srcBuf^[pos]) DO
            IF tIdx + 1 < MaxTokLen THEN
              tok.text[tIdx] := srcBuf^[pos];
              INC(tIdx);
            END; (* IF *)
            INC(pos);
          END; (* WHILE *)
        END; (* IF *)
      END; (* IF *)
    END; (* IF *)
    tok.text[tIdx] := NUL;
    tok.kind := tkNumber;
    tok.endPos := pos;
    RETURN;
  END; (* IF *)

  (* String literals '...' or "..." *)
  IF (ch = '"') OR (ch = "'") THEN
    quote := ch;
    tIdx := 0;
    IF tIdx + 1 < MaxTokLen THEN
      tok.text[tIdx] := quote;
      INC(tIdx);
    END; (* IF *)
    INC(pos);
    WHILE (pos < srcLen) AND (srcBuf^[pos] # quote) DO
      IF tIdx + 1 < MaxTokLen THEN
        tok.text[tIdx] := srcBuf^[pos];
        INC(tIdx);
      END; (* IF *)
      INC(pos);
    END; (* WHILE *)
    IF pos < srcLen THEN
      IF tIdx + 1 < MaxTokLen THEN
        tok.text[tIdx] := quote;
        INC(tIdx);
      END; (* IF *)
      INC(pos);
    END; (* IF *)
    tok.text[tIdx] := NUL;
    tok.kind := tkString;
    tok.endPos := pos;
    RETURN;
  END; (* IF *)

  (* Multi-char and single-char punctuation / operators *)
  tok.text[0] := ch;
  tok.text[1] := NUL;
  INC(pos);

  CASE ch OF
    '(': tok.kind := tkLParen;
  | ')': tok.kind := tkRParen;
  | '[': tok.kind := tkLBrack;
  | ']': tok.kind := tkRBrack;
  | '{': tok.kind := tkLBrace;
  | '}': tok.kind := tkRBrace;
  | ';': tok.kind := tkSemi;
  | ',': tok.kind := tkComma;
  | '^': tok.kind := tkCaret;

  | '|': tok.kind := tkBar;
  | '.':
    IF (pos < srcLen) AND (srcBuf^[pos] = '.') THEN
      tok.text[1] := '.';
      tok.text[2] := NUL;
      INC(pos);
      tok.kind := tkRange;
    ELSE
      tok.kind := tkDot;
    END; (* IF *)
  | ':':
    IF (pos < srcLen) AND (srcBuf^[pos] = '=') THEN
      tok.text[1] := '=';
      tok.text[2] := NUL;
      INC(pos);
      tok.kind := tkAssign;
    ELSE
      tok.kind := tkColon;
    END; (* IF *)
  | '<':
    IF (pos < srcLen)
       AND ((srcBuf^[pos] = '=') OR (srcBuf^[pos] = '>')) THEN
      tok.text[1] := srcBuf^[pos];
      tok.text[2] := NUL;
      INC(pos);
    END; (* IF *)
    tok.kind := tkOp;
  | '>':
    IF (pos < srcLen) AND (srcBuf^[pos] = '=') THEN
      tok.text[1] := '=';
      tok.text[2] := NUL;
      INC(pos);
    END; (* IF *)
    tok.kind := tkOp;
  ELSE
    tok.kind := tkOp;
  END; (* CASE *)

  tok.endPos := pos;
END NextToken;

END LomoxLexer.
