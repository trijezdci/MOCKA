MODULE TestByteWordCast;

(* Tests for casting CHAR/BOOLEAN to BYTE/WORD *)

FROM SYSTEM IMPORT BYTE, WORD, CAST;
FROM InOut IMPORT WriteString, WriteCard, WriteLn;

CONST
  CBChar  = CAST(BYTE, 'A');
  CBTrue  = CAST(BYTE, TRUE);
  CBFalse = CAST(BYTE, FALSE);
  CWChar  = CAST(WORD, 'Z');
  CWTrue  = CAST(WORD, TRUE);
  CWFalse = CAST(WORD, FALSE);

VAR
  passed, failed : CARDINAL;

PROCEDURE Pass(name : ARRAY OF CHAR);
BEGIN
  WriteString("--- ");
  WriteString(name);
  WriteString(" ---");
  WriteLn;
  WriteString(" passed");
  WriteLn;
  INC(passed);
END Pass;

PROCEDURE Fail(name, msg : ARRAY OF CHAR);
BEGIN
  WriteString("--- ");
  WriteString(name);
  WriteString(" ---");
  WriteLn;
  WriteString(" FAILED: ");
  WriteString(msg);
  WriteLn;
  INC(failed);
END Fail;

PROCEDURE TestConstCastToByteWord;
VAR
  bChar, bTrue, bFalse : BYTE;
  wChar, wTrue, wFalse : WORD;
BEGIN
  bChar  := CBChar;
  bTrue  := CBTrue;
  bFalse := CBFalse;
  wChar  := CWChar;
  wTrue  := CWTrue;
  wFalse := CWFalse;
  IF (ORD(CAST(CHAR, bChar)) # ORD('A'))
    OR (ORD(CAST(CHAR, bTrue)) # 1)
    OR (ORD(CAST(CHAR, bFalse)) # 0)
    OR (ORD(CAST(CHAR, wChar)) # ORD('Z'))
    OR (ORD(CAST(CHAR, wTrue)) # 1)
    OR (ORD(CAST(CHAR, wFalse)) # 0) THEN
    Fail("Constant CHAR / BOOLEAN cast to BYTE / WORD", "constant cast mismatch");
    RETURN;
  END;
  Pass("Constant CHAR / BOOLEAN cast to BYTE / WORD");
END TestConstCastToByteWord;

PROCEDURE TestRuntimeCastToByteWord;
VAR
  bChar, bTrue, bFalse : BYTE;
  wChar, wTrue, wFalse : WORD;
  c                    : CHAR;
  flag                 : BOOLEAN;
BEGIN
  c := 'M';
  flag := TRUE;
  bChar := CAST(BYTE, c);
  bTrue := CAST(BYTE, flag);
  wChar := WORD(c);
  wTrue := CAST(WORD, flag);
  flag := FALSE;
  bFalse := BYTE(flag);
  wFalse := WORD(flag);
  IF (ORD(CAST(CHAR, bChar)) # ORD('M'))
    OR (ORD(CAST(CHAR, bTrue)) # 1)
    OR (ORD(CAST(CHAR, bFalse)) # 0)
    OR (ORD(CAST(CHAR, wChar)) # ORD('M'))
    OR (ORD(CAST(CHAR, wTrue)) # 1)
    OR (ORD(CAST(CHAR, wFalse)) # 0) THEN
    Fail("Runtime CHAR / BOOLEAN cast to BYTE / WORD", "runtime cast mismatch");
    RETURN;
  END;
  Pass("Runtime CHAR / BOOLEAN cast to BYTE / WORD");
END TestRuntimeCastToByteWord;

BEGIN
  passed := 0;
  failed := 0;
  WriteString("*** CHAR / BOOLEAN Cast to BYTE / WORD Tests ***");
  WriteLn;
  TestConstCastToByteWord;
  TestRuntimeCastToByteWord;
  WriteLn;
  WriteString("Summary: ");
  WriteCard(passed, 1);
  WriteString(" passed, ");
  WriteCard(failed, 1);
  WriteString(" failed, ");
  WriteCard(passed + failed, 1);
  WriteString(" total.");
  WriteLn;
END TestByteWordCast.
