MODULE TestByteWordConst;

(* Test constant assignment to BYTE/WORD *)

FROM SYSTEM IMPORT BYTE, WORD, CAST;
FROM InOut IMPORT WriteString, WriteCard, WriteLn;

CONST
  CByte = 10 + 32;
  CWord = 100 + 155;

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

PROCEDURE TestByteAssignments;
VAR
  b0, b42, b255, bConst : BYTE;
BEGIN
  b0     := 0;
  b42    := 42;
  b255   := 255;
  bConst := CByte;
  IF (ORD(CAST(CHAR, b0)) # 0)
    OR (ORD(CAST(CHAR, b42)) # 42)
    OR (ORD(CAST(CHAR, b255)) # 255)
    OR (ORD(CAST(CHAR, bConst)) # 42) THEN
    Fail("Constant assignment to BYTE", "BYTE value mismatch");
    RETURN;
  END;
  Pass("Constant assignment to BYTE");
END TestByteAssignments;

PROCEDURE TestWordAssignments;
VAR
  w0, wMid, wMax, wConst : WORD;
BEGIN
  w0     := 0;
  wMid   := 128;
  wMax   := 255;
  wConst := CWord;
  IF (ORD(CAST(CHAR, w0)) # 0)
    OR (ORD(CAST(CHAR, wMid)) # 128)
    OR (ORD(CAST(CHAR, wMax)) # 255)
    OR (ORD(CAST(CHAR, wConst)) # 255) THEN
    Fail("Constant assignment to WORD", "WORD value mismatch");
    RETURN;
  END;
  Pass("Constant assignment to WORD");
END TestWordAssignments;

BEGIN
  passed := 0;
  failed := 0;
  WriteString("*** Constant Assignment to BYTE / WORD Tests ***");
  WriteLn;
  TestByteAssignments;
  TestWordAssignments;
  WriteLn;
  WriteString("Summary: ");
  WriteCard(passed, 1);
  WriteString(" passed, ");
  WriteCard(failed, 1);
  WriteString(" failed, ");
  WriteCard(passed + failed, 1);
  WriteString(" total.");
  WriteLn;
END TestByteWordConst.

