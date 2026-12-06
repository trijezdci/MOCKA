MODULE TestPimCastDeprecation;

(* Tests for PIM cast syntax deprecation notice  *)

FROM SYSTEM IMPORT BYTE, WORD, CAST;
FROM InOut IMPORT WriteString, WriteCard, WriteLn;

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

PROCEDURE TestPimTypeTransfers;
VAR
  c  : CHAR;
  b  : BYTE;
  w  : WORD;
  i  : INTEGER32;
  u  : CARDINAL32;
BEGIN
  c := 'A';
  b := BYTE(c);
  w := WORD(TRUE);
  i := -1;
  u := CARDINAL32(i);
  IF (ORD(CAST(CHAR, b)) # ORD('A'))
    OR (ORD(CAST(CHAR, w)) # 1)
    OR (u # 0FFFFFFFFH) THEN
    Fail("PIM type transfer runtime behavior", "value mismatch");
    RETURN;
  END;
  Pass("PIM type transfer runtime behavior");
END TestPimTypeTransfers;

BEGIN
  passed := 0;
  failed := 0;
  WriteString("*** PIM Type Transfer Deprecation Tests ***");
  WriteLn;
  TestPimTypeTransfers;
  WriteLn;
  WriteString("Summary: ");
  WriteCard(passed, 1);
  WriteString(" passed, ");
  WriteCard(failed, 1);
  WriteString(" failed, ");
  WriteCard(passed + failed, 1);
  WriteString(" total.");
  WriteLn;
END TestPimCastDeprecation.
