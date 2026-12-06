MODULE TestHexLiterals;

(* Tests for 0x prefixed Hex Literals *)

FROM InOut IMPORT WriteString, WriteLn, WriteCard;

CONST
  C0        = 0x0;
  C9        = 0x9;
  CA        = 0xA;
  CF        = 0xF;
  C10       = 0x10;
  CFF       = 0xFF;
  CDeadBeaf = 0xDEADBEAF;
  CMax31    = 0x7FFFFFFF;
  CBit31    = 0x80000000;
  CMax32    = 0xFFFFFFFF;
  CBit32    = 0x100000000;
  CMax64    = 0xFFFFFFFFFFFFFFFF;
  CSum      = 0xFF + 0x1;

VAR
  passed, failed : CARDINAL;

PROCEDURE Pass ( name : ARRAY OF CHAR );
BEGIN
  WriteString("--- "); WriteString(name); WriteString(" ---"); WriteLn;
  WriteString(" passed"); WriteLn;
  INC(passed);
END Pass;

PROCEDURE Fail ( name, msg : ARRAY OF CHAR );
BEGIN
  WriteString("--- "); WriteString(name); WriteString(" ---"); WriteLn;
  WriteString(" FAILED: "); WriteString(msg); WriteLn;
  INC(failed);
END Fail;

PROCEDURE TestConstAnd32Bit;
VAR
  c16 : CARDINAL16;
  c32 : CARDINAL32;
BEGIN
  IF (C0 # 0) OR (C9 # 9) OR (CA # 10) OR (CF # 15) THEN
    Fail("0x single-digit CONST", "mismatch");
    RETURN;
  END;
  IF (C10 # 16) OR (CFF # 255) OR (CSum # 256) THEN
    Fail("0x multi-digit CONST", "mismatch");
    RETURN;
  END;
  IF (CDeadBeaf # 0DEADBEAFH) OR (CMax31 # 07FFFFFFFH)
     OR (CBit31 # 080000000H) OR (CMax32 # 0FFFFFFFFH) THEN
    Fail("0x 32-bit vs H-suffix", "mismatch");
    RETURN;
  END;
  c16 := 0xFFFF;
  c32 := 0x1234ABCD;
  IF (c16 # 65535) OR (c32 # 01234ABCDH) OR (CHR(0x41) # 'A') THEN
    Fail("0x CARDINAL16/32 and CHR", "mismatch");
    RETURN;
  END;
  Pass("0x CONST and 32-bit literals");
END TestConstAnd32Bit;

PROCEDURE Test64Bit;
VAR
  c64 : CARDINAL64;
BEGIN
  c64 := CBit32;
  IF c64 # 0100000000H THEN
    Fail("0x 64-bit 0x100000000", "mismatch");
    RETURN;
  END;
  c64 := CMax64;
  IF c64 # 0FFFFFFFFFFFFFFFFH THEN
    Fail("0x 64-bit MAX(CARDINAL64)", "mismatch");
    RETURN;
  END;
  c64 := 0x0123456789ABCDEF;
  IF c64 # 0123456789ABCDEFH THEN
    Fail("0x 64-bit all hex digits", "mismatch");
    RETURN;
  END;
  Pass("0x 64-bit literals");
END Test64Bit;

BEGIN
  passed := 0;
  failed := 0;

  WriteString("*** 0x Prefixed Hex Literal Tests ***"); WriteLn;
  TestConstAnd32Bit;
  Test64Bit;

  WriteLn;
  WriteString("Summary: ");
  WriteCard(passed, 0); WriteString(" passed, ");
  WriteCard(failed, 0); WriteString(" failed, ");
  WriteCard(passed + failed, 0); WriteString(" total."); WriteLn;

  IF failed > 0 THEN HALT; END;
END TestHexLiterals.
