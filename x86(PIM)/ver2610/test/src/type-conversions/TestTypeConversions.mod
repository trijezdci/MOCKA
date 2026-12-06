MODULE TestTypeConversions;

(* Type Conversion Tests *)

FROM InOut IMPORT WriteString, WriteLn, WriteCard;
FROM SysLib IMPORT exit;

VAR
  totalTests, passedTests, failedTests : CARDINAL;
  currentTestFailed : BOOLEAN;

PROCEDURE AnnounceTest ( name : ARRAY OF CHAR );
BEGIN
  INC(totalTests);
  currentTestFailed := FALSE;
  WriteString("--- ");
  WriteString(name);
  WriteString(" ---");
  WriteLn
END AnnounceTest;

PROCEDURE Fail ( reason : ARRAY OF CHAR );
BEGIN
  IF NOT currentTestFailed THEN
    WriteString(" FAILED: ");
    WriteString(reason);
    WriteLn;
    currentTestFailed := TRUE
  END
END Fail;

PROCEDURE ReportTestStatus;
BEGIN
  IF NOT currentTestFailed THEN
    INC(passedTests);
    WriteString(" passed");
    WriteLn
  ELSE
    INC(failedTests)
  END
END ReportTestStatus;

PROCEDURE ApproxEqR ( a, b, eps : REAL ) : BOOLEAN;
VAR
  d : REAL;
BEGIN
  d := a - b;
  IF d < 0.0 THEN d := -d END;
  RETURN d <= eps
END ApproxEqR;

PROCEDURE ApproxEqLR ( a, b, eps : LONGREAL ) : BOOLEAN;
VAR
  d : LONGREAL;
BEGIN
  d := a - b;
  IF d < 0.0 THEN d := -d END;
  RETURN d <= eps
END ApproxEqLR;

PROCEDURE TestWholeToRealConst;
CONST
  CR16 = VAL(REAL, VAL(CARDINAL16, 1234));
  CR32 = VAL(REAL, VAL(CARDINAL32, 3000000000));
  CR64 = VAL(LONGREAL, VAL(CARDINAL64, 10000000000000000000));
  IR16 = VAL(REAL, VAL(INTEGER16, -1234));
  IR32 = VAL(REAL, VAL(INTEGER32, -2000000));
  IR64 = VAL(LONGREAL, VAL(INTEGER64, -5000000000000));
BEGIN
  AnnounceTest("VAL Whole -> REAL/LONGREAL (Constant Folding)");
  IF NOT ApproxEqR(CR16, 1234.0, 0.01) THEN Fail("CR16") END;
  IF NOT ApproxEqR(CR32, 3000000000.0, 1024.0) THEN Fail("CR32") END;
  IF NOT ApproxEqLR(CR64, 10000000000000000000.0, 4096.0) THEN Fail("CR64") END;
  IF NOT ApproxEqR(IR16, -1234.0, 0.01) THEN Fail("IR16") END;
  IF NOT ApproxEqR(IR32, -2000000.0, 1.0) THEN Fail("IR32") END;
  IF NOT ApproxEqLR(IR64, -5000000000000.0, 1.0) THEN Fail("IR64") END;
  ReportTestStatus
END TestWholeToRealConst;

PROCEDURE TestWholeToRealRuntime;
VAR
  c16 : CARDINAL16;
  c32 : CARDINAL32;
  c64 : CARDINAL64;
  i16 : INTEGER16;
  i32 : INTEGER32;
  i64 : INTEGER64;
  r   : REAL;
  lr  : LONGREAL;
BEGIN
  AnnounceTest("VAL Whole -> REAL/LONGREAL (Runtime)");
  c16 := 4321;
  r := VAL(REAL, c16);
  IF NOT ApproxEqR(r, 4321.0, 0.01) THEN Fail("c16 -> REAL") END;

  c32 := 3500000000;
  lr := VAL(LONGREAL, c32);
  IF NOT ApproxEqLR(lr, 3500000000.0, 1.0) THEN Fail("c32 -> LONGREAL") END;

  c64 := 12000000000000000000;
  lr := VAL(LONGREAL, c64);
  IF NOT ApproxEqLR(lr, 12000000000000000000.0, 4096.0) THEN Fail("c64 -> LONGREAL") END;

  i16 := -4321;
  r := VAL(REAL, i16);
  IF NOT ApproxEqR(r, -4321.0, 0.01) THEN Fail("i16 -> REAL") END;

  i32 := -1234567;
  lr := VAL(LONGREAL, i32);
  IF NOT ApproxEqLR(lr, -1234567.0, 0.01) THEN Fail("i32 -> LONGREAL") END;

  i64 := -9000000000000;
  lr := VAL(LONGREAL, i64);
  IF NOT ApproxEqLR(lr, -9000000000000.0, 1.0) THEN Fail("i64 -> LONGREAL") END;

  ReportTestStatus
END TestWholeToRealRuntime;

PROCEDURE TestRealToWholeConst;
CONST
  C16 = VAL(CARDINAL16, 42.99);
  C32 = VAL(CARDINAL32, 3000000000.75);
  C64 = VAL(CARDINAL64, 10000000000000000000.0);
  I16 = VAL(INTEGER16, -42.99);
  I32 = VAL(INTEGER32, -123456.89);
  I64 = VAL(INTEGER64, -5000000000000.9);
BEGIN
  AnnounceTest("VAL REAL/LONGREAL -> Whole (Constant Folding)");
  IF C16 # 42 THEN Fail("C16") END;
  IF C32 # 3000000000 THEN Fail("C32") END;
  IF C64 # 10000000000000000000 THEN Fail("C64") END;
  IF I16 # -42 THEN Fail("I16") END;
  IF I32 # -123456 THEN Fail("I32") END;
  IF I64 # -5000000000000 THEN Fail("I64") END;
  ReportTestStatus
END TestRealToWholeConst;

PROCEDURE TestRealToWholeRuntime;
VAR
  r   : REAL;
  lr  : LONGREAL;
  c16 : CARDINAL16;
  c32 : CARDINAL32;
  c64 : CARDINAL64;
  i16 : INTEGER16;
  i32 : INTEGER32;
  i64 : INTEGER64;
BEGIN
  AnnounceTest("VAL REAL/LONGREAL -> Whole (Runtime)");
  r := 98.76;
  c16 := VAL(CARDINAL16, r);
  IF c16 # 98 THEN Fail("REAL -> c16") END;

  lr := 3200000000.95;
  c32 := VAL(CARDINAL32, lr);
  IF c32 # 3200000000 THEN Fail("LONGREAL -> c32") END;

  lr := 11000000000000000000.0;
  c64 := VAL(CARDINAL64, lr);
  IF c64 # 11000000000000000000 THEN Fail("LONGREAL -> c64") END;

  r := -98.76;
  i16 := VAL(INTEGER16, r);
  IF i16 # -98 THEN Fail("REAL -> i16") END;

  lr := -7654321.99;
  i32 := VAL(INTEGER32, lr);
  IF i32 # -7654321 THEN Fail("LONGREAL -> i32") END;

  lr := -8000000000000.75;
  i64 := VAL(INTEGER64, lr);
  IF i64 # -8000000000000 THEN Fail("LONGREAL -> i64") END;

  ReportTestStatus
END TestRealToWholeRuntime;

PROCEDURE TestRealToReal;
CONST
  LR_C = VAL(LONGREAL, 3.25);
  R_C  = VAL(REAL, LR_C);
VAR
  r  : REAL;
  lr : LONGREAL;
BEGIN
  AnnounceTest("VAL REAL <-> LONGREAL");
  IF NOT ApproxEqLR(LR_C, 3.25, 0.0001) THEN Fail("const REAL -> LONGREAL") END;
  IF NOT ApproxEqR(R_C, 3.25, 0.0001) THEN Fail("const LONGREAL -> REAL") END;
  r := -12.5;
  lr := VAL(LONGREAL, r);
  IF NOT ApproxEqLR(lr, -12.5, 0.0001) THEN Fail("var REAL -> LONGREAL") END;
  lr := 64.75;
  r := VAL(REAL, lr);
  IF NOT ApproxEqR(r, 64.75, 0.0001) THEN Fail("var LONGREAL -> REAL") END;
  ReportTestStatus
END TestRealToReal;

PROCEDURE TestDoubleColonConst;
CONST
  CR16  = 1234 :: CARDINAL16 :: REAL;
  CR32  = 3000000000 :: CARDINAL32 :: LONGREAL;
  CR64  = 10000000000000000000 :: CARDINAL64 :: LONGREAL;
  IR16  = (-1234) :: INTEGER16 :: REAL;
  IR64  = (-5000000000000) :: INTEGER64 :: LONGREAL;
  C16   = 42.99 :: CARDINAL16;
  C32   = 3000000000.75 :: CARDINAL32;
  I64   = (-5000000000000.9) :: INTEGER64;
  CHAIN = 42 :: CARDINAL32 :: REAL :: LONGREAL :: INTEGER16;
  EXPR  = (100 + 23) :: REAL + 0.5;
BEGIN
  AnnounceTest(":: Operator (Constant Folding & Chaining)");
  IF NOT ApproxEqR(CR16, 1234.0, 0.01) THEN Fail("CR16") END;
  IF NOT ApproxEqLR(CR32, 3000000000.0, 1.0) THEN Fail("CR32") END;
  IF NOT ApproxEqLR(CR64, 10000000000000000000.0, 4096.0) THEN Fail("CR64") END;
  IF NOT ApproxEqR(IR16, -1234.0, 0.01) THEN Fail("IR16") END;
  IF NOT ApproxEqLR(IR64, -5000000000000.0, 1.0) THEN Fail("IR64") END;
  IF C16 # 42 THEN Fail("C16") END;
  IF C32 # 3000000000 THEN Fail("C32") END;
  IF I64 # -5000000000000 THEN Fail("I64") END;
  IF CHAIN # 42 THEN Fail("CHAIN") END;
  IF NOT ApproxEqR(EXPR, 123.5, 0.01) THEN Fail("EXPR") END;
  ReportTestStatus
END TestDoubleColonConst;

PROCEDURE TestDoubleColonRuntime;
VAR
  c16 : CARDINAL16;
  c32 : CARDINAL32;
  c64 : CARDINAL64;
  i16 : INTEGER16;
  i32 : INTEGER32;
  i64 : INTEGER64;
  r   : REAL;
  lr  : LONGREAL;
BEGIN
  AnnounceTest(":: Operator (Runtime Conversions & Precedence)");
  c16 := 4321;
  r := c16 :: REAL;
  IF NOT ApproxEqR(r, 4321.0, 0.01) THEN Fail("c16 :: REAL") END;

  c32 := 3500000000;
  lr := c32 :: LONGREAL;
  IF NOT ApproxEqLR(lr, 3500000000.0, 1.0) THEN Fail("c32 :: LONGREAL") END;

  c64 := 12000000000000000000;
  lr := c64 :: LONGREAL;
  IF NOT ApproxEqLR(lr, 12000000000000000000.0, 4096.0) THEN Fail("c64 :: LONGREAL") END;

  i16 := -4321;
  r := i16 :: REAL;
  IF NOT ApproxEqR(r, -4321.0, 0.01) THEN Fail("i16 :: REAL") END;

  i64 := -9000000000000;
  lr := i64 :: LONGREAL;
  IF NOT ApproxEqLR(lr, -9000000000000.0, 1.0) THEN Fail("i64 :: LONGREAL") END;

  lr := 3200000000.95;
  c32 := lr :: CARDINAL32;
  IF c32 # 3200000000 THEN Fail("lr :: CARDINAL32") END;

  lr := -8000000000000.75;
  i64 := lr :: INTEGER64;
  IF i64 # -8000000000000 THEN Fail("lr :: INTEGER64") END;

  i32 := 50;
  r := -i32 :: REAL + 2.5;
  IF NOT ApproxEqR(r, -47.5, 0.01) THEN Fail("precedence -i32 :: REAL + 2.5") END;

  c32 := 123456;
  IF (c32 :: LONGREAL :: CARDINAL32) # 123456 THEN Fail("chained ::") END;

  ReportTestStatus
END TestDoubleColonRuntime;

BEGIN
  totalTests := 0;
  passedTests := 0;
  failedTests := 0;

  WriteString("*** Numeric Type Conversion Tests ***");
  WriteLn;

  TestWholeToRealConst;
  TestWholeToRealRuntime;
  TestRealToWholeConst;
  TestRealToWholeRuntime;
  TestRealToReal;
  TestDoubleColonConst;
  TestDoubleColonRuntime;

  WriteLn;
  WriteString("Summary: ");
  WriteCard(passedTests, 1);
  WriteString(" passed, ");
  WriteCard(failedTests, 1);
  WriteString(" failed, ");
  WriteCard(totalTests, 1);
  WriteString(" total.");
  WriteLn;

  IF failedTests > 0 THEN
    exit(1)
  ELSE
    exit(0)
  END
END TestTypeConversions.

