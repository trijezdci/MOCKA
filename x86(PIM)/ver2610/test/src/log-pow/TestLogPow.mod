MODULE TestLogPow;

FROM InOut IMPORT WriteString, WriteLn, WriteCard;

CONST
  CLog2_1      = LOG2(1);
  CLog2_1024   = LOG2(1024);
  CLog2_Max64  = LOG2(MAX(CARDINAL64));
  CPow2_0      = POW2(0);
  CPow2_10     = POW2(10);
  CPow2_63     = POW2(63);
  CLog10_1     = LOG10(1);
  CLog10_999   = LOG10(999);
  CLog10_1000  = LOG10(1000);
  CLog10_Max64 = LOG10(MAX(CARDINAL64));
  CPow10_0     = POW10(0);
  CPow10_4     = POW10(4);
  CPow10_9     = POW10(9);
  CPow10_19    = POW10(19);

  CTyped16     = POW2(VAL(CARDINAL16, 15));
  CTyped32     = POW10(VAL(CARDINAL32, 9));
  CTyped64     = POW2(VAL(CARDINAL64, 40));

VAR
  TotalTests, FailedTests : CARDINAL;
  CurrentFailed : BOOLEAN;

PROCEDURE AnnounceTest ( name : ARRAY OF CHAR );
BEGIN
  INC(TotalTests);
  CurrentFailed := FALSE;
  WriteString("--- ");
  WriteString(name);
  WriteString(" ---");
  WriteLn
END AnnounceTest;

PROCEDURE Fail ( msg : ARRAY OF CHAR );
BEGIN
  CurrentFailed := TRUE;
  WriteString(" FAILED: ");
  WriteString(msg);
  WriteLn
END Fail;

PROCEDURE ReportTestStatus;
BEGIN
  IF CurrentFailed THEN
    INC(FailedTests)
  ELSE
    WriteString(" passed");
    WriteLn
  END
END ReportTestStatus;

PROCEDURE TestConstFolding;
VAR
  c16 : CARDINAL16;
  c32 : CARDINAL32;
  c64 : CARDINAL64;
BEGIN
  AnnounceTest("Compile-time CONST folding (LOG2, POW2, LOG10, POW10)");

  IF CLog2_1 # 0 THEN Fail("CONST LOG2(1) # 0") END;
  IF CLog2_1024 # 10 THEN Fail("CONST LOG2(1024) # 10") END;
  c64 := CLog2_Max64;
  IF c64 # 63 THEN Fail("CONST LOG2(MAX(CARDINAL64)) # 63") END;

  IF CPow2_0 # 1 THEN Fail("CONST POW2(0) # 1") END;
  IF CPow2_10 # 1024 THEN Fail("CONST POW2(10) # 1024") END;
  c64 := CPow2_63;
  IF c64 # 8000000000000000H THEN Fail("CONST POW2(63) # 2^63") END;

  IF CLog10_1 # 0 THEN Fail("CONST LOG10(1) # 0") END;
  IF CLog10_999 # 2 THEN Fail("CONST LOG10(999) # 2") END;
  IF CLog10_1000 # 3 THEN Fail("CONST LOG10(1000) # 3") END;
  c64 := CLog10_Max64;
  IF c64 # 19 THEN Fail("CONST LOG10(MAX(CARDINAL64)) # 19") END;

  IF CPow10_0 # 1 THEN Fail("CONST POW10(0) # 1") END;
  IF CPow10_4 # 10000 THEN Fail("CONST POW10(4) # 10000") END;
  IF CPow10_9 # 1000000000 THEN Fail("CONST POW10(9) # 1000000000") END;
  c64 := CPow10_19;
  IF c64 # 10000000000000000000 THEN Fail("CONST POW10(19) # 10^19") END;

  c16 := CTyped16;
  IF c16 # 32768 THEN Fail("CONST POW2(CARDINAL16(15)) # 32768") END;
  c32 := CTyped32;
  IF c32 # 1000000000 THEN Fail("CONST POW10(CARDINAL32(9)) # 10^9") END;
  c64 := CTyped64;
  IF c64 # 10000000000H THEN Fail("CONST POW2(CARDINAL64(40)) # 2^40") END;

  (* In-expression constant folding *)
  IF LOG2(VAL(CARDINAL16, 256)) # VAL(CARDINAL16, 8) THEN
    Fail("expr LOG2(CARDINAL16(256)) # 8")
  END;
  c64 := LOG10(VAL(CARDINAL64, 1000000000000));
  IF c64 # 12 THEN
    Fail("expr LOG10(CARDINAL64(10^12)) # 12")
  END;

  ReportTestStatus
END TestConstFolding;

PROCEDURE TestRuntimeCard16;
VAR
  x, r : CARDINAL16;
BEGIN
  AnnounceTest("Runtime CARDINAL16 (LOG2, POW2, LOG10, POW10)");

  x := 1;
  r := LOG2(x);
  IF r # 0 THEN Fail("CARDINAL16 LOG2(1) # 0") END;

  x := 1023;
  r := LOG2(x);
  IF r # 9 THEN Fail("CARDINAL16 LOG2(1023) # 9") END;

  x := 65535;
  r := LOG2(x);
  IF r # 15 THEN Fail("CARDINAL16 LOG2(65535) # 15") END;

  x := 0;
  r := POW2(x);
  IF r # 1 THEN Fail("CARDINAL16 POW2(0) # 1") END;

  x := 15;
  r := POW2(x);
  IF r # 32768 THEN Fail("CARDINAL16 POW2(15) # 32768") END;

  x := 999;
  r := LOG10(x);
  IF r # 2 THEN Fail("CARDINAL16 LOG10(999) # 2") END;

  x := 1000;
  r := LOG10(x);
  IF r # 3 THEN Fail("CARDINAL16 LOG10(1000) # 3") END;

  x := 65535;
  r := LOG10(x);
  IF r # 4 THEN Fail("CARDINAL16 LOG10(65535) # 4") END;

  x := 4;
  r := POW10(x);
  IF r # 10000 THEN Fail("CARDINAL16 POW10(4) # 10000") END;

  ReportTestStatus
END TestRuntimeCard16;

PROCEDURE TestRuntimeCard32;
VAR
  x, r : CARDINAL32;
BEGIN
  AnnounceTest("Runtime CARDINAL32 (LOG2, POW2, LOG10, POW10)");

  x := 1;
  r := LOG2(x);
  IF r # 0 THEN Fail("CARDINAL32 LOG2(1) # 0") END;

  x := 65536;
  r := LOG2(x);
  IF r # 16 THEN Fail("CARDINAL32 LOG2(65536) # 16") END;

  x := MAX(CARDINAL32);
  r := LOG2(x);
  IF r # 31 THEN Fail("CARDINAL32 LOG2(MAX) # 31") END;

  x := 31;
  r := POW2(x);
  IF r # 80000000H THEN Fail("CARDINAL32 POW2(31) # 80000000H") END;

  x := 999999999;
  r := LOG10(x);
  IF r # 8 THEN Fail("CARDINAL32 LOG10(10^9 - 1) # 8") END;

  x := 1000000000;
  r := LOG10(x);
  IF r # 9 THEN Fail("CARDINAL32 LOG10(10^9) # 9") END;

  x := MAX(CARDINAL32);
  r := LOG10(x);
  IF r # 9 THEN Fail("CARDINAL32 LOG10(MAX) # 9") END;

  x := 9;
  r := POW10(x);
  IF r # 1000000000 THEN Fail("CARDINAL32 POW10(9) # 10^9") END;

  ReportTestStatus
END TestRuntimeCard32;

PROCEDURE TestRuntimeCard64;
VAR
  x, r : CARDINAL64;
BEGIN
  AnnounceTest("Runtime CARDINAL64 (LOG2, POW2, LOG10, POW10)");

  x := 1;
  r := LOG2(x);
  IF r # 0 THEN Fail("CARDINAL64 LOG2(1) # 0") END;

  x := 100000000H; (* 2^32 *)
  r := LOG2(x);
  IF r # 32 THEN Fail("CARDINAL64 LOG2(2^32) # 32") END;

  x := MAX(CARDINAL64);
  r := LOG2(x);
  IF r # 63 THEN Fail("CARDINAL64 LOG2(MAX) # 63") END;

  x := 40;
  r := POW2(x);
  IF r # 10000000000H THEN Fail("CARDINAL64 POW2(40) # 2^40") END;

  x := 63;
  r := POW2(x);
  IF r # 8000000000000000H THEN Fail("CARDINAL64 POW2(63) # 2^63") END;

  x := 999999999999999999; (* 10^18 - 1 *)
  r := LOG10(x);
  IF r # 17 THEN Fail("CARDINAL64 LOG10(10^18 - 1) # 17") END;

  x := 1000000000000000000; (* 10^18 *)
  r := LOG10(x);
  IF r # 18 THEN Fail("CARDINAL64 LOG10(10^18) # 18") END;

  x := MAX(CARDINAL64);
  r := LOG10(x);
  IF r # 19 THEN Fail("CARDINAL64 LOG10(MAX) # 19") END;

  x := 19;
  r := POW10(x);
  IF r # 10000000000000000000 THEN Fail("CARDINAL64 POW10(19) # 10^19") END;

  ReportTestStatus
END TestRuntimeCard64;

BEGIN
  TotalTests := 0;
  FailedTests := 0;
  WriteString("*** LOG2 / POW2 / LOG10 / POW10 Tests ***");
  WriteLn;
  TestConstFolding;
  TestRuntimeCard16;
  TestRuntimeCard32;
  TestRuntimeCard64;
  WriteLn;
  WriteString("Summary: ");
  WriteCard(TotalTests - FailedTests, 1);
  WriteString(" passed, ");
  WriteCard(FailedTests, 1);
  WriteString(" failed, ");
  WriteCard(TotalTests, 1);
  WriteString(" total.");
  WriteLn
END TestLogPow.
