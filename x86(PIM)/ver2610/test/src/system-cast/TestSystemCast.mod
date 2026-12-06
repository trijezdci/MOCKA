MODULE TestSystemCast;

(* Test SYSTEM.CAST Function *)

FROM SYSTEM IMPORT CAST, BYTE, ADDRESS;
FROM SysLib IMPORT exit;
FROM InOut IMPORT WriteString, WriteLn, WriteCard;

TYPE
  Bytes4 = ARRAY [0..3] OF BYTE;
  Pair16 = RECORD
    lo, hi : CARDINAL16;
  END;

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

PROCEDURE TestReal32Cast;
VAR
  r, r2      : REAL;
  c32, exp32 : CARDINAL32;
  i32        : INTEGER32;
BEGIN
  AnnounceTest("SYSTEM.CAST REAL <-> CARDINAL32/INTEGER32");
  r := 1.0;
  c32 := CAST(CARDINAL32, r);
  exp32 := 3F800000H;
  IF c32 # exp32 THEN Fail("1.0 -> 3F800000H") END;

  r2 := CAST(REAL, c32);
  IF r2 # 1.0 THEN Fail("3F800000H -> 1.0") END;

  r := -2.0;
  i32 := CAST(INTEGER32, r);
  exp32 := 0C0000000H;
  IF CAST(CARDINAL32, i32) # exp32 THEN Fail("-2.0 -> C0000000H") END;

  r2 := CAST(REAL, i32);
  IF r2 # -2.0 THEN Fail("C0000000H -> -2.0") END;

  (* Non-addressable expression cast *)
  c32 := CAST(CARDINAL32, r + 3.0);
  exp32 := 3F800000H;
  IF c32 # exp32 THEN Fail("expr (-2.0 + 3.0) -> 3F800000H") END;

  ReportTestStatus
END TestReal32Cast;

PROCEDURE TestLongReal64Cast;
VAR
  lr, lr2    : LONGREAL;
  c64, exp64 : CARDINAL64;
  i64        : INTEGER64;
BEGIN
  AnnounceTest("SYSTEM.CAST LONGREAL <-> CARDINAL64/INTEGER64");
  lr := 1.0;
  c64 := CAST(CARDINAL64, lr);
  exp64 := 3FF0000000000000H;
  IF c64 # exp64 THEN Fail("1.0 -> 3FF0000000000000H") END;

  lr2 := CAST(LONGREAL, c64);
  IF lr2 # 1.0 THEN Fail("3FF0000000000000H -> 1.0") END;

  lr := -2.0;
  i64 := CAST(INTEGER64, lr);
  exp64 := 0C000000000000000H;
  IF CAST(CARDINAL64, i64) # exp64 THEN Fail("-2.0 -> C000000000000000H") END;

  lr2 := CAST(LONGREAL, i64);
  IF lr2 # -2.0 THEN Fail("C000000000000000H -> -2.0") END;

  (* Non-addressable expression cast *)
  c64 := CAST(CARDINAL64, lr + 3.0);
  exp64 := 3FF0000000000000H;
  IF c64 # exp64 THEN Fail("expr (-2.0 + 3.0) -> 3FF0000000000000H") END;

  ReportTestStatus
END TestLongReal64Cast;

PROCEDURE TestWholeSignedUnsigned;
VAR
  i16 : INTEGER16;
  c16 : CARDINAL16;
  i32 : INTEGER32;
  c32 : CARDINAL32;
  i64 : INTEGER64;
  c64 : CARDINAL64;
BEGIN
  AnnounceTest("SYSTEM.CAST Signed <-> Unsigned Whole Types");
  i16 := -1;
  c16 := CAST(CARDINAL16, i16);
  IF c16 # 0FFFFH THEN Fail("i16 -1 -> 0FFFFH") END;
  IF CAST(INTEGER16, c16) # -1 THEN Fail("0FFFFH -> i16 -1") END;

  i32 := -1;
  c32 := CAST(CARDINAL32, i32);
  IF c32 # 0FFFFFFFFH THEN Fail("i32 -1 -> 0FFFFFFFFH") END;
  IF CAST(INTEGER32, c32) # -1 THEN Fail("0FFFFFFFFH -> i32 -1") END;

  i64 := -1;
  c64 := CAST(CARDINAL64, i64);
  IF c64 # 0FFFFFFFFFFFFFFFFH THEN Fail("i64 -1 -> 0FFFFFFFFFFFFFFFFH") END;
  IF CAST(INTEGER64, c64) # -1 THEN Fail("0FFFFFFFFFFFFFFFFH -> i64 -1") END;

  ReportTestStatus
END TestWholeSignedUnsigned;

PROCEDURE TestAggregateAndSetCast;
VAR
  b   : Bytes4;
  p   : Pair16;
  c32 : CARDINAL32;
  s   : BITSET;
  ch  : CHAR;
  o   : BYTE;
BEGIN
  AnnounceTest("SYSTEM.CAST Aggregates, BITSET, BYTE/CHAR");
  c32 := 12345678H;
  b := CAST(Bytes4, c32);
  IF (b[0] # CAST(BYTE, CHR(78H))) OR (b[1] # CAST(BYTE, CHR(56H)))
     OR (b[2] # CAST(BYTE, CHR(34H))) OR (b[3] # CAST(BYTE, CHR(12H))) THEN
    Fail("c32 -> Bytes4")
  END;

  p := CAST(Pair16, c32);
  IF (p.lo # 5678H) OR (p.hi # 1234H) THEN
    Fail("c32 -> Pair16")
  END;

  IF CAST(CARDINAL32, p) # 12345678H THEN
    Fail("Pair16 -> c32")
  END;

  s := {0, 31};
  IF CAST(CARDINAL32, s) # 80000001H THEN
    Fail("BITSET {0,31} -> 80000001H")
  END;

  ch := 'A';
  o := CAST(BYTE, ch);
  IF o # CAST(BYTE, CHR(41H)) THEN Fail("'A' -> BYTE(41H)") END;
  IF CAST(CHAR, o) # 'A' THEN Fail("BYTE(41H) -> 'A'") END;

  ReportTestStatus
END TestAggregateAndSetCast;

BEGIN
  totalTests := 0;
  passedTests := 0;
  failedTests := 0;

  WriteString("*** SYSTEM.CAST Tests ***");
  WriteLn;

  TestReal32Cast;
  TestLongReal64Cast;
  TestWholeSignedUnsigned;
  TestAggregateAndSetCast;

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
END TestSystemCast.
