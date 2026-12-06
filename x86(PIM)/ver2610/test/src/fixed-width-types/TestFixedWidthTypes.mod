MODULE TestFixedWidthTypes;

(* Tests for CARDINAL16/32/64 and INTEGER16/32/64 *)

FROM SYSTEM IMPORT TSIZE;
FROM InOut IMPORT WriteString, WriteCard, WriteLn;
FROM SysLib IMPORT exit;

VAR
  c16  : CARDINAL16;
  c32  : CARDINAL32;
  c64,
  c64b : CARDINAL64;
  i16  : INTEGER16;
  i32  : INTEGER32;
  i64,
  i64b : INTEGER64;

  sc   : SHORTCARD;
  c    : CARDINAL;
  lc   : LONGCARD;
  si   : SHORTINT;
  i    : INTEGER;
  li   : LONGINT;
  
  c64A : ARRAY [0..2] OF CARDINAL64;
  i64A : ARRAY [0..2] OF INTEGER64;
  
  passed, failed : CARDINAL; 
  
PROCEDURE sumC64 ( left, right : CARDINAL64 ) : CARDINAL64;
BEGIN
  RETURN left + right
END sumC64;

PROCEDURE diffI64 ( left, right : INTEGER64 ) : INTEGER64;
BEGIN
  RETURN left - right
END diffI64;

PROCEDURE ModifyInSitu ( VAR n : CARDINAL64; VAR i : INTEGER64 );
BEGIN
  INC(n, 100000000H);
  DEC(i, 100000000H)
END ModifyInSitu;

PROCEDURE AnnounceTest ( str : ARRAY OF CHAR );
BEGIN
  WriteString("--- ");
  WriteString(str);
  WriteString(" ---");
  WriteLn
END AnnounceTest;

CONST
  PassedNotice = " passed";
  FailedNotice = " failed";

TYPE TestStatus = ( Passed, Failed );

PROCEDURE ReportTestStatus ( stat : TestStatus );
BEGIN
  IF stat = Passed THEN
    WriteString(PassedNotice);
    INC(passed)
  ELSE
    WriteString(FailedNotice);
    INC(failed)
  END; (* IF *)
  WriteLn
END ReportTestStatus;


BEGIN
  WriteString("*** Fixed-Width Integer/Cardinal Types Test ***"); WriteLn;
  
  passed := 0; failed := 0;

  AnnounceTest("16/32-bit Types and Aliases");

  c16 := 65535;
  sc  := c16;
  c32 := 4000000000;
  c   := c32;
  lc  := c32;

  i16 := -32768;
  si  := i16;
  i32 := -2000000000;
  i   := i32;
  li  := i32;

  IF (TSIZE(CARDINAL16) = 2) AND (TSIZE(SHORTCARD) = 2)
    AND (TSIZE(CARDINAL32) = 4) AND (TSIZE(CARDINAL) = 4) AND (TSIZE(LONGCARD) = 4)
    AND (TSIZE(INTEGER16) = 2) AND (TSIZE(SHORTINT) = 2)
    AND (TSIZE(INTEGER32) = 4) AND (TSIZE(INTEGER) = 4) AND (TSIZE(LONGINT) = 4)
    AND (c16 = sc) AND (c32 = c) AND (c32 = lc)
    AND (i16 = si) AND (i32 = i) AND (i32 = li)
    AND (MIN(CARDINAL16) = 0) AND (MAX(CARDINAL16) = 65535)
    AND (MIN(INTEGER16) = -32768) AND (MAX(INTEGER16) = 32767)
    AND (MIN(INTEGER32) = MIN(LONGINT)) AND (MAX(INTEGER32) = MAX(LONGINT)) THEN
    ReportTestStatus(Passed)
  ELSE
    ReportTestStatus(Failed)
  END; (* IF *)
  
  AnnounceTest("64-bit Size, Boundary and Literal Tests");

  c64  := 0FFFFFFFFFFFFFFFFH;
  c64b := c64;
  i64  := 07FFFFFFFFFFFFFFFH;
  i64b := i64;

  IF (TSIZE(CARDINAL64) = 8) AND (TSIZE(INTEGER64) = 8)
    AND (SIZE(c64) = 8) AND (SIZE(i64) = 8)
    AND (c64 = c64b) AND (i64 = i64b)
    AND (MIN(CARDINAL64) = 0) AND (MAX(CARDINAL64) = 0FFFFFFFFFFFFFFFFH)
    AND (MAX(INTEGER64) = 07FFFFFFFFFFFFFFFH)
    AND (MIN(INTEGER64) = -07FFFFFFFFFFFFFFFH - 1) THEN
    ReportTestStatus(Passed)
  ELSE
    ReportTestStatus(Failed)
  END; (* IF *)

  AnnounceTest("CARDINAL64 Carry, Borrow, Mul, DIV and MOD");

  c64 := 0FFFFFFFFH;
  c64 := c64 + 1;
  c64b := c64 - 1;
  IF (c64 = 100000000H) AND (c64b = 0FFFFFFFFH) THEN
    c64  := 1000000000;
    c64b := c64 * 1000;
    IF (c64b = 1000000000000)
      AND (c64b DIV 1000 = 1000000000)
      AND (c64b MOD 997 = (1000000000000 MOD 997)) THEN
      ReportTestStatus(Passed)
    ELSE
      ReportTestStatus(Failed)
    END
  ELSE
    ReportTestStatus(Failed)
  END; (* IF *)

  AnnounceTest("INTEGER64 Negation, ABS, Add, Sub, DIV and MOD");

  i64  := -1000000000000;
  i64b := -i64;
  IF (i64b = 1000000000000)
    AND (ABS(i64) = 1000000000000)
    AND (i64 + 1000000000000 = 0)
    AND (i64 - 5 = -1000000000005)
    AND (-1000000000003 DIV 1000 = -1000000000)
    AND (-1000000000003 MOD 1000 = -3) THEN
    ReportTestStatus(Passed)
  ELSE
    ReportTestStatus(Failed)
  END; (* IF *)

  AnnounceTest("64-bit INC, DEC and ODD");

  c64 := 0FFFFFFFFH;
  INC(c64);
  i64 := 0;
  DEC(i64);
  IF (c64 = 100000000H) AND (NOT ODD(c64))
    AND (i64 = -1) AND ODD(i64) THEN
    DEC(c64);
    INC(i64);
    IF (c64 = 0FFFFFFFFH) AND ODD(c64)
      AND (i64 = 0) AND (NOT ODD(i64)) THEN
      ReportTestStatus(Passed)
    ELSE
      ReportTestStatus(Failed)
    END
  ELSE
    ReportTestStatus(Failed)
  END; (* IF *)

  AnnounceTest("64-bit Relational Operators Across Dword Boundaries");

  c64  := 100000000H; (* high = 1, low = 0 *)
  c64b := 0FFFFFFFFH; (* high = 0, low = 0FFFFFFFFH *)
  i64  := -100000000H;
  i64b := -1;
  IF (c64b < c64) AND (c64b <= c64) AND (c64 > c64b) AND (c64 >= c64b)
    AND (c64 <= c64) AND (c64 >= c64)
    AND (i64 < i64b) AND (i64 <= i64b) AND (i64b > i64) AND (i64b >= i64)
    AND (i64 <= i64) AND (i64 >= i64) THEN
    ReportTestStatus(Passed)
  ELSE
    ReportTestStatus(Failed)
  END; (* IF *)

  AnnounceTest("VAL Conversions Between 32-bit and 64-bit Types");

  c32 := 3000000000;
  c64 := VAL(CARDINAL64, c32);
  i32 := -1500000000;
  i64 := VAL(INTEGER64, i32);
  IF (c64 = 3000000000) AND (VAL(CARDINAL32, c64) = 3000000000)
    AND (i64 = -1500000000) AND (VAL(INTEGER32, i64) = -1500000000) THEN
    ReportTestStatus(Passed)
  ELSE
    ReportTestStatus(Failed)
  END; (* IF *)

  AnnounceTest("64-bit Function Calls, VAR Parameters and Arrays");

  c64A[0] := 100000000H;
  c64A[1] := 200000000H;
  c64A[2] := sumC64(c64A[0], c64A[1]);

  i64A[0] := -100000000H;
  i64A[1] := 200000000H;
  i64A[2] := diffI64(i64A[0], i64A[1]);

  ModifyInSitu(c64A[2], i64A[2]);

  IF (c64A[2] = 400000000H) AND (i64A[2] = -400000000H) THEN
    ReportTestStatus(Passed)
  ELSE
    ReportTestStatus(Failed)
  END; (* IF *)

  WriteLn;
  WriteString("Summary: ");
  WriteCard(passed, 1); WriteString(" passed, ");
  WriteCard(failed, 1); WriteString(" failed, ");
  WriteCard(passed + failed, 1); WriteString(" total.");
  WriteLn;

  IF failed = 0 THEN
    exit(0)
  ELSE
    exit(1)
  END (* IF *)
END TestFixedWidthTypes.

