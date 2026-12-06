MODULE TestBitShifts;

(* Tests for bit shift operations SHL, SHR and ASHR *)

FROM SYSTEM IMPORT BYTE, CAST, SHL, SHR, ASHR;
FROM InOut IMPORT WriteString, WriteLn, WriteCard;

TYPE
  Bytes2 = ARRAY [0..1] OF CHAR;
  Bytes4 = ARRAY [0..3] OF CHAR;
  Bytes8 = ARRAY [0..7] OF CHAR;

CONST
  CShl8   = SHL(CHR(0x81), 1);
  CShr8   = SHR(CHR(0x81), 1);
  CASHr8  = ASHR(CHR(0x80), 7);

  CShl16  = SHL(VAL(CARDINAL16, 0x1234), 4);
  CShr16  = SHR(VAL(CARDINAL16, 0x8001), 15);
  CASHr16 = ASHR(VAL(INTEGER16, -16), 2);

  CShl32  = SHL(VAL(CARDINAL32, 0x12345678), 8);
  CShr32  = SHR(VAL(CARDINAL32, 0x80000001), 31);
  CASHr32 = ASHR(VAL(INTEGER32, -1024), 5);

  CShl64  = SHL(VAL(CARDINAL64, 0x0000000100000001), 32);
  CShr64  = SHR(VAL(CARDINAL64, 0x8000000000000001), 63);
  CASHr64 = ASHR(VAL(INTEGER64, -64), 3);

  CShlOver8   = SHL(CHR(0x81), 8);
  CASHrOver8  = ASHR(CHR(0x80), 99);
  CASHrOver16 = ASHR(VAL(INTEGER16, -16), 16);
  CShrOver32  = SHR(VAL(CARDINAL32, 0x80000001), 64);
  CASHrOver64 = ASHR(VAL(INTEGER64, -64), 100);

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

PROCEDURE TestConstFolding;
BEGIN
  IF (ORD(CShl8) # 0x02) OR (ORD(CShr8) # 0x40) OR (ORD(CASHr8) # 0xFF) THEN
    Fail("Compile-time CONST folding (SHL, SHR, ASHR)", "8-bit mismatch");
    RETURN;
  END;
  IF (CShl16 # 0x2340) OR (CShr16 # 1) OR (CASHr16 # -4) THEN
    Fail("Compile-time CONST folding (SHL, SHR, ASHR)", "16-bit mismatch");
    RETURN;
  END;
  IF (CShl32 # 0x34567800) OR (CShr32 # 1) OR (CASHr32 # -32) THEN
    Fail("Compile-time CONST folding (SHL, SHR, ASHR)", "32-bit mismatch");
    RETURN;
  END;
  IF (CShl64 # 0x0000000100000000) OR (CShr64 # 1) OR (CASHr64 # -8) THEN
    Fail("Compile-time CONST folding (SHL, SHR, ASHR)", "64-bit mismatch");
    RETURN;
  END;
  IF (ORD(CShlOver8) # 0) OR (ORD(CASHrOver8) # 0xFF)
     OR (CASHrOver16 # -1) OR (CShrOver32 # 0)
     OR (CASHrOver64 # -1) THEN
    Fail("Compile-time CONST folding (SHL, SHR, ASHR)", "overshift mismatch");
    RETURN;
  END;  
  Pass("Compile-time CONST folding (SHL, SHR, ASHR)");
END TestConstFolding;

PROCEDURE TestRuntime8And16;
VAR
  b   : BYTE;
  c   : CHAR;
  u16 : CARDINAL16;
  i16 : INTEGER16;
  a2  : Bytes2;
  n   : CARDINAL;
BEGIN
  b := CAST(BYTE, CHR(0xA5));
  n := 4;
  IF (ORD(CAST(CHAR, SHL(b, n))) # 0x50)
     OR (ORD(CAST(CHAR, SHR(b, n))) # 0x0A)
     OR (ORD(CAST(CHAR, ASHR(b, n))) # 0xFA) THEN
    Fail("Runtime 8-bit and 16-bit shifts", "BYTE shift mismatch");
    RETURN;
  END;
  c := CHR(0x80);
  n := 8;
  IF (ORD(SHL(c, n)) # 0) OR (ORD(SHR(c, n)) # 0)
     OR (ORD(ASHR(c, n)) # 0xFF) THEN
    Fail("Runtime 8-bit and 16-bit shifts", "8-bit overshift mismatch");
    RETURN;
  END;

  u16 := 0x8001;
  i16 := -1024;
  n := 4;
  IF (SHL(u16, n) # 0x0010) OR (SHR(u16, n) # 0x0800)
     OR (ASHR(i16, n) # -64) THEN
    Fail("Runtime 8-bit and 16-bit shifts", "16-bit shift mismatch");
    RETURN;
  END;
  n := 16;
  IF (SHL(u16, n) # 0) OR (SHR(u16, n) # 0) OR (ASHR(i16, n) # -1) THEN
    Fail("Runtime 8-bit and 16-bit shifts", "16-bit overshift mismatch");
    RETURN;
  END;

  a2[0] := CHR(0x01); a2[1] := CHR(0x00);
  n := 8;
  a2 := SHL(a2, n);
  IF (ORD(a2[0]) # 0x00) OR (ORD(a2[1]) # 0x01) THEN
    Fail("Runtime 8-bit and 16-bit shifts", "Bytes2 shift mismatch");
    RETURN;
  END;

  Pass("Runtime 8-bit and 16-bit shifts");
END TestRuntime8And16;

PROCEDURE TestRuntime32;
VAR
  u32 : CARDINAL32;
  i32 : INTEGER32;
  bs  : BITSET;
  a4  : Bytes4;
  n   : CARDINAL;
BEGIN
  u32 := 0x80000001;
  i32 := -1024;
  n := 0;
  IF (SHL(u32, n) # u32) OR (SHR(u32, n) # u32) OR (ASHR(i32, n) # i32) THEN
    Fail("Runtime 32-bit shifts", "shift by 0 mismatch");
    RETURN;
  END;
  n := 4;
  IF (SHL(u32, n) # 0x00000010) OR (SHR(u32, n) # 0x08000000)
     OR (ASHR(i32, n) # -64) THEN
    Fail("Runtime 32-bit shifts", "shift by 4 mismatch");
    RETURN;
  END;
  n := 32;
  IF (SHL(u32, n) # 0) OR (SHR(u32, n) # 0) OR (ASHR(i32, n) # -1) THEN
    Fail("Runtime 32-bit shifts", "32-bit overshift mismatch");
    RETURN;
  END;

  bs := {0, 31};
  n := 1;
  IF SHR(bs, n) # {30} THEN
    Fail("Runtime 32-bit shifts", "BITSET shift mismatch");
    RETURN;
  END;

  a4[0] := 'A'; a4[1] := 'B'; a4[2] := 'C'; a4[3] := 'D';
  n := 8;
  a4 := SHL(a4, n);
  IF (ORD(a4[0]) # 0) OR (a4[1] # 'A')
     OR (a4[2] # 'B') OR (a4[3] # 'C') THEN
    Fail("Runtime 32-bit shifts", "Bytes4 shift mismatch");
    RETURN;
  END;

  Pass("Runtime 32-bit shifts");
END TestRuntime32;

PROCEDURE TestRuntime64;
VAR
  u64 : CARDINAL64;
  i64 : INTEGER64;
  a8  : Bytes8;
  n   : CARDINAL;
BEGIN
  u64 := 0x8000000000000001;
  i64 := -1024;
  n := 0;
  IF (SHL(u64, n) # u64) OR (SHR(u64, n) # u64) OR (ASHR(i64, n) # i64) THEN
    Fail("Runtime 64-bit shifts", "shift by 0 mismatch");
    RETURN;
  END;
  n := 32;
  IF (SHL(u64, n) # 0x0000000100000000)
     OR (SHR(u64, n) # 0x0000000080000000) THEN
    Fail("Runtime 64-bit shifts", "shift by 32 mismatch");
    RETURN;
  END;
  n := 33;
  IF (SHL(u64, n) # 0x0000000200000000)
     OR (SHR(u64, n) # 0x0000000040000000)
     OR (ASHR(i64, 5) # -32) THEN
    Fail("Runtime 64-bit shifts", "cross-word shift mismatch");
    RETURN;
  END;
  n := 64;
  IF (SHL(u64, n) # 0) OR (SHR(u64, n) # 0) OR (ASHR(i64, n) # -1) THEN
    Fail("Runtime 64-bit shifts", "64-bit overshift mismatch");
    RETURN;
  END;

  a8[0] := 'X'; a8[1] := CHR(0); a8[2] := CHR(0); a8[3] := CHR(0);
  a8[4] := CHR(0); a8[5] := CHR(0); a8[6] := CHR(0); a8[7] := CHR(0);
  n := 56;
  a8 := SHL(a8, n);
  IF (ORD(a8[0]) # 0) OR (a8[7] # 'X') THEN
    Fail("Runtime 64-bit shifts", "Bytes8 shift mismatch");
    RETURN;
  END;

  Pass("Runtime 64-bit shifts");
END TestRuntime64;

BEGIN
  passed := 0;
  failed := 0;

  WriteString("*** SYSTEM.SHL / SHR / ASHR Tests ***"); WriteLn;
  TestConstFolding;
  TestRuntime8And16;
  TestRuntime32;
  TestRuntime64;

  WriteLn;
  WriteString("Summary: ");
  WriteCard(passed, 0); WriteString(" passed, ");
  WriteCard(failed, 0); WriteString(" failed, ");
  WriteCard(passed + failed, 0); WriteString(" total."); WriteLn;

  IF failed > 0 THEN HALT; END;
END TestBitShifts.
