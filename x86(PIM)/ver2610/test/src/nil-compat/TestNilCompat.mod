MODULE TestNilCompat;

(* Tests for NIL compatibility *)

FROM InOut IMPORT WriteString, WriteLn;
FROM SYSTEM IMPORT ADDRESS;
FROM SysLib IMPORT exit;
FROM OpaqueType IMPORT OpaqueHandle, MakeNil, isNil;

CONST
  NullConst = NIL;

TYPE
  IntPtr = POINTER TO INTEGER;
  Callback = PROCEDURE ( CARDINAL ) : BOOLEAN;

PROCEDURE RetPtr () : IntPtr;
BEGIN
  RETURN NIL
END RetPtr;

PROCEDURE RetAddr () : ADDRESS;
BEGIN
  RETURN NIL
END RetAddr;

PROCEDURE RetProc () : PROC;
BEGIN
  RETURN NIL
END RetProc;

PROCEDURE RetCB () : Callback;
BEGIN
  RETURN NIL
END RetCB;

PROCEDURE CheckParams
  ( p : IntPtr; h : OpaqueHandle; a : ADDRESS; pr : PROC; cb : Callback ) : BOOLEAN;
BEGIN
  RETURN (p = NIL) AND (h = NIL) AND (a = NIL) AND (pr = NIL) AND (cb = NIL)
END CheckParams;

VAR
  p  : IntPtr;
  h  : OpaqueHandle;
  a  : ADDRESS;
  pr : PROC;
  cb : Callback;
  ok : BOOLEAN;

BEGIN
  WriteString("*** NIL Compatibility Tests ***"); WriteLn;
  p  := NullConst;
  h  := NIL;
  a  := NIL;
  pr := NIL;
  cb := NIL;

  ok := (p = NIL) AND NOT (p # NIL)
    AND (h = NIL) AND isNil(NIL) AND isNil(MakeNil())
    AND (a = NIL)
    AND (pr = NIL)
    AND (cb = NIL)
    AND (RetPtr() = NIL)
    AND (RetAddr() = NIL)
    AND (RetProc() = NIL)
    AND (RetCB() = NIL)
    AND CheckParams(NIL, NIL, NIL, NIL, NIL);

  IF ok THEN
    WriteString(" passed."); WriteLn;
    exit(0)
  ELSE
    WriteString(" failed."); WriteLn;
    exit(1)
  END (* IF *)
END TestNilCompat.
