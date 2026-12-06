IMPLEMENTATION MODULE OpaqueType;

TYPE OpaqueHandle = POINTER TO RECORD n : CARDINAL END;

PROCEDURE MakeNil () : OpaqueHandle;
BEGIN
  RETURN NIL
END MakeNil;

PROCEDURE isNil ( handle : OpaqueHandle ) : BOOLEAN;
BEGIN
  RETURN handle = NIL
END isNil;

END OpaqueType.

