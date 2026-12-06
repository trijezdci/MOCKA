MODULE ClientMod;

FROM InOut IMPORT WriteString, WriteLn;
FROM SysLib IMPORT exit;
FROM PrivateAPI IMPORT Magic;

BEGIN
  WriteString("*** Private Module Authorised  Client Test ***"); WriteLn;
  IF Magic() = 42 THEN
    WriteString(" passed."); WriteLn;
    exit(0)
  ELSE
    WriteString(" failed."); WriteLn;
    exit(1)
  END (* IF *)
END ClientMod.

