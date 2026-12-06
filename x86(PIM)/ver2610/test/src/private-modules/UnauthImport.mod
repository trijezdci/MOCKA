MODULE UnauthImport;

(* import expected to fail *)
FROM PrivateAPI IMPORT Magic;

VAR n : CARDINAL;

BEGIN
  n := Magic()
END UnauthImport.
