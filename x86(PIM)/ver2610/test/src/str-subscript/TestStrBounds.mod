MODULE TestStrBounds;

(* Test for String Constant Subscript Bounds Checking *)

CONST Str = "Hello";

VAR ch : CHAR;

BEGIN
  (* subscript underflow, compile time error expected  *)
  ch := Str[-1];

  (* subscript overflow, compile time error expected *)
  ch := Str[5]
END TestStrBounds.

