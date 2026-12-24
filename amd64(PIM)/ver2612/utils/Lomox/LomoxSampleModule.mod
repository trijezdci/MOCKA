(*!m2pim+mocka*)
MODULE LomoxSampleModule;

(* Sample Source Code for Demonstrating Lomox *)

FROM InOut IMPORT WriteString, WriteLn;

CONST
  MaxSlots = 0x10;

TYPE
  SlotArray = ARRAY [0 .. MaxSlots - 1] OF CARDINAL;

VAR
  totalOps : CARDINAL;

PROCEDURE ResetCounters;
BEGIN
  totalOps := 0;
END ResetCounters;

(* Local module 1: unqualified EXPORT + shared host dependencies *)
MODULE RingBuf;
  IMPORT SlotArray, ResetCounters;
  EXPORT PutItem, GetItem;

  VAR
    buf  : SlotArray;
    head : CARDINAL;

  PROCEDURE PutItem(val : CARDINAL);
  BEGIN
    buf[head] := val;
    head := (head + 1) MOD 16;
  END PutItem;

  PROCEDURE GetItem() : CARDINAL;
  BEGIN
    RETURN buf[0];
  END GetItem;

BEGIN
  head := 0;
  ResetCounters;
END RingBuf;

(* Local module 2: EXPORT QUALIFIED + standalone *)
MODULE HexFmt;
  EXPORT QUALIFIED ToHex;

  PROCEDURE ToHex(n : CARDINAL) : CHAR;
  BEGIN
    IF n < 10 THEN
      RETURN CHR(ORD('0') + n);
    ELSE
      RETURN CHR(ORD('A') + (n - 10));
    END; (* IF *)
  END ToHex;

END HexFmt;

BEGIN
  PutItem(42);
  WriteString("Hex of 15: ");
  WriteLn;
END LomoxSampleModule.

