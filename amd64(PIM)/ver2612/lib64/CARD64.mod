(*!m2pim+mocka*) (* Copyright (C) 2026 by Benjamin Kowarsch *)

IMPLEMENTATION MODULE CARD64;

(* 64-bit Composite Cardinal Type *)


FROM SYSTEM IMPORT TSIZE;

FROM NumStatus IMPORT Status;

IMPORT CardinalMath;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.SetZero(res)
 * --------------------------------------------------------------------------
 * Passes the CARD64T value of zero in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE SetZero ( VAR res : CARD64T );
BEGIN
  res.highBits := 0;
  res.lowBits := 0
END SetZero;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.SetOne(res)
 * --------------------------------------------------------------------------
 * Passes the CARD64T value of 1 in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE SetOne ( VAR res : CARD64T );
BEGIN
  res.highBits := 0;
  res.lowBits := 1
END SetOne;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.SetMax(res)
 * --------------------------------------------------------------------------
 * Passes the largest value of type CARD64T (0xFFFFFFFF:0xFFFFFFFF) in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE SetMax ( VAR res : CARD64T );
BEGIN
  res.highBits := MAX(CARDINAL); (* 0xFFFFFFFF *)
  res.lowBits := MAX(CARDINAL)   (* 0xFFFFFFFF *)
END SetMax;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.FromCard(n, res)
 * --------------------------------------------------------------------------
 * Passes the CARD64T value of CARDINAL n in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE FromCard ( n : CARDINAL; VAR res : CARD64T );
BEGIN
  res.highBits := 0;
  res.lowBits := n
END FromCard;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.FromLongCard(n, res)
 * --------------------------------------------------------------------------
 * Passes the CARD64T value of LONGCARD n in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE FromLongCard ( n : LONGCARD; VAR res : CARD64T );
VAR
  shift32 : LONGCARD;
BEGIN
  IF TSIZE(LONGCARD) >= 2 * TSIZE(CARDINAL) THEN
    shift32 := VAL(LONGCARD, MAX(CARDINAL)) + 1;
    res.highBits := VAL(CARDINAL, n DIV shift32);
    res.lowBits := VAL(CARDINAL, n MOD shift32)
  ELSE
    res.highBits := 0;
    res.lowBits := VAL(CARDINAL, n)
  END (* IF *)
END FromLongCard;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.FromString(str, res, stat)
 * --------------------------------------------------------------------------
 * Parses an unformatted decimal number in str, and passes its CARD64T value
 * in res.  Passes NoInput in stat if str is empty.  Passes InvalidInput in
 * stat if str does not represent an unformatted decimal literal.
 * ----------------------------------------------------------------------- *)

PROCEDURE FromString
  ( str : ARRAY OF CHAR; VAR res : CARD64T; VAR stat : Status );
VAR
  ch : CHAR;
  index : CARDINAL;
  ten, val, digitVal : CARD64T;
BEGIN
  IF str[0] = CHR(0) THEN
    stat := NoInput;
    RETURN
  END; (* IF *)
   
  ten.highBits := 0;
  ten.lowBits := 10;
  
  SetZero(val);
  digitVal.highBits := 0;
  
  index := 0;
  ch := str[index];
  WHILE ch # CHR(0) DO
    IF (ch < "0") OR (ch > "9") THEN
      stat := InvalidInput;
      RETURN
    END; (* IF *)
    
    Mul(val, ten, val, stat);
    IF stat # Success THEN
      RETURN
    END; (* IF *)
    
    digitVal.lowBits := ORD(ch) - ORD("0");
    
    Add(val, digitVal, val, stat);
    IF stat # Success THEN
      RETURN
    END; (* IF *)
    
    INC(index);
    IF index > HIGH(str) THEN
      ch := CHR(0)
    ELSE
      ch := str[index]
    END; (* IF *)
  END; (* WHILE *)
  
  res := val;
  stat := Success
END FromString;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.ToCard(c, res, stat)
 * --------------------------------------------------------------------------
 * Passes the CARDINAL value of CARD64T c in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE ToCard ( c : CARD64T; VAR res : CARDINAL; VAR stat : Status );
BEGIN
  IF c.highBits # 0 THEN
    stat := Overflow;
    RETURN
  ELSE
    res := c.lowBits;
    stat := Success
  END (* IF *)
END ToCard;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.ToLongCard(n, res, stat)
 * --------------------------------------------------------------------------
 * Passes the LONGCARD value of CARD64T n in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE ToLongCard ( n : CARD64T; VAR res : LONGCARD; VAR stat : Status );
VAR
  shift32 : LONGCARD;
BEGIN
  IF n.highBits # 0 THEN
    IF TSIZE(LONGCARD) >= 2 * TSIZE(CARDINAL) THEN
      shift32 := VAL(LONGCARD, MAX(CARDINAL)) + 1;
      res := VAL(LONGCARD, n.highBits) * shift32 +
        VAL(LONGCARD, n.lowBits);
      stat := Success
    ELSE
      stat := Overflow
    END (* IF *)
  ELSE
    res := VAL(LONGCARD, n.lowBits);
    stat := Success
  END (* IF *)
END ToLongCard;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.ToString(n, res, stat)
 * --------------------------------------------------------------------------
 * Passes the unformatted decimal string representation of CARD64T n in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE ToString
  ( n : CARD64T; VAR res : ARRAY OF CHAR; VAR stat : Status );
VAR
  index : CARDINAL;
  ten, rem, digitVal : CARD64T;
BEGIN
  (* verify res has sufficient space *)
  index := digitCount(n);
  IF HIGH(res) < index THEN
    stat := StrLenTooShort;
    RETURN
  END; (* IF *)
  
  (* shortcuts *)
  res[1] := CHR(0);
  IF isZero(n) THEN
    res[0] := "0";
    stat := Success;
    RETURN
  ELSIF isOne(n) THEN
    res[0] := "1";
    stat := Success;
    RETURN
  END; (* IF *)
  
  ten.highBits := 0;
  ten.lowBits := 10;
  
  rem := n;
  
  (* terminate res *)
  res[index] := CHR(0);
  
  (* compute digits right to left *)
  WHILE index > 0 DO
    DEC(index);
    Mod(rem, ten, digitVal, stat);
    Div(rem, ten, rem, stat);
    res[index] := CHR(ORD("0") + CARDINAL(digitVal.lowBits))
  END (* WHILE *)
END ToString;


(* --------------------------------------------------------------------------
 * Function:  CARD64.isZero(value)
 * --------------------------------------------------------------------------
 * Returns TRUE if value is 0, otherwise FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE isZero ( n : CARD64T ) : BOOLEAN;
BEGIN
  RETURN (n.highBits = 0) AND (n.lowBits = 0)
END isZero;


(* --------------------------------------------------------------------------
 * Function:  CARD64.isOne(value)
 * --------------------------------------------------------------------------
 * Returns TRUE if value is 1, otherwise FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE isOne ( n : CARD64T ) : BOOLEAN;
BEGIN
  RETURN (n.highBits = 0) AND (n.lowBits = 1)
END isOne;


(* --------------------------------------------------------------------------
 * Function:  CARD64.isMax(value)
 * --------------------------------------------------------------------------
 * Returns TRUE if value is MAX(CARD64T), otherwise FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE isMax ( n : CARD64T ) : BOOLEAN;
BEGIN
  RETURN (n.highBits = MAX(CARDINAL)) AND (n.lowBits = MAX(CARDINAL))
END isMax;


(* --------------------------------------------------------------------------
 * Function:  CARD64.odd(n)
 * --------------------------------------------------------------------------
 * Returns TRUE if n is odd, otherwise FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE odd ( n : CARD64T ) : BOOLEAN;
BEGIN
  RETURN ODD(n.lowBits)
END odd;


(* --------------------------------------------------------------------------
 * Function:  CARD64.eq(left, right)
 * --------------------------------------------------------------------------
 * Returns TRUE if left = right, otherwise FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE eq ( left, right : CARD64T ) : BOOLEAN;
BEGIN
  RETURN (left.highBits = right.highBits) AND (left.lowBits = right.lowBits)
END eq;


(* --------------------------------------------------------------------------
 * Function:  CARD64.neq(left, right)
 * --------------------------------------------------------------------------
 * Returns TRUE if left # right, otherwise FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE neq ( left, right : CARD64T ) : BOOLEAN;
BEGIN
  RETURN (left.highBits # right.highBits) OR (left.lowBits # right.lowBits)
END neq;


(* --------------------------------------------------------------------------
 * Function:  CARD64.gt(left, right)
 * --------------------------------------------------------------------------
 * Returns TRUE if left > right, otherwise FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE gt ( left, right : CARD64T ) : BOOLEAN;
BEGIN
  IF left.highBits > right.highBits THEN
    RETURN TRUE
  ELSIF left.highBits < right.highBits THEN
    RETURN FALSE
  ELSE
    RETURN left.lowBits > right.lowBits
  END (* IF *)
END gt;


(* --------------------------------------------------------------------------
 * Function:  CARD64.gteq(left, right)
 * --------------------------------------------------------------------------
 * Returns TRUE if left >= right, otherwise FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE gteq ( left, right : CARD64T ) : BOOLEAN;
BEGIN
  IF left.highBits > right.highBits THEN
    RETURN TRUE
  ELSIF left.highBits < right.highBits THEN
    RETURN FALSE
  ELSE
    RETURN left.lowBits >= right.lowBits
  END (* IF *)
END gteq;


(* --------------------------------------------------------------------------
 * Function:  CARD64.lt(left, right)
 * --------------------------------------------------------------------------
 * Returns TRUE if left < right, otherwise FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE lt ( left, right : CARD64T ) : BOOLEAN;
BEGIN
  IF left.highBits < right.highBits THEN
    RETURN TRUE
  ELSIF left.highBits > right.highBits THEN
    RETURN FALSE
  ELSE
    RETURN left.lowBits < right.lowBits
  END (* IF *)
END lt;


(* --------------------------------------------------------------------------
 * Function:  CARD64.lteq(left, right)
 * --------------------------------------------------------------------------
 * Returns TRUE if left <= right, otherwise FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE lteq ( left, right : CARD64T ) : BOOLEAN;
BEGIN
  IF left.highBits < right.highBits THEN
    RETURN TRUE
  ELSIF left.highBits > right.highBits THEN
    RETURN FALSE
  ELSE
    RETURN left.lowBits <= right.lowBits
  END (* IF *)
END lteq;


(* --------------------------------------------------------------------------
 * Function:  CARD64.digitCount(n)
 * --------------------------------------------------------------------------
 * Returns the decimal digit count for n.
 * ----------------------------------------------------------------------- *)

PROCEDURE digitCount ( n : CARD64T ) : CARDINAL;
VAR
  count : CARDINAL;
  ignore : Status;
BEGIN
  IF isZero(n) THEN
    RETURN 1
  ELSE
    Log10(n, count, ignore);
    RETURN count + 1
  END (* IF *)
END digitCount;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Inc(n, stat)
 * --------------------------------------------------------------------------
 * Destructively increments n by 1.  Leaves n unchanged on Overflow.
 * Faster than using procedure CARD64.Add().
 * ----------------------------------------------------------------------- *)

PROCEDURE Inc ( VAR n : CARD64T; VAR stat : Status );
BEGIN
  IF (n.highBits = MAX(CARDINAL)) AND (n.lowBits = MAX(CARDINAL)) THEN
    stat := Overflow;
    RETURN
  END; (* IF *)
  
  IF n.lowBits = MAX(CARDINAL) THEN
    n.lowBits := 0;
    INC(n.highBits)
  ELSE (* no carry *)
    INC(n.lowBits)
  END; (* IF *)
  
  stat := Success
END Inc;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Add(left, right, res, stat)
 * --------------------------------------------------------------------------
 * Passes the sum left + right in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE Add ( left, right : CARD64T; VAR res : CARD64T; VAR stat : Status );
VAR
  sumLow : CARDINAL;
  carry : CARDINAL;
BEGIN
  sumLow := left.lowBits + right.lowBits;
  IF sumLow < left.lowBits THEN
    carry := 1
  ELSE
    carry := 0
  END; (* IF *)

  IF left.highBits > (MAX(CARDINAL) - right.highBits) THEN
    stat := Overflow;
    RETURN
  ELSIF (carry = 1) AND (left.highBits + right.highBits = MAX(CARDINAL)) THEN
    stat := Overflow;
    RETURN
  ELSE
    stat := Success
  END; (* IF *)

  res.lowBits := sumLow;
  res.highBits := left.highBits + right.highBits + carry
END Add;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Dec(n, stat)
 * --------------------------------------------------------------------------
 * Destructively decrements n by 1.  Leaves n unchanged on Underflow.
 * Faster than using procedure CARD64.Sub().
 * ----------------------------------------------------------------------- *)

PROCEDURE Dec ( VAR n : CARD64T; VAR stat : Status );
BEGIN
  IF (n.highBits = 0) AND (n.lowBits = 0) THEN
    stat := Underflow;
    RETURN
  END; (* IF *)
  
  IF n.lowBits = 0 THEN
    n.lowBits := MAX(CARDINAL);
    DEC(n.highBits);
  ELSE (* no carry *)
    DEC(n.lowBits)
  END; (* IF *)
  
  stat := Success
END Dec;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Sub(left, right, res, stat)
 * --------------------------------------------------------------------------
 * Passes the difference left - right in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE Sub ( left, right : CARD64T; VAR res : CARD64T; VAR stat : Status );
VAR
  diffLow : CARDINAL;
  borrow : CARDINAL;
BEGIN
  IF lt(left, right) THEN
    stat := Underflow;
    RETURN
  END; (* IF *)

  IF left.lowBits < right.lowBits THEN
    diffLow := (MAX(CARDINAL) - right.lowBits) + left.lowBits + 1;
    borrow := 1
  ELSE
    diffLow := left.lowBits - right.lowBits;
    borrow := 0
  END; (* IF *)

  res.lowBits := diffLow;
  res.highBits := left.highBits - right.highBits - borrow;
  stat := Success
END Sub;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Mul(left, right, res, stat)
 * --------------------------------------------------------------------------
 * Passes the product left * right in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE Mul ( left, right : CARD64T; VAR res : CARD64T; VAR stat : Status );
VAR
  prod : CARD64T;
BEGIN
  IF ((left.highBits = 0) AND (left.lowBits = 0)) OR 
     ((right.highBits = 0) AND (right.lowBits = 0)) THEN
    SetZero(res);
    stat := Success;
    RETURN;
  END; (* IF *)
  
  CrossProdMul(left, right, prod, stat);
  IF stat = Success THEN
    res := prod
  END (* IF *)
END Mul;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Div(left, right, res, stat)
 * --------------------------------------------------------------------------
 * Passes the quotient left DIV right in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE Div ( left, right : CARD64T; VAR res : CARD64T; VAR stat : Status );
VAR
  ignore : CARD64T;
BEGIN
  IF isZero(right) THEN
    stat := DivByZero;
    RETURN
  END; (* IF *)
    
  IF isZero(left) THEN
    res := left
  ELSIF isOne(right) THEN
    res := left
  ELSIF isOne(left) THEN
    SetZero(res)
  ELSIF eq(left, right) THEN
    SetOne(res)
  ELSE
    DivMod(left, right, res, ignore)
  END; (* IF *)
  
  stat := Success
END Div;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Mod(left, right, res, stat)
 * --------------------------------------------------------------------------
 * Passes the remainder left MOD right in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE Mod ( left, right : CARD64T; VAR res : CARD64T; VAR stat : Status );
VAR
  ignore : CARD64T;
BEGIN
  IF isZero(right) THEN
    stat := DivByZero;
    RETURN
  END; (* IF *)
    
  IF isZero(left) THEN
    res := left
  ELSIF isOne(right) THEN
    SetZero(res)
  ELSIF isOne(left) THEN
    res := left
  ELSIF eq(left, right) THEN
    SetZero(res)
  ELSE
    DivMod(left, right, ignore, res)
  END; (* IF *)
  
  stat := Success
END Mod;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Pow2(n, res)
 * --------------------------------------------------------------------------
 * Passes the n-th power of 2 in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE Pow2 ( n : BitIndex; VAR res : CARD64T );
BEGIN
  res := powerOf2[n]
END Pow2;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Log2(n, res, stat)
 * --------------------------------------------------------------------------
 * Passes the integral part of the binary logarithm of n in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE Log2 ( n : CARD64T; VAR res : CARDINAL; VAR stat : Status );
BEGIN
  IF isZero(n) THEN
    stat := DivByZero;
    RETURN
  END; (* IF *)

  IF n.highBits # 0 THEN
    res := CardinalMath.Bitwidth + CardinalMath.log2(n.highBits)
  ELSE
    res := CardinalMath.log2(n.lowBits)
  END; (* IF *)

  stat := Success
END Log2;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Pow10(n, res)
 * --------------------------------------------------------------------------
 * Passes the n-th power of 10 in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE Pow10 ( n : DigitRange; VAR res : CARD64T );
BEGIN 
  res := powerOf10[n]
END Pow10;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Log10(n, res, stat)
 * --------------------------------------------------------------------------
 * Passes the integral part of the decimal logarithm of n in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE Log10 ( n : CARD64T; VAR res : CARDINAL; VAR stat : Status );
VAR
  ignore : Status;
  log, approx : CARDINAL;
BEGIN
  IF isZero(n) THEN
    stat := DivByZero;
    RETURN
  END; (* IF *)
  
  (* approximation = (log2(n) * 77) / 256 *)
  Log2(n, log, ignore);
  approx := (log * 77) DIV 256;
  
  (* n >= powerOf10[approx+1] *)
  IF (n.highBits > powerOf10[approx+1].highBits) OR
    ((n.highBits = powerOf10[approx+1].highBits) AND
     (n.lowBits >= powerOf10[approx+1].lowBits)) THEN
    res := approx + 1
  ELSE
    res := approx
  END; (* IF *)
  
  stat := Success
END Log10;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Shl(n, shift, res)
 * --------------------------------------------------------------------------
 * Shifts n left by shift bits. Passes result in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE Shl ( n : CARD64T; shift : CARDINAL; VAR res : CARD64T );
VAR
  powS, powInv, carryBits : CARDINAL;
BEGIN
  IF shift = 0 THEN
    res := n;
    RETURN
  ELSIF shift >= 64 THEN
    res.highBits := 0;
    res.lowBits := 0;
    RETURN
  ELSIF shift = 32 THEN
    res.highBits := n.lowBits;
    res.lowBits := 0;
    RETURN
  ELSIF shift > 32 THEN
    res.lowBits := 0;
    powS := powerOf2[shift - 32].lowBits;
    powInv := powerOf2[64 - shift].lowBits; 
    res.highBits := (n.lowBits MOD powInv) * powS;
    RETURN
  ELSE (* 1 =< shift < 32 *)
    powS := powerOf2[shift].lowBits;
    powInv := powerOf2[32 - shift].lowBits;
    carryBits := n.lowBits DIV powInv;
    res.lowBits := (n.lowBits MOD powInv) * powS;
    res.highBits := (n.highBits MOD powInv) * powS + carryBits;
    RETURN
  END (* IF *)
END Shl;


(* --------------------------------------------------------------------------
 * Procedure:  CARD64.Shr(n, shift, res)
 * --------------------------------------------------------------------------
 * Logical shift right of n by shift bits. Passes result in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE Shr ( n : CARD64T; shift : CARDINAL; VAR res : CARD64T );
VAR
  powS, powInv, carryBits : CARDINAL;
BEGIN
  IF shift = 0 THEN
    res := n;
    RETURN
  ELSIF shift >= 64 THEN
    res.highBits := 0;
    res.lowBits := 0;
    RETURN
  ELSIF shift >= 32 THEN
    res.highBits := 0;
    powS := powerOf2[shift - 32].lowBits;
    res.lowBits := n.highBits DIV powS;
    RETURN
  ELSE (* 1 <= shift < 32 *)
    powS := powerOf2[shift].lowBits;
    powInv := powerOf2[32 - shift].lowBits;
    carryBits := n.highBits MOD powS;
    res.highBits := n.highBits DIV powS;
    res.lowBits := (n.lowBits DIV powS) + (carryBits * powInv);
    RETURN
  END (* IF *)
END Shr;


(* **************************************************************************
 * P R I V A T E   P R O C E D U R E S
 * *********************************************************************** *)

(* --------------------------------------------------------------------------
 * Procedure: TwosComplement(n, res, stat)
 * --------------------------------------------------------------------------
 * Computes the two's complement of n, passes result in res, status in stat.
 * ----------------------------------------------------------------------- *)

PROCEDURE TwosComplement ( n : CARD64T; VAR res : CARD64T; VAR stat : Status );
BEGIN
  IF (n.highBits = MAX(CARDINAL) DIV 2 + 1) AND (n.lowBits = 0) THEN
    stat := Overflow;
    RETURN
  END; (* IF *)

  res.highBits := MAX(CARDINAL) - n.highBits;
  res.lowBits  := MAX(CARDINAL) - n.lowBits;
  
  IF res.lowBits = MAX(CARDINAL) THEN
    res.lowBits := 0;
    INC(res.highBits)
  ELSE (* borrow occurred *)
    INC(res.lowBits)
  END;
  stat := Success;
END TwosComplement;


(* --------------------------------------------------------------------------
 * Function:  sumOverflowsLC(n, m)
 * --------------------------------------------------------------------------
 * Returns TRUE if the sum of n and m would overflow LONGCARD, else FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE sumOverflowsLC ( n, m : CARDINAL ) : BOOLEAN;
BEGIN
  RETURN n > (MAX(CARDINAL) - m)
END sumOverflowsLC;


(* --------------------------------------------------------------------------
 * Function:  sumOverflows(n, m)
 * --------------------------------------------------------------------------
 * Returns TRUE if the sum of n and m would overflow CARD64T, else FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE sumOverflows ( n, m : CARD64T ) : BOOLEAN;
VAR
  ignore : Status;
  diff, maxCard64 : CARD64T;
BEGIN
  SetMax(maxCard64);
  Sub(maxCard64, m, diff, ignore);
  RETURN gt(n, diff)
END sumOverflows;


(* --------------------------------------------------------------------------
 * Function:  prodOverflowsLC(n, m)
 * --------------------------------------------------------------------------
 * Returns TRUE if n * m would overflow CARDINAL, otherwise FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE prodOverflowsLC ( n, m : CARDINAL ) : BOOLEAN;
BEGIN
  IF (n = 0) OR (m = 0) THEN
    RETURN FALSE
  END;
  (* test n * m > MAX(CARDINAL) *)
  RETURN n > (MAX(CARDINAL) DIV m)
END prodOverflowsLC;


(* --------------------------------------------------------------------------
 * Function:  prodOverflows(n, m)
 * --------------------------------------------------------------------------
 * Returns TRUE if the product n * m would overflow CARD64T, else FALSE.
 * ----------------------------------------------------------------------- *)

PROCEDURE prodOverflows ( n, m : CARD64T ) : BOOLEAN;
BEGIN
  (* If both upper 32-bit cardinal words are populated, the product overflows *)
  IF (n.highBits # 0) AND (m.highBits # 0) THEN
    RETURN TRUE
  END;

  IF (m.highBits # 0) AND (n.lowBits > (MAX(CARDINAL) DIV m.highBits)) THEN
    RETURN TRUE
  END;
  
  IF (n.highBits # 0) AND (m.lowBits > (MAX(CARDINAL) DIV n.highBits)) THEN
    RETURN TRUE
  END; (*IF *)
  
  RETURN FALSE
END prodOverflows;


(* --------------------------------------------------------------------------
 * Procedure: CrossProdMulLC(n, m, res)
 * --------------------------------------------------------------------------
 * Calculates the CARDINAL product n * m, using cross product multiplication,
 * passes the result in res.
 * ----------------------------------------------------------------------- *)

PROCEDURE CrossProdMulLC ( n, m : CARDINAL; VAR res : CARD64T );
VAR
  sumOfLHandHL, carry,
  nLow, nHigh, mLow, mHigh,
  prodLL, prodLH, prodHL, prodHH : CARDINAL;
BEGIN
  (* Split 32-bit factors into 16-bit halves *)
  nLow  := n MOD 010000H;
  nHigh := n DIV 010000H;
  mLow  := m MOD 010000H;
  mHigh := m DIV 010000H;

  (* Calculate 16-bit cross products *)
  prodLL := nLow * mLow;
  prodLH := nLow * mHigh;
  prodHL := nHigh * mLow;
  prodHH := nHigh * mHigh;

  (* LH + HL *)
  sumOfLHandHL := prodLH + prodHL;
  IF sumOfLHandHL < prodLH THEN
    carry := 010000H;
  ELSE
    carry := 0;
  END;

  (* nLow * mLow + nLow * mHigh + nHigh * mLow *)
  res.lowBits := prodLL + ((sumOfLHandHL MOD 010000H) * 010000H);
  IF res.lowBits < prodLL THEN
    carry := carry + 1
  END; (* IF *)
  
  res.highBits := prodHH + (sumOfLHandHL DIV 010000H) + carry;
END CrossProdMulLC;


(* --------------------------------------------------------------------------
 * Procedure: CrossProdMul ( n, m, res, stat )
 * --------------------------------------------------------------------------
 * Calculates the CARDINAL product n * m, using cross product multiplication,
 * passes the result in res, and the status in stat.
 * ----------------------------------------------------------------------- *)

PROCEDURE CrossProdMul ( n, m : CARD64T; VAR res : CARD64T; VAR stat : Status );
VAR
  prodLH, prodHL, resHigh : CARDINAL;
  prodLL : CARD64T;
BEGIN
  IF prodOverflows(n, m) THEN
    stat := Overflow;
    RETURN
  END; (* IF *)
  
  prodLH := n.lowBits * m.highBits;
  prodHL := n.highBits * m.lowBits;
  CrossProdMulLC(n.lowBits, m.lowBits, prodLL);

  IF (MAX(CARDINAL) - prodLL.highBits) < prodLH THEN
    stat := Overflow;
    RETURN;
  END; (* IF *)
  resHigh := prodLL.highBits + prodLH;

  IF (MAX(CARDINAL) - resHigh) < prodHL THEN
    stat := Overflow;
    RETURN;
  END;
  resHigh := resHigh + prodHL;

  res.lowBits  := prodLL.lowBits;
  res.highBits := resHigh;
  stat         := Success;
END CrossProdMul;


(* --------------------------------------------------------------------------
 * Procedure:  DivMod(n, m, quot, rem)
 * --------------------------------------------------------------------------
 * Passes quotient and remainder in quot and rem.  Divisor must not be zero.
 * ----------------------------------------------------------------------- *)

PROCEDURE DivMod ( n, m : CARD64T; VAR quot, rem : CARD64T );

(* Implements Knuth's Algorithm D (TAoCP Vol 2, 4.3.1) with digit base 2^16,
 * so that every intermediate product and sum fits into a 32-bit LONGCARD.
 * Digit arrays are little endian: index 0 is the least significant digit. *)

CONST
  Base = 010000H; (* 2^16 *)

VAR
  u, v, q, r : ARRAY [0..3] OF CARDINAL; (* dividend, divisor, quot, rem *)
  un : ARRAY [0..4] OF CARDINAL;         (* normalised dividend, 1 extra *)
  vn : ARRAY [0..3] OF CARDINAL;         (* normalised divisor *)
  numLen, denLen, i, j, k : CARDINAL;
  qhat, rhat, cur, prod, carry, borrow, mulS, divS, vTop : CARDINAL;
  done : BOOLEAN;

BEGIN
  (* dividend < divisor *)
  IF lt(n, m) THEN
    rem := n;
    SetZero(quot);
    RETURN
  END; (* IF *)

  (* both operands fit into 32 bits *)
  IF (n.highBits = 0) AND (m.highBits = 0) THEN
    quot.highBits := 0;
    quot.lowBits := n.lowBits DIV m.lowBits;
    rem.highBits := 0;
    rem.lowBits := n.lowBits MOD m.lowBits;
    RETURN
  END; (* IF *)

  (* split into 16-bit digits *)
  u[0] := n.lowBits MOD Base;
  u[1] := n.lowBits DIV Base;
  u[2] := n.highBits MOD Base;
  u[3] := n.highBits DIV Base;

  v[0] := m.lowBits MOD Base;
  v[1] := m.lowBits DIV Base;
  v[2] := m.highBits MOD Base;
  v[3] := m.highBits DIV Base;

  (* count significant digits; n >= m > 0 here so both loops terminate *)
  numLen := 4;
  WHILE u[numLen-1] = 0 DO
    DEC(numLen)
  END; (* WHILE *)

  denLen := 4;
  WHILE v[denLen-1] = 0 DO
    DEC(denLen)
  END; (* WHILE *)

  FOR i := 0 TO 3 DO
    q[i] := 0;
    r[i] := 0
  END; (* FOR *)

  IF denLen = 1 THEN
    (* single-digit divisor: short division *)
    rhat := 0;
    FOR i := 0 TO numLen-1 DO
      j := numLen - 1 - i;
      cur := rhat * Base + u[j];
      q[j] := cur DIV v[0];
      rhat := cur MOD v[0]
    END; (* FOR *)
    r[0] := rhat

  ELSE
    (* D1: normalise so that the top divisor digit is >= Base/2 *)
    mulS := 1;
    vTop := v[denLen-1];
    WHILE vTop < 08000H DO
      vTop := vTop * 2;
      mulS := mulS * 2
    END; (* WHILE *)
    divS := Base DIV mulS;

    vn[0] := (v[0] * mulS) MOD Base;
    FOR i := 1 TO denLen-1 DO
      vn[i] := (v[i] * mulS) MOD Base + v[i-1] DIV divS
    END; (* FOR *)

    un[0] := (u[0] * mulS) MOD Base;
    FOR i := 1 TO numLen-1 DO
      un[i] := (u[i] * mulS) MOD Base + u[i-1] DIV divS
    END; (* FOR *)
    un[numLen] := u[numLen-1] DIV divS;

    (* D2: loop over quotient digits, most significant first *)
    FOR k := 0 TO numLen-denLen DO
      j := numLen - denLen - k;

      (* D3: estimate quotient digit *)
      cur := un[j+denLen] * Base + un[j+denLen-1];
      qhat := cur DIV vn[denLen-1];
      rhat := cur MOD vn[denLen-1];
      done := FALSE;
      WHILE NOT done DO
        (* short-circuit evaluation guarantees no 32-bit overflow *)
        IF (qhat >= Base) OR
           (qhat * vn[denLen-2] > Base * rhat + un[j+denLen-2]) THEN
          qhat := qhat - 1;
          rhat := rhat + vn[denLen-1];
          done := rhat >= Base
        ELSE
          done := TRUE
        END (* IF *)
      END; (* WHILE *)

      (* D4: multiply and subtract: un[j..j+denLen] -= qhat * vn *)
      carry := 0;
      borrow := 0;
      FOR i := 0 TO denLen-1 DO
        prod := qhat * vn[i] + carry;
        carry := prod DIV Base;
        prod := prod MOD Base + borrow;
        IF un[i+j] >= prod THEN
          un[i+j] := un[i+j] - prod;
          borrow := 0
        ELSE
          un[i+j] := un[i+j] + Base - prod;
          borrow := 1
        END (* IF *)
      END; (* FOR *)

      prod := carry + borrow;
      IF un[j+denLen] >= prod THEN
        un[j+denLen] := un[j+denLen] - prod;
        borrow := 0
      ELSE
        un[j+denLen] := un[j+denLen] + Base - prod;
        borrow := 1
      END; (* IF *)

(* D5/D6: borrow out of the top digit means the subtraction underflowed,
   ie. qhat was one too large. Decrement qhat and add divisor back,
   which wraps the window around to the correct remainder. *)
      IF borrow = 1 THEN
        qhat := qhat - 1;
        carry := 0;
        FOR i := 0 TO denLen-1 DO
          cur := un[i+j] + vn[i] + carry;
          un[i+j] := cur MOD Base;
          carry := cur DIV Base
        END; (* FOR *)
        un[j+denLen] := (un[j+denLen] + carry) MOD Base
      END; (* IF *)

      q[j] := qhat
    END; (* FOR *)

    (* D8: denormalise remainder *)
    FOR i := 0 TO denLen-1 DO
      r[i] := un[i] DIV mulS + (un[i+1] MOD mulS) * divS
    END (* FOR *)
  END; (* IF *)

  (* pass result *)
  quot.lowBits := q[0] + q[1] * Base;
  quot.highBits := q[2] + q[3] * Base;
  rem.lowBits := r[0] + r[1] * Base;
  rem.highBits := r[2] + r[3] * Base
END DivMod;


(* --------------------------------------------------------------------------
 * Data table for powers of 2
 * ----------------------------------------------------------------------- *)

VAR
  powerOf2 : ARRAY [0..Bitwidth-1] OF CARD64T;


(* --------------------------------------------------------------------------
 * procedure InitPow2Table
 * --------------------------------------------------------------------------
 * Initialises data table with powers of 2.
 * ----------------------------------------------------------------------- *)

PROCEDURE InitPow2Table;
VAR
  index : BitIndex;
BEGIN
  powerOf2[0].highBits := 0;
  powerOf2[0].lowBits := 1;

  FOR index := 1 TO 31 DO
    powerOf2[index].highBits := 0;
    powerOf2[index].lowBits := powerOf2[index-1].lowBits * 2
  END; (* FOR *)

  powerOf2[32].highBits := 1;
  powerOf2[32].lowBits := 0;

  FOR index := 33 TO 63 DO
    powerOf2[index].highBits := powerOf2[index-1].highBits * 2;
    powerOf2[index].lowBits := 0
  END (* FOR *)
END InitPow2Table;


(* --------------------------------------------------------------------------
 * Data table for powers of 10
 * ----------------------------------------------------------------------- *)

VAR
  powerOf10 : ARRAY [0..MaxDecimalDigits] OF CARD64T;


(* --------------------------------------------------------------------------
 * procedure InitPow10Table
 * --------------------------------------------------------------------------
 * Initialises data table with powers of 10.
 * ----------------------------------------------------------------------- *)

PROCEDURE InitPow10Table;
VAR
  index : DigitRange;
  ignore : Status;
  ten : CARD64T;
BEGIN
  ten.highBits := 0;
  ten.lowBits := 10;
  
  powerOf10[0].highBits := 0;
  powerOf10[0].lowBits := 1;

  FOR index := 1 TO 9 DO
    powerOf10[index].highBits := 0;
    powerOf10[index].lowBits := powerOf10[index-1].lowBits * 10
  END; (* FOR *)

  FOR index := 10 TO MaxDecimalDigits DO
    CrossProdMul(powerOf10[index-1], ten, powerOf10[index], ignore)
  END (* FOR *)
END InitPow10Table;


(* Module initialisation *)

BEGIN
  (* ASSERT MaxDecimalDigits is large enough for Bitwidth *)
  IF ((Bitwidth * 77) DIV 256) >= MaxDecimalDigits THEN
    HALT
  END; (* IF *)
  
  (* initialise tables *)
  InitPow2Table;
  InitPow10Table
END CARD64.
