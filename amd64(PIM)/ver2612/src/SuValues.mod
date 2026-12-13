(*!m2pim+mocka*)

(* ------------------------------------------------------------------------ *
 * MOCKA Modula-2 Compiler System, Version 2612                             *
 *                                                                          *
 * Copyright (C) 1988-2000 by                                               *
 *  GMD Gesellschaft fuer Mathematik und Datenverarbeitung,                 *
 *  Ehemalige GMD Forschungsstelle an der Uni Karlsruhe;                    *
 *  [EN] German National Research Center for Computer Science,              *
 *  Former GMD Research Lab at the University of Karlsruhe.                 *
 *                                                                          *
 * Copyright (C) 2001-2018 by                                               *
 *  Fraunhofer-Gesellschaft zur Foerderung der angewandten Forschung;       *
 *  [EN] Fraunhofer Society for the Advancement of Applied Research.        *
 * ------------------------------------------------------------------------ *)

(* BK Nov 2026 : removed synonyms and octals; 64-bit constant evaluation *)

IMPLEMENTATION MODULE SuValues;

IMPORT CARD64, INT64;

FROM CARD64 IMPORT CARD64T;
FROM INT64 IMPORT INT64T;
FROM NumStatus IMPORT Status;

FROM SYSTEM IMPORT ADDRESS, ADR, TSIZE;

FROM SuAlloc IMPORT ALLOCATE;

FROM LREAL IMPORT LTRUNC, LFLOAT;

FROM CgTypeMap IMPORT
  MaxShortCard, MaxLongCard, MaxShortInt, MinShortInt, MaxLongInt, MinLongInt,
  MinReal, MaxReal, MinLongReal, MaxLongReal, MinChar, MaxChar, MaxSet,
  MaxBitset, InitTypeMap;

FROM SuErrors IMPORT CompilerError, ERROR;

  (* 
    PRECONDITION :
         the ranges '0' .. '9' and 'A' .. 'F' do not contain gaps
  *)

CONST
  True           = 01H;
  False          = 0H;
  MaxNoOfStrings = 1023;
  MaxStrTab      = 8192;

VAR 
  RealZero,        (* 0.0 *)
  RealOne,         (* 1.0 *)
  RealDotOne,      (* 0.1 *)
  RealTen,         (* 10.0 *)
  MaxRealDiv10,
  MaxREAL,
  MaxLONGREAL : LONGREAL;

  ZeroRealValue,
  OneValue : Value;

  Ten64,
  Sixteen64,
  MaxCard32,
  MaxCard64,
  MaxInt32,
  MaxShortCard64,
  MaxShortInt64,
  AbsMinInt64,
  MaxLongCard64,
  MaxLongInt64 : CARD64T;

  MinShortInt64,
  MinLongInt64,
  MinInt32,
  MinInt64,
  MaxInt64 : INT64T;
  

PROCEDURE ConvertToValue
  ( op          : CalcOperator;
    VAR buffer  : ARRAY OF CHAR;
    start       : SHORTCARD;
    stop        : SHORTCARD;
    VAR val     : Value;
    VAR success : BOOLEAN );

(* Performs the Operation val := op (buffer[start..stop]) where op is an
  operator specifying conversion from external representation to internal 
  'Value' format *)
VAR 
  ch : CHAR;
  card : LONGCARD;
  digit64, prod64 : CARD64T;
  stat : Status;
  i : SHORTCARD;
  index : StringRepresentation;
  help : SHORTCARD; (*$$$ franz $$$*)

  PROCEDURE ConvertToReal
    ( op          : CalcOperator;
      VAR buffer  : ARRAY OF CHAR;
      start       : SHORTCARD;
      stop        : SHORTCARD;
      VAR val     : Value;
      VAR success : BOOLEAN );
  VAR 
    minus : BOOLEAN;
    scale : SHORTCARD;
    exp, scale1, i : SHORTINT;
    r0, r1, r2, factor : LONGREAL; (* result = r1.r2 E scale *)
    help : SHORTCARD; (*$$$ franz $$$*)

  BEGIN
    val.class := LongRealValue; success := TRUE;
    r1 := RealZero; scale1 := 0;

    WHILE buffer [start] # '.' DO
      r2 := FLOAT (ORD (buffer [start]) - ORD ('0'));
      IF r1 > MaxRealDiv10 THEN
        r1 := r1 * RealDotOne + r2 * RealDotOne;
        INC (scale1);
      ELSE
        r1 := r1 * RealTen + r2;
      END; (* IF *)
      INC (start);
    END; (* WHILE *)

    INC (start);
    r2 := RealZero;
    factor := RealDotOne;

    IF r1 = RealZero THEN
      WHILE (start <= stop) AND (buffer [start] = '0') DO
        DEC(scale1);
        INC (start);
      END; (* WHILE *)
    END; (* IF *)

    WHILE (start <= stop) AND (buffer [start] # 'E') DO
      r0 := FLOAT (ORD (buffer [start]) - ORD ('0'));
      r2 := r2 + factor * r0;
      factor := factor * RealDotOne; INC (start);
    END; (* WHILE *)
    r1 := r1 + r2; 
    minus := FALSE;
    scale := 0;
    IF start <= stop THEN
      INC(start);
      IF buffer[start] = '-' THEN
        minus := TRUE;
        INC(start)
      ELSIF buffer [start] = '+' THEN
        INC (start)
      END; (* IF *)
      WHILE start <= stop DO
        help := (ORD (buffer [start]) - ORD ('0')); (*$$$ franz $$$*)
        scale := scale * 10 + help; (*$$$ franz $$$*)
        INC(start);
      END; (* WHILE *)
    END; (* IF *)
    exp := scale;
    IF minus THEN
      exp := -exp + scale1;
    ELSE
      exp := exp + scale1;
    END; (* IF *)
    IF exp < 0 THEN
      FOR i := 1 TO -exp DO
        r1 := r1 * RealDotOne;
      END; (* FOR *)
    ELSE
      FOR i := 1 TO exp DO
        IF r1 > MaxRealDiv10 THEN
          success := FALSE;
          val.LongRealVal := MaxLONGREAL;
          RETURN
        ELSE
          r1 := r1 * RealTen;
        END; (* IF *)
      END; (* FOR *)
    END; (* IF *)
    val.LongRealVal := r1;
  END ConvertToReal;
  
    (*--------------------------------------------------------------------*)

BEGIN
  success := TRUE;
  CASE op OF
  | GetDecimal : (* ('0' .. '9') ('0' .. '9')* *)
      WITH val DO
        class := LongCardValue; CARD64.SetZero (LongCardVal);
       WHILE start <= stop DO
        card := ORD (buffer [start]) - ORD ('0');
        CARD64.FromLongCard (card, digit64);
          CARD64.Mul (LongCardVal, Ten64, prod64, stat);
          IF stat # Success THEN
            start := stop + 1; success := FALSE;
          ELSE
            CARD64.Add (prod64, digit64, LongCardVal, stat);
            IF stat # Success THEN
              start := stop + 1; success := FALSE;
            ELSE
              INC (start);
            END; (* IF *)
          END; (* IF *)
        END (* WHILE *)
      END (* WITH *);

  | GetHex : (* ('0' .. '9') ('0' .. '9', 'A' .. 'F')* 'H' *)
      WITH val DO 
        class := LongCardValue; CARD64.SetZero (LongCardVal);
        WHILE start < stop DO
          ch := buffer [start];
          CASE ch OF
          | '0' .. '9' : card := ORD (ch) - ORD ('0');
          | 'A' .. 'F' : card := ORD (ch) - ORD ('A') + 10;
          ELSE CompilerError ("illegal call of ConvertToValue"); 
          END (* CASE *);
          CARD64.FromLongCard (card, digit64);
          CARD64.Mul (LongCardVal, Sixteen64, prod64, stat);
          IF stat # Success THEN
            start := stop + 1; success := FALSE;
          ELSE
            CARD64.Add (prod64, digit64, LongCardVal, stat);
            IF stat # Success THEN
              start := stop + 1; success := FALSE;
            ELSE
              INC (start);
            END; (* IF *)
          END; (* IF *)
        END (* WHILE *);
      END (* WITH *);

  | GetChar : (* char *)
      val.class := CharValue; val.CharVal := buffer [start];

  | GetString : (* "'" (char, not "'")* "'" *) (* '"' (char, not '"')* '"' *)
      val.class := StringValue;
      val.StringLength := stop - start - 1;
      ALLOCATE (val.StringVal, val.StringLength);
      index := val.StringVal;
      FOR i := start + 1 TO stop - 1 DO
        index^ := buffer [i];
        index := ADDRESS (index) + 1;
      END; (* FOR *)

  | GetReal : 
      ConvertToReal (op, buffer, start, stop, val, success);

  ELSE
    CompilerError ("illegal call of ConvertToValue"); 
  END (* CASE *);
END ConvertToValue;

  (*======================================================================*)

PROCEDURE Abs (val : Value; VAR AbsVal : Value; VAR negate : BOOLEAN );
  (* Returns absolute value of val, if it is integer, cardinal or real,
     val else.  In Case of inversion negate holds true. *)
VAR
  tmpInt : INT64T;
  stat   : Status;
BEGIN
    IF (val.class = LongIntValue)
      AND INT64.lt (val.LongIntVal, ZeroValue.LongIntVal) THEN
      AbsVal.class := LongCardValue;
      IF INT64.isMin (val.LongIntVal) THEN
        AbsVal.LongCardVal := AbsMinInt64;
      ELSE
        INT64.Neg (val.LongIntVal, tmpInt, stat);
        INT64.ToCard64 (tmpInt, AbsVal.LongCardVal, stat);
        IF stat # Success THEN
          CompilerError ('SuValues.Abs');
        END; (* IF *)
      END; (* IF *)
      negate := TRUE
    ELSIF val.class = LongIntValue THEN
      AbsVal.class := LongCardValue;
      INT64.ToCard64 (val.LongIntVal, AbsVal.LongCardVal, stat);
      IF stat # Success THEN
        CompilerError ('SuValues.Abs');
      END;
      negate := FALSE
    ELSIF (val.class = LongRealValue) AND (val.LongRealVal < 0.0) THEN
      AbsVal.class := LongRealValue;
      AbsVal.LongRealVal := -val.LongRealVal;
      negate := TRUE
    ELSE 
      AbsVal := val;
      negate := FALSE
    END (* IF *);
END Abs;

  (*======================================================================*)

PROCEDURE Negate (val : Value; VAR result : Value; VAR success : BOOLEAN );
  (* negates val - success in and out parameter *)
VAR
  tmpInt : INT64T;
  dummy  : BOOLEAN;
  stat   : Status;
BEGIN
    IF val.class = LongCardValue THEN
      IF NOT CARD64.isZero (val.LongCardVal) THEN  (* ms6/90 *)
        success := success AND CARD64.lteq (val.LongCardVal, AbsMinInt64);
        IF success THEN
          result.class := LongIntValue;
          IF CARD64.eq (val.LongCardVal, AbsMinInt64) THEN
            INT64.SetMin (result.LongIntVal);
          ELSE
            INT64.FromCard64 (val.LongCardVal, tmpInt, stat);
            INT64.Neg (tmpInt, result.LongIntVal, stat);
          END; (* IF *)
        ELSE
          result := ZeroValue;
        END; (* IF *)
      ELSE
        result := val;
      END; (* IF *)
    ELSIF val.class = LongIntValue THEN
      Abs (val, result, dummy);
    ELSE
      result.class   := LongRealValue;
      result.LongRealVal := -val.LongRealVal;
    END (* IF *);
END Negate;

  (*======================================================================*)

PROCEDURE Add
  (  op1, op2  : Value; 
    VAR result  : Value; 
    VAR success : BOOLEAN );
  (* Adds two values of either type LongCardValue, LongRealValue
     or SetValue *)
VAR
  sum64  : CARD64T;
  offset : LONGCARD;
  stat   : Status;
BEGIN
    IF op1.class = LongCardValue THEN
      CARD64.Add (op1.LongCardVal, op2.LongCardVal, sum64, stat);
      success := (stat = Success);
      IF success THEN
        result.class := LongCardValue;
        result.LongCardVal := sum64; 
      ELSE
        result := ZeroValue;
      END; (* IF *)
    ELSIF op1.class = LongRealValue THEN
      success := MaxLongReal - op1.LongRealVal >= op2.LongRealVal; 
      IF success THEN 
        result.class   := LongRealValue;
        result.LongRealVal := op1.LongRealVal + op2.LongRealVal; 
      ELSE
        result := ZeroRealValue;
      END; (* IF *)
    ELSIF op1.class = SetValue THEN
      success := TRUE;
      result.class  := SetValue;
      result.SetVal := op1.SetVal + op2.SetVal; 
    ELSIF op1.class = CharValue THEN
      (* assert: op1 is Character, op2 is longcard *)
      CARD64.ToLongCard (op2.LongCardVal, offset, stat);
      success := (stat = Success);
      result.class := CharValue;
      result.CharVal := CHR (ORD (op1.CharVal) + offset);
    ELSE
      CompilerError ('SuValues.Add');
    END; (* IF *)
END Add;

  (*======================================================================*)

PROCEDURE Sub
  ( op1, op2    : Value;
    VAR result  : Value;
    VAR success : BOOLEAN );
  (* Subtracts two values of either type LongCardValue, LongRealValue
     or SetValue. *)
VAR
  diff64 : CARD64T;
  tmpInt : INT64T;
  stat   : Status;
  offset : LONGCARD;
BEGIN
    success := TRUE;
    IF op1.class = LongCardValue THEN
      IF CARD64.gteq (op1.LongCardVal, op2.LongCardVal) THEN
        result.class := LongCardValue;
        CARD64.Sub(op1.LongCardVal, op2.LongCardVal, result.LongCardVal, stat)
      ELSE
        CARD64.Sub(op2.LongCardVal, op1.LongCardVal, diff64, stat);
        IF CARD64.lteq(diff64, AbsMinInt64) THEN
          result.class := LongIntValue;
          IF CARD64.eq(diff64, AbsMinInt64) THEN
            INT64.SetMin (result.LongIntVal)
          ELSE
            INT64.FromCard64 (diff64, tmpInt, stat);
            INT64.Neg (tmpInt, result.LongIntVal, stat)
          END (* IF *)
        ELSE
          success := FALSE;
          result := ZeroValue
        END (* IF *)
      END (* IF *)
    ELSIF op1.class = LongRealValue THEN
      result.class := LongRealValue;
      result.LongRealVal := op1.LongRealVal - op2.LongRealVal 
    ELSIF op1.class = SetValue THEN
      result.class := SetValue;
      result.SetVal := op1.SetVal - op2.SetVal
    ELSIF op1.class = CharValue THEN
      IF op2.class = CharValue THEN
        IF op1.CharVal >= op2.CharVal THEN
          result.class := LongCardValue;
          CARD64.FromLongCard(ORD(op1.CharVal)
            - ORD(op2.CharVal), result.LongCardVal)
        ELSE
          result.class := LongIntValue;
          INT64.FromLongInt(VAL(LONGINT, ORD(op1.CharVal))
            - VAL(LONGINT, ORD(op2.CharVal)), result.LongIntVal)
        END (* IF *)
      ELSIF op2.class = LongCardValue THEN
        CARD64.ToLongCard(op2.LongCardVal, offset, stat);
        success := (stat = Success) AND (ORD (op1.CharVal) >= offset);
        IF success THEN
          result.class := CharValue;
          result.CharVal := CHR(ORD (op1.CharVal) - offset)
        ELSE
          result := ZeroValue
        END (* IF *)
      ELSE
        CompilerError('SuValues.Sub')
      END (* IF *)
    ELSE
      CompilerError('SuValues.Sub')
    END (* IF *)
END Sub;
  
  (*======================================================================*)

PROCEDURE Mult
  ( op1, op2  : Value;
    VAR result  : Value;
    VAR success : BOOLEAN );
  (* Mutiplies two values of either type LongCardValue, LongRealValue
     or SetValue. *)
VAR
  prod64 : CARD64T;
  stat   : Status;
BEGIN
    IF op1.class = LongCardValue THEN
      CARD64.Mul (op1.LongCardVal, op2.LongCardVal, prod64, stat);
      success := (stat = Success);
      IF success THEN
        result.class := LongCardValue;
        result.LongCardVal := prod64; 
      ELSE
        result := ZeroValue;
      END; (* IF *)
    ELSIF op1.class = LongRealValue THEN
      success := (op2.LongRealVal = 0.0) OR
        (op1.LongRealVal <= (MaxLongReal / op2.LongRealVal));
      IF success THEN
        result.class := LongRealValue;
        result.LongRealVal := op1.LongRealVal * op2.LongRealVal; 
      ELSE
        result := ZeroRealValue;
      END; (* IF *)
    ELSIF op1.class = SetValue THEN
      success := TRUE;
      result.class := SetValue;
      result.SetVal := op1.SetVal * op2.SetVal; 
    ELSE
      CompilerError ('SuValues.Mult');
    END;
END Mult;
  
  (*======================================================================*)
   
PROCEDURE ConvertBytesToValue
  ( VAR bytes : ARRAY OF CHAR;
    length    : SHORTCARD;
    VAR val   : Value );
VAR
    i   : SHORTCARD;
    ok  : BOOLEAN;
    adr : ADDRESS;
    pch : POINTER TO CHAR;
BEGIN
    adr := ADR (val.class);
    FOR i := 0 TO TSIZE (ValueClass) - 1 DO
      pch := adr; pch^ := bytes [i]; INC (adr);
    END; (* FOR *)
    IF val.class = StringValue THEN
      ConvertToValue (GetString,
        bytes, TSIZE (ValueClass) - 1, length, val, ok);
    ELSE
      CASE val.class OF
      | BoolValue     : adr := ADR (val.BoolVal);
      | LongCardValue : adr := ADR (val.LongCardVal);
      | LongIntValue  : adr := ADR (val.LongIntVal);
      | LongRealValue : adr := ADR (val.LongRealVal);
      | CharValue     : adr := ADR (val.CharVal);
      | SetValue      : adr := ADR (val.SetVal);
      ELSE
        CompilerError ('SuValues.ConvertBytesToValue');
      END; (* CASE *)
      FOR i := TSIZE (ValueClass) TO length - 1 DO
        pch := adr; pch^ := bytes [i]; INC (adr);
      END; (* FOR *)
    END; (* IF *)
END ConvertBytesToValue;

  (*======================================================================*)

PROCEDURE ConvertShortCardToValue
  ( card    : SHORTCARD;
    VAR val : Value);
BEGIN
  val.class := LongCardValue;
  CARD64.FromCard (card, val.LongCardVal);
END ConvertShortCardToValue;

  (*======================================================================*)

PROCEDURE ConvertLongCardToValue
  ( card    : LONGCARD;
    VAR val : Value);
BEGIN
  val.class := LongCardValue;
  CARD64.FromLongCard (card, val.LongCardVal);
END ConvertLongCardToValue;
  
  (*======================================================================*)

PROCEDURE ConvertCard64ToValue
  ( card    : CARD64T;
    VAR val : Value);
BEGIN
    val.class := LongCardValue;
    val.LongCardVal := card;
END ConvertCard64ToValue;

  (*======================================================================*)

PROCEDURE ConvertInt64ToValue
  ( int     : INT64T;
    VAR val : Value);
VAR
  stat : Status;
BEGIN
    IF int.highBits < 0 THEN
      val.class := LongIntValue;
      val.LongIntVal := int;
    ELSE
      val.class := LongCardValue;
      INT64.ToCard64 (int, val.LongCardVal, stat);
    END; (* IF *)
END ConvertInt64ToValue;

  (*======================================================================*)
     
PROCEDURE ConvertLongIntToValue
  ( int     : LONGINT;
    VAR val : Value);
BEGIN
    IF int < 0 THEN
      val.class := LongIntValue;
      INT64.FromLongInt (int, val.LongIntVal);
    ELSE
      val.class := LongCardValue;
      CARD64.FromLongCard (int, val.LongCardVal);
    END;
END ConvertLongIntToValue;

  (*======================================================================*)
    
PROCEDURE ConvertBitsetToValue
  ( bits    : BITSET;
    VAR val : Value);
BEGIN
   val.class := SetValue; val.SetVal := bits;
END ConvertBitsetToValue;

  (*======================================================================*)
     
PROCEDURE ConvertCharToValue
  ( ch      : CHAR;
    VAR val : Value);
BEGIN
  val.class := CharValue; val.CharVal := ch;
END ConvertCharToValue;

  (*======================================================================*)

PROCEDURE calc1 (    op      : CalcOperator;
		       x       : Value;
		   VAR val     : Value;
		   VAR success : BOOLEAN);
    (* Perform the operation val := op x *)
BEGIN
    success := TRUE;
    IF x.class = BoolValue THEN
      val.class := BoolValue;
      val.BoolVal := NOT x.BoolVal;
      IF op = CalcIncr THEN
        success := val.BoolVal = TRUE;
      END;
    ELSIF op = CalcUnaryMinus THEN
      Negate (x, val, success);
    ELSE
      calc2 (CalcPlus, x, OneValue, val, success);
    END;
END calc1;

  (*======================================================================*)

PROCEDURE calc2 (    op      : CalcOperator;
		       x       : Value;
		       y       : Value;
		   VAR val     : Value;
		   VAR success : BOOLEAN);
  (* Perform the operation val := x op y *)
VAR 
  sc : CARDINAL; (* $$$ *)
  xAbs, yAbs : Value; 
  xNeg, yNeg : BOOLEAN;
  stat : Status;
BEGIN
    Abs (x, xAbs, xNeg); Abs (y, yAbs, yNeg); success := TRUE;
    CASE op OF
    | CalcPlus :
        IF NOT xNeg THEN
          IF NOT yNeg THEN (* x  +   y   -->   x  +  y *)
            Add (xAbs, yAbs, val, success);
          ELSE (* x  +  -y   -->  x  -  y  *)
            Sub (xAbs, yAbs, val, success);
          END;
        ELSE 
          IF NOT yNeg THEN (* -x  +   y   -->   y  -  x *)
            Sub (yAbs, xAbs, val, success);
          ELSE (* -x  +  -y   -->   -(x  +  y) *)
            Add (xAbs, yAbs, val, success); Negate (val, val, success);
          END;
	END;
 
    | CalcMinus :
        IF NOT xNeg THEN
          IF NOT yNeg THEN (* x  -  y  -->  x  -  y *)
            Sub (xAbs, yAbs, val, success);
          ELSE (* x  -  -y  -->  x  +  y *)
            Add (xAbs, yAbs, val, success);
          END;
        ELSE 
          IF NOT yNeg THEN (* -x  -   y  -->  -(y  +  x) *)
            Add (xAbs, yAbs, val, success); Negate (val, val, success);
          ELSE (* -x  -  -y  -->  y  -  x *)
            Sub (yAbs, xAbs, val, success);
          END;
	END;
 
    | CalcTimes :
        Mult (xAbs, yAbs, val, success);
	IF xNeg # yNeg THEN
	  Negate (val, val, success);
	END;

    | CalcDiv :
        IF yAbs.class = LongCardValue THEN
	  IF CARD64.isZero (yAbs.LongCardVal) THEN
	    success := FALSE; val := ZeroValue;
	  ELSE 
	    val.class := LongCardValue;
	    CARD64.Div (xAbs.LongCardVal, yAbs.LongCardVal, val.LongCardVal, stat);
	    IF xNeg # yNeg THEN Negate (val, val, success); END;
	  END;
        ELSIF yAbs.class = LongRealValue THEN
          val.class := LongRealValue;
          val.LongRealVal := xAbs.LongRealVal / yAbs.LongRealVal;
	  IF xNeg # yNeg THEN Negate (val, val, success); END;
        ELSE (* set value *)
          val.class := SetValue;
          val.SetVal := xAbs.SetVal / yAbs.SetVal;
        END;

    | CalcMod :
        IF CARD64.isZero (yAbs.LongCardVal) OR yNeg THEN
          success := FALSE; val := ZeroValue;
        ELSE 
          val.class := LongCardValue;
          CARD64.Mod (xAbs.LongCardVal, yAbs.LongCardVal, val.LongCardVal, stat);
          IF xNeg THEN Negate (val, val, success); END;
        END;

    | CalcOr :
	val.class := BoolValue;
	val.BoolVal := x.BoolVal OR y.BoolVal;

    | CalcAnd :
	val.class := BoolValue;
	val.BoolVal := x.BoolVal AND y.BoolVal;

    | CalcEq :
	val.class := BoolValue;
        IF xNeg # yNeg THEN val.BoolVal := FALSE;
        ELSE
	  CASE x.class OF
	  | BoolValue :
              val.BoolVal := x.BoolVal = y.BoolVal;
	  | LongCardValue :
              val.BoolVal := CARD64.eq (x.LongCardVal, y.LongCardVal);
	  | LongIntValue :
              val.BoolVal := INT64.eq (x.LongIntVal, y.LongIntVal);
	  | LongRealValue :
              val.BoolVal := x.LongRealVal = y.LongRealVal;
	  | CharValue :
              val.BoolVal := x.CharVal = y.CharVal;
	  | SetValue :
              val.BoolVal := x.SetVal = y.SetVal;
	  | StringValue :
              CompilerError ("illegal call of calc2"); 
	  END (* CASE *);
        END (* IF *);

    | CalcNotEq :
	val.class := BoolValue;
        IF xNeg # yNeg THEN val.BoolVal := TRUE;
        ELSE
	  CASE x.class OF
	  | BoolValue :
              val.BoolVal := x.BoolVal # y.BoolVal;
	  | LongCardValue :
              val.BoolVal := CARD64.neq (x.LongCardVal, y.LongCardVal);
	  | LongIntValue :
              val.BoolVal := INT64.neq (x.LongIntVal, y.LongIntVal);
	  | LongRealValue :
              val.BoolVal := x.LongRealVal # y.LongRealVal;
	  | CharValue :
              val.BoolVal := x.CharVal # y.CharVal;
	  | SetValue :
              val.BoolVal := x.SetVal # y.SetVal;
	  | StringValue :
              CompilerError ("illegal call of calc2"); 
	  END (* CASE *);
        END (* IF *);

    | CalcLessOrEq :
	val.class := BoolValue;
        IF xNeg # yNeg THEN val.BoolVal := xNeg;
        ELSE
	  CASE x.class OF
	  | BoolValue :
              val.BoolVal := x.BoolVal <= y.BoolVal;
	  | LongCardValue, LongIntValue :
            IF xNeg THEN
              val.BoolVal := CARD64.gteq (xAbs.LongCardVal, yAbs.LongCardVal);
            ELSE
              val.BoolVal := CARD64.lteq (xAbs.LongCardVal, yAbs.LongCardVal);
            END;
	  | LongRealValue :
              val.BoolVal := x.LongRealVal <= y.LongRealVal;
	  | CharValue :
              val.BoolVal := x.CharVal <= y.CharVal;
	  | SetValue :
              val.BoolVal := x.SetVal <= y.SetVal;
	  | StringValue :
              CompilerError ("illegal call of calc2"); 
	  END (* CASE *);
        END (* IF *);

    | CalcLess :
	val.class := BoolValue;
        IF xNeg # yNeg THEN val.BoolVal := xNeg;
        ELSE
	  CASE x.class OF
	  | BoolValue :
              val.BoolVal := x.BoolVal < y.BoolVal;
	  | LongCardValue, LongIntValue :
            IF xNeg THEN
              val.BoolVal := CARD64.gt (xAbs.LongCardVal, yAbs.LongCardVal);
            ELSE
              val.BoolVal := CARD64.lt (xAbs.LongCardVal, yAbs.LongCardVal);
            END;
	  | LongRealValue :
              val.BoolVal := x.LongRealVal < y.LongRealVal;
	  | CharValue :
              val.BoolVal := x.CharVal < y.CharVal;
	  | SetValue, StringValue :
              CompilerError ("illegal call of calc2"); 
	  END (* CASE *);
        END (* IF *);

    | CalcGreaterOrEq :
	val.class := BoolValue;
        IF xNeg # yNeg THEN val.BoolVal := NOT xNeg;
        ELSE
	  CASE x.class OF
	  | BoolValue :
              val.BoolVal := x.BoolVal >= y.BoolVal;
	  | LongCardValue, LongIntValue :
            IF xNeg THEN
              val.BoolVal := CARD64.lteq (xAbs.LongCardVal, yAbs.LongCardVal);
            ELSE
              val.BoolVal := CARD64.gteq (xAbs.LongCardVal, yAbs.LongCardVal);
            END;
	  | LongRealValue :
              val.BoolVal := x.LongRealVal >= y.LongRealVal;
	  | CharValue :
              val.BoolVal := x.CharVal >= y.CharVal;
	  | SetValue :
              val.BoolVal := x.SetVal >= y.SetVal;
	  | StringValue :
              CompilerError ("illegal call of calc2"); 
	  END (* CASE *);
        END (* IF *);

    | CalcGreater :
	val.class := BoolValue;
        IF xNeg # yNeg THEN val.BoolVal := NOT xNeg;
        ELSE
	  CASE x.class OF
	  | BoolValue :
              val.BoolVal := x.BoolVal > y.BoolVal;
	  | LongCardValue, LongIntValue :
            IF xNeg THEN
              val.BoolVal := CARD64.lt (xAbs.LongCardVal, yAbs.LongCardVal);
            ELSE
              val.BoolVal := CARD64.gt (xAbs.LongCardVal, yAbs.LongCardVal);
            END;
	  | LongRealValue :
              val.BoolVal := x.LongRealVal > y.LongRealVal;
	  | CharValue :
              val.BoolVal := x.CharVal > y.CharVal;
	  | SetValue, StringValue :
              CompilerError ("illegal call of calc2"); 
	  END (* CASE *);
        END (* IF *);

    | CalcIn :
	val.class := BoolValue;
        IF xAbs.class = CharValue THEN
	  val.BoolVal := ORD (xAbs.CharVal) IN yAbs.SetVal;
        ELSE
	  CARD64.ToCard (xAbs.LongCardVal, sc, stat);
	  IF stat # Success THEN
	    val.BoolVal := FALSE;
	  ELSE
	    val.BoolVal := sc IN yAbs.SetVal;
	  END;
        END;
    END (* CASE *);
END calc2;

  (*======================================================================*)

PROCEDURE AddRangeToSet (    lwb    : Value;
	                       upb    : Value;
	                       set    : Value;
                           VAR result : Value);
  (* result := set + {lwb .. upb} *)
    VAR
      i, lb, ub : CARDINAL;
      stat      : Status;
BEGIN
    IF lwb.class = CharValue THEN
      lb := ORD (lwb.CharVal); ub := ORD (upb.CharVal);
    ELSE
      CARD64.ToCard (lwb.LongCardVal, lb, stat);
      IF stat # Success THEN CompilerError ('AddRangeToSet: lwb overflow'); END;
      CARD64.ToCard (upb.LongCardVal, ub, stat);
      IF stat # Success THEN CompilerError ('AddRangeToSet: upb overflow'); END;
    END;
    FOR i := lb TO ub DO INCL (set.SetVal, i); END;
    result := set;
END AddRangeToSet;

  (*======================================================================*)

PROCEDURE ValRange (val : Value) : ValueRange;
  (* Returns the smallest range containing val *)
BEGIN
    CASE val.class OF
      LongCardValue : 
        IF CARD64.lteq (val.LongCardVal, MaxShortInt64) THEN
          RETURN RangeSIorSCorLIorLC
        ELSIF CARD64.lteq (val.LongCardVal, MaxShortCard64) THEN
          RETURN RangeSCorLIorLC
        ELSIF CARD64.lteq (val.LongCardVal, MaxLongInt64) THEN
          RETURN RangeLIorLC
        ELSE
          RETURN RangeLONGCARD
        END;
    | LongIntValue :
        IF val.LongIntVal.highBits >= 0 THEN
	        CompilerError ('ValRange: LongIntVal >= 0');
        ELSIF INT64.lt (val.LongIntVal, MinShortInt64) THEN
	        RETURN RangeLONGINT
        ELSE
          RETURN RangeSIorLI
        END;
   | LongRealValue :
        IF ABS (val.LongRealVal) > MaxREAL THEN
	  RETURN RangeLONGREAL
        ELSE
	  RETURN RangeSRorLR
        END;
    | CardinalValue :
	CompilerError ("illegal call of ValRange, CardinalValue");
    | IntegerValue :
	CompilerError ("illegal call of ValRange, IntegerValue");
    | RealValue :
	CompilerError ("illegal call of ValRange, RealValue");
    | SetValue :
	CompilerError ("illegal call of ValRange, SetValue");
    | CharValue :
	CompilerError ("illegal call of ValRange, CharValue");
    | BoolValue :
	CompilerError ("illegal call of ValRange, BoolValue");
    | StringValue :
	CompilerError ("illegal call of ValRange, StringValue");
    ELSE
      CompilerError ("illegal call of ValRange");
    END (* CASE *);
END ValRange;

  (*======================================================================*)

PROCEDURE OrdOfValue (val : Value) : LONGCARD;
VAR
  res  : LONGCARD;
  stat : Status;
BEGIN
    CASE val.class OF
    | BoolValue     :
        IF val.BoolVal THEN RETURN True ELSE RETURN False END;
    | CharValue     : RETURN ORD (val.CharVal);
    | LongCardValue :
        CARD64.ToLongCard (val.LongCardVal, res, stat);
        IF stat # Success THEN
          CompilerError ('OrdOfValue: value exceeds LONGCARD');
        END;
        RETURN res;
    ELSE
      CompilerError ('illegal call of OrdOfValue');
    END;
END OrdOfValue;

  (*======================================================================*)

PROCEDURE ConvToBytes (    val    : Value;
			 VAR bytes  : ARRAY OF CHAR;
			 VAR Length : SHORTCARD);
  (* converts val to byte string *)
VAR
  i, high : SHORTCARD;
  pch : POINTER TO CHAR;
  index : StringRepresentation;
BEGIN
    pch := ADR (val.class);
    FOR i := 0 TO TSIZE (ValueClass) - 1 DO
      bytes [i] := pch^; pch := ADDRESS (pch) + 1;
    END;
    IF val.class = StringValue THEN
      Length := TSIZE (ValueClass);
      high := HIGH (bytes);
      index := val.StringVal;
      FOR i := 1 TO val.StringLength DO
	IF Length > high THEN
	  CompilerError ('buffer too small when calling ConvToBytes');
	END;
	bytes [Length] := index^; INC (Length);
	index := ADDRESS (index) + 1;
      END;
    ELSE
      CASE val.class OF
      | BoolValue :
           Length := TSIZE (BOOLEAN);  pch := ADR (val.BoolVal);
      |  LongCardValue :
           Length := TSIZE (CARD64T);  pch := ADR (val.LongCardVal);
      |  LongIntValue :
           Length := TSIZE (INT64T);   pch := ADR (val.LongIntVal);
      |  LongRealValue :
           Length := TSIZE (LONGREAL); pch := ADR (val.LongRealVal);
      |  CharValue :
           Length := TSIZE (CHAR);     pch := ADR (val.CharVal);
      |  SetValue :
           Length := TSIZE (BITSET);   pch := ADR (val.SetVal);
      ELSE
	CompilerError ('SuValues.ConvToBytes');
      END;
      INC (Length, TSIZE (ValueClass));

      FOR i := TSIZE (ValueClass) TO Length - 1 DO
	bytes [i] := pch^; pch := ADDRESS (pch) + 1;
      END;
    END (* IF *);
END ConvToBytes;

  (*======================================================================*)

PROCEDURE ConvToBool (val : Value) : BOOLEAN;
  (* Converts val to BOOLEAN - class must be of boolean type *)
BEGIN
    IF val.class # BoolValue THEN
      CompilerError ('illegal call of ConvToBool');
    END;
    RETURN val.BoolVal;
END ConvToBool;

  (*======================================================================*)
     
PROCEDURE ConvToShortCard (val : Value) : SHORTCARD;
  (* converts val to SHORTCARD *)
VAR
      res  : LONGCARD;
      stat : Status;
BEGIN 
    IF val.class = LongCardValue THEN
      CARD64.ToLongCard (val.LongCardVal, res, stat);
      IF (stat # Success) OR (res > MaxShortCard) THEN
        CompilerError ('ConvToShortCard: value out of range');
      END;
      RETURN res;
    ELSE
      CompilerError ('illegal call of ConvToCard');
    END;
END ConvToShortCard;

  (*======================================================================*)
   
PROCEDURE ConvToLongCard (val : Value) : LONGCARD;
  (* converts val to LONGCARD *)
VAR
      res  : LONGCARD;
      stat : Status;
BEGIN
    IF val.class = LongCardValue THEN
      CARD64.ToLongCard (val.LongCardVal, res, stat);
      IF stat # Success THEN
        CompilerError ('ConvToLongCard: value out of range');
      END;
      RETURN res;
    ELSE
      CompilerError ('illegal call of ConvToLongCard');
    END;
END ConvToLongCard;

  (*======================================================================*)

PROCEDURE ConvToCard64 ( val : Value; VAR res : CARD64T );
   (* converts val to CARD64T *)
BEGIN
    IF val.class = LongCardValue THEN
      res := val.LongCardVal
    ELSE
      CompilerError ('illegal call of ConvToCard64');
    END;
END ConvToCard64;

  (*======================================================================*)

PROCEDURE ConvToShortInt (val : Value) : SHORTINT;
  (* converts val to SHORTINT *)
    VAR
      res  : LONGINT;
      stat : Status;
BEGIN
    CASE val.class OF
    | LongIntValue  :
        INT64.ToLongInt (val.LongIntVal, res, stat);
        IF (stat # Success) OR (res < MinShortInt) THEN
          CompilerError ('ConvToShortInt: value out of range');
        END;
        RETURN res;
    | LongCardValue :
        IF NOT CARD64.lteq (val.LongCardVal, MaxShortInt64) THEN
          CompilerError ('ConvToShortInt: value out of range');
        END;
        RETURN val.LongCardVal.lowBits;
    ELSE
      CompilerError ('illegal call of ConvToInt');
    END;
END ConvToShortInt;

  (*======================================================================*)

PROCEDURE ConvToLongInt (val : Value) : LONGINT;
  (* converts val to LONGINT *)
VAR
      res  : LONGINT;
      stat : Status;
BEGIN
    CASE val.class OF
    | LongIntValue  :
        INT64.ToLongInt (val.LongIntVal, res, stat);
        IF stat # Success THEN
          CompilerError ('ConvToLongInt: value out of range');
        END;
        RETURN res;
    | LongCardValue :
        IF NOT CARD64.lteq (val.LongCardVal, MaxLongInt64) THEN
          CompilerError ('ConvToLongInt: value out of range');
        END;
        RETURN val.LongCardVal.lowBits;
    ELSE
      CompilerError ('illegal call of ConvToLongInt');
    END;
END ConvToLongInt;

  (*======================================================================*)

PROCEDURE ConvToInt64 ( val : Value; VAR res : INT64T );
  (* converts val to INT64T *)
VAR
    stat : Status;
BEGIN
    CASE val.class OF
    | LongIntValue  :
        res := val.LongIntVal;
    | LongCardValue :
        INT64.FromCard64(val.LongCardVal, res, stat);
        IF stat # Success THEN
          CompilerError ('ConvToInt64: value out of range')
        END
    ELSE
      CompilerError ('illegal call of ConvToInt64');
    END;
END ConvToInt64;

  (*======================================================================*)

PROCEDURE ConvToReal (val : Value) : REAL;
  (* converts val to REAL *)
BEGIN
  IF val.class # LongRealValue THEN
    CompilerError ('illegal call of ConvToReal');
  END;
  RETURN val.LongRealVal;
END ConvToReal;

  (*======================================================================*)

PROCEDURE ConvToLongReal (val : Value) : LONGREAL;
  (* converts val to LONGREAL *)
BEGIN
  IF val.class # LongRealValue THEN
    CompilerError ('illegal call of ConvToLongReal');
  END;
  RETURN val.LongRealVal;
END ConvToLongReal;

  (*======================================================================*)

PROCEDURE ConvertLongRealToValue ( r : LONGREAL; VAR val : Value );
BEGIN
  val.class := LongRealValue;
  val.LongRealVal := r;
END ConvertLongRealToValue;

  (*======================================================================*)

PROCEDURE Card32ToLongReal ( n : LONGCARD ) : LONGREAL;
BEGIN
  RETURN LFLOAT(LONGINT(n DIV 65536)) * 65536.0 + LFLOAT(LONGINT(n MOD 65536));
END Card32ToLongReal;

  (*======================================================================*)

PROCEDURE ConvWholeToLongReal
    ( val : Value; VAR res : LONGREAL; VAR ok : BOOLEAN );
CONST
    TwoPow32 = 4294967296.0;
VAR
    c64, hiC64   : CARD64T;
    i64, zeroI64 : INT64T;
    hi, lo       : LONGCARD;
    neg          : BOOLEAN;
    stat         : Status;
BEGIN
    ok := FALSE;
    CASE val.class OF
    | LongCardValue :
        c64 := val.LongCardVal;
        CARD64.Shr(c64, 32, hiC64);
        CARD64.ToLongCard(hiC64, hi, stat);
        CARD64.FromLongCard(hi, hiC64);
        CARD64.Shl(hiC64, 32, hiC64);
        CARD64.Sub(c64, hiC64, hiC64, stat);
        CARD64.ToLongCard(hiC64, lo, stat);
        res := Card32ToLongReal(hi) * TwoPow32 + Card32ToLongReal(lo);
        ok := TRUE;
    | LongIntValue :
        i64 := val.LongIntVal;
        INT64.SetZero(zeroI64);
        neg := INT64.lt(i64, zeroI64);
        IF INT64.isMin(i64) THEN
          res := -9223372036854775808.0;
          ok := TRUE;
          RETURN;
        END;
        IF neg THEN
          INT64.Neg(i64, i64, stat);
        END;
        INT64.ToCard64(i64, c64, stat);
        CARD64.Shr(c64, 32, hiC64);
        CARD64.ToLongCard(hiC64, hi, stat);
        CARD64.FromLongCard(hi, hiC64);
        CARD64.Shl(hiC64, 32, hiC64);
        CARD64.Sub(c64, hiC64, hiC64, stat);
        CARD64.ToLongCard(hiC64, lo, stat);
        res := Card32ToLongReal(hi) * TwoPow32 + Card32ToLongReal(lo);
        IF neg THEN
          res := -res;
        END;
        ok := TRUE;
    ELSE
    END;
END ConvWholeToLongReal;

  (*======================================================================*)

PROCEDURE LongRealToCard32 ( x : LONGREAL ) : LONGCARD;
VAR
      hi16, lo16 : LONGINT;
BEGIN
    IF x <= 0.0 THEN
      RETURN 0;
    END;
    hi16 := LTRUNC(x / 65536.0);
    lo16 := LTRUNC(x - LFLOAT(hi16) * 65536.0);
    IF lo16 < 0 THEN lo16 := 0 END;
    RETURN LONGCARD(hi16) * 65536 + LONGCARD(lo16);
END LongRealToCard32;

  (*======================================================================*)

PROCEDURE ConvLongRealToWhole
    ( val : Value; isSigned : BOOLEAN; minVal, maxVal : Value;
      VAR res : Value; VAR ok : BOOLEAN );
CONST
      TwoPow32 = 4294967296.0;
      MaxCard64Plus1 = 18446744073709551616.0;
VAR
      r, absR, hiR, loR  : LONGREAL;
      hi, lo             : LONGCARD;
      c64, loC64, maxPos : CARD64T;
      i64                : INT64T;
      b1, b2             : Value;
      s1, s2             : BOOLEAN;
      stat               : Status;
BEGIN
    ok := FALSE;
    IF val.class # LongRealValue THEN
      RETURN;
    END;
    r := val.LongRealVal;
    IF r >= 0.0 THEN
      IF r >= MaxCard64Plus1 THEN
        RETURN;
      END;
      hiR := r / TwoPow32;
      IF hiR >= TwoPow32 THEN
        RETURN;
      END;
      hi := LongRealToCard32(hiR);
      loR := r - Card32ToLongReal(hi) * TwoPow32;
      IF loR < 0.0 THEN loR := 0.0 END;
      IF loR >= TwoPow32 THEN
        INC(hi);
        loR := loR - TwoPow32;
      END;
      lo := LongRealToCard32(loR);
      CARD64.FromLongCard(hi, c64);
      CARD64.Shl(c64, 32, c64);
      CARD64.FromLongCard(lo, loC64);
      CARD64.Add(c64, loC64, c64, stat);
      res.class := LongCardValue;
      res.LongCardVal := c64;
    ELSE
      IF NOT isSigned THEN
        RETURN;
      END;
      absR := -r;
      IF absR >= MaxCard64Plus1 THEN
        RETURN;
      END;
      hiR := absR / TwoPow32;
      IF hiR >= TwoPow32 THEN
        RETURN;
      END;
      hi := LongRealToCard32(hiR);
      loR := absR - Card32ToLongReal(hi) * TwoPow32;
      IF loR < 0.0 THEN loR := 0.0 END;
      IF loR >= TwoPow32 THEN
        INC(hi);
        loR := loR - TwoPow32;
      END;
      lo := LongRealToCard32(loR);
      CARD64.FromLongCard(hi, c64);
      CARD64.Shl(c64, 32, c64);
      CARD64.FromLongCard(lo, loC64);
      CARD64.Add(c64, loC64, c64, stat);
      CARD64.Pow2(63, maxPos);
      IF CARD64.eq(c64, maxPos) THEN
        INT64.SetMin(i64);
      ELSE
        INT64.FromCard64(c64, i64, stat);
        IF stat # Success THEN
          RETURN;
        END;
        INT64.Neg(i64, i64, stat);
        IF stat # Success THEN
          RETURN;
        END;
      END;
      res.class := LongIntValue;
      res.LongIntVal := i64;
    END;
    calc2(CalcGreaterOrEq, res, minVal, b1, s1);
    calc2(CalcLessOrEq, res, maxVal, b2, s2);
    IF s1 AND s2 AND ConvToBool(b1) AND ConvToBool(b2) THEN
      ok := TRUE;
    END;
END ConvLongRealToWhole;

  (*======================================================================*)
 
PROCEDURE ConvToChar (val : Value) : CHAR;
  (* converts val to CHAR (CHAR value allowed) *)
BEGIN
    IF val.class # CharValue THEN
      CompilerError ('illegal call of ConvToChar');
    END;
    RETURN val.CharVal;
END ConvToChar;

  (*======================================================================*)

PROCEDURE ConvToSet (val : Value) : BITSET;
  (* converts val to BITSET (set value allowed) *)
BEGIN
    IF val.class # SetValue THEN
      CompilerError ('illegal call of ConvToSet');
    END;
    RETURN val.SetVal;
END ConvToSet;

  (*======================================================================*)

PROCEDURE ConvToString (val : Value; VAR str : ARRAY OF CHAR);
  (* converts val to string (string value allowed) *)
VAR
  i, high : SHORTCARD;
  index : StringRepresentation;
BEGIN
    index := val.StringVal; high := HIGH (str);
    FOR i := 1 TO val.StringLength DO
      IF i >= high THEN
	CompilerError ('buffer too small when calling ConvToString');
      END;
      str [i - 1] := index^;
      index := ADDRESS (index) + 1;
    END;
    str [val.StringLength] := CHR(0);
END ConvToString;

  (*======================================================================*)

PROCEDURE StringLength ( val : Value ) : SHORTCARD;
BEGIN
  RETURN val.StringLength
END StringLength;

  (*======================================================================*)

PROCEDURE InitCalc;
BEGIN
  InitTypeMap;

  Ten64.highBits := 0;
  Ten64.lowBits  := 10;

  Sixteen64.highBits := 0;
  Sixteen64.lowBits  := 16;

  MaxCard32.highBits      := 0;
  MaxCard32.lowBits       := 0FFFFFFFFH;

  MaxCard64.highBits      := 0FFFFFFFFH;
  MaxCard64.lowBits       := 0FFFFFFFFH;

  MaxInt32.highBits       := 0;
  MaxInt32.lowBits        := 07FFFFFFFH;

  MinInt32.highBits       := -1;
  MinInt32.lowBits        := 080000000H;

  MaxInt64.highBits       := 7FFFFFFFH;
  MaxInt64.lowBits        := 0FFFFFFFFH;

  MinInt64.highBits       := -2147483647 - 1;
  MinInt64.lowBits        := 0;

  MaxShortCard64.highBits := 0;
  MaxShortCard64.lowBits  := 0FFFFH;

  MaxShortInt64.highBits  := 0;
  MaxShortInt64.lowBits   := 07FFFH;

  MinShortInt64.highBits  := -1;
  MinShortInt64.lowBits   := 0FFFF8000H;

  AbsMinInt64.highBits    := 80000000H;
  AbsMinInt64.lowBits     := 0;

  MaxLongInt64.highBits  := 7FFFFFFFH;
  MaxLongInt64.lowBits   := 0FFFFFFFFH;

  MinLongInt64.highBits  := -2147483647 - 1;
  MinLongInt64.lowBits   := 0;

  RealZero     := FLOAT(0);
  RealOne      := FLOAT(1);
  RealTen      := FLOAT(10);
  RealDotOne   := RealOne / RealTen;
  MaxREAL      := MaxReal;
  MaxLONGREAL  := MaxLongReal;
  MaxRealDiv10 := MaxLONGREAL / RealTen;

  WITH ZeroRealValue DO class := RealValue;      RealVal     := RealZero; END;
  WITH ZeroValue     DO class := LongCardValue;  CARD64.SetZero (LongCardVal); END;
  WITH OneValue      DO class := LongCardValue;  CARD64.SetOne (LongCardVal); END;
  WITH TrueValue     DO class := BoolValue;      BoolVal     := TRUE;     END;
  WITH EmptySetValue DO class := SetValue;       SetVal      := {};       END;

(* MIN(CHAR) *)
  WITH MinCharValue DO 
    class := CharValue; CharVal := VAL (CHAR, MinChar);
  END;

(* MAX(CHAR) *)
  WITH MaxCharValue DO 
    class := CharValue; CharVal := VAL (CHAR, MaxChar);
  END;

(* MAX(BITSET) *)
  WITH MaxBitSetValue DO 
    class := LongCardValue; CARD64.FromLongCard (MaxBitset, LongCardVal);
  END;

(* MAX(CARDINAL16) *)
  WITH MaxCard16Value DO
    class := LongCardValue; LongCardVal := MaxShortCard64;
  END;

(* MAX(CARDINAL32) *)
  WITH MaxCard32Value DO
    class := LongCardValue; LongCardVal := MaxCard32;
  END;

(* MAX(CARDINAL64) *)
  WITH MaxCard64Value DO
    class := LongCardValue; LongCardVal := MaxCard64;
  END;

(* MIN(INTEGER16) *)
  WITH MinInt16Value DO
    class := LongIntValue; LongIntVal := MinShortInt64;
  END;

(* MAX(INTEGER16) *)
  WITH MaxInt16Value DO
    class := LongCardValue; LongCardVal := MaxShortInt64;
  END;

(* MIN(INTEGER32) *)
  WITH MinInt32Value DO
    class := LongIntValue; LongIntVal := MinInt32;
  END;

(* MAX(INTEGER32) *)
  WITH MaxInt32Value DO
    class := LongCardValue; LongCardVal := MaxInt32;
  END;

(* MIN(INTEGER64) *)
  WITH MinInt64Value DO
    class := LongIntValue; LongIntVal := MinInt64;
  END;

(* MAX(INTEGER64) *)
  WITH MaxInt64Value DO
    class := LongCardValue;
    LongCardVal.highBits := 7FFFFFFFH;
    LongCardVal.lowBits  := 0FFFFFFFFH;
  END;

(* MAX(SHORTCARD) *)
  WITH MaxShortCardValue DO
    class := LongCardValue; LongCardVal := MaxShortCard64;
  END;

(* MAX(LONGCARD) *)
  WITH MaxLongCardValue DO
    class := LongCardValue; LongCardVal := MaxCard64;
  END;

(* MIN(SHORTINT) *)
  WITH MinShortIntValue DO
    class := LongIntValue; LongIntVal := MinShortInt64;
  END;

(* MAX(SHORTINT) *)
  WITH MaxShortIntValue DO
    class := LongCardValue; LongCardVal := MaxShortInt64;
  END;

(* MIN(LONGINT) *)
  WITH MinLongIntValue DO 
    class := LongIntValue; LongIntVal := MinInt64;
  END;

(* MAX(LONGINT) *)
  WITH MaxLongIntValue DO 
    class := LongCardValue;
    LongCardVal.highBits := 7FFFFFFFH;
    LongCardVal.lowBits  := 0FFFFFFFFH;
  END;
(* MIN(REAL) *)
  WITH MinRealValue DO
    class := LongRealValue; LongRealVal := MinReal;
  END;

(* MAX(REAL) *)
  WITH MaxRealValue DO
    class := LongRealValue; LongRealVal := MaxReal;
  END;

(* MIN(LONGREAL) *)
  WITH MinLongRealValue DO
    class := LongRealValue; LongRealVal := MinLongReal;
  END;

(* MAX(LONGREAL) *)
  WITH MaxLongRealValue DO
    class := LongRealValue; LongRealVal := MaxLongReal;
  END;
END InitCalc;

END SuValues.
