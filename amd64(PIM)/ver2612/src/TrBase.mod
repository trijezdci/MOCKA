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

(* BK Nov 2026 : removed synonyms and octals *)

IMPLEMENTATION MODULE TrBase;

(******************************************************************************)

IMPORT SuBase;
IMPORT SuErrors;
IMPORT SuTokens;
IMPORT SuTree;
IMPORT CgTypeMap;
IMPORT SuValues;
IMPORT DfTable;
IMPORT DfScopes;
IMPORT CgMobil;

IMPORT CARD64, INT64, BitOp, BitShift, SYSTEM;

FROM CgMobil IMPORT DataTempo;
FROM SuTokens  IMPORT Ident, MaxStringLength;
FROM SuErrors  IMPORT UndefSourcePos, CompilerError;
FROM CgTypeMap IMPORT MaxBitset, MaxShortCard, MaxLongCard;

FROM SuValues  IMPORT
  CalcOperator, calc1, ConvertCard64ToValue, ConvertInt64ToValue,
  ConvertShortCardToValue, ConvertToValue, ConvToCard64, ConvToInt64,
  ConvToSet, MaxCharValue, MinCharValue, MaxCard32Value, MinInt32Value,
  MaxInt32Value, OrdOfValue, TrueValue, Value, ValueClass, ZeroValue;

FROM DfScopes  IMPORT
  TypeCARD32, TypeINT32, TypeSHORTCARD, TypeLONGCARD, TypeERROR;
  
FROM DfTable IMPORT StandardProcedure, Type, TypeClass;
 
(* ************************************************************************* *
 *                                                                           *
 *   Content of this compilation unit:                                       *
 *                                                                           *
 *      MODULE TerminalSymbolNodeHandler;                                    *
 *      MODULE DefTabRetrieval;                                              *
 *      MODULE SupportIntermediateCodeGeneration;                            *
 *      MODULE ModeHandler;                                                  *
 *      MODULE RangeCheckHandler;                                            *
 *      MODULE TypeTransfers;						                                     *
 *      MODULE TestOutput;                                                   *
 *      PROCEDURE MaxArgForPOW;                                              *
 *      PROCEDURE EvalConstBitShift;                                         *
 *      PROCEDURE ValueToBits64;                                             *
 *      PROCEDURE Bits64ToValue;                                             *
 *      PROCEDURE InitTrBase;                                                *
 *                                                                           *
 * ************************************************************************* *)


CONST 
  StringBuffLength = MaxStringLength + 1;
  (* length of buffer to process terminal symbols that are strings. *)


(******************************************************************************)
(* Procedures to process SuTree nodes that represent terminal symbols.        *)
(******************************************************************************)
 

MODULE TerminalSymbolNodeHandler;
 
  
  IMPORT Attributes, AttrKind, TypeOfArithmeticValue;
   
  IMPORT INT64;
  FROM SuErrors IMPORT SourcePosition;
  FROM SuTokens IMPORT Ident, GetIdentRepr;
  FROM SuTree   IMPORT Node, GetIdent, GetValue;
  FROM SuValues IMPORT Value;
  FROM DfScopes IMPORT TypeCHAR, TypeSTRING;
 
  EXPORT TermIdent,
	 TermIntNumber,
	 TermRealNumber,
	 TermChar,
	 TermString;
	  
  (*--------------------------------------------------------------------------*)
   
  PROCEDURE TermIdent (     ThisNode : Node; 
			VAR id       : Ident; 
			VAR IdRep    : ARRAY OF CHAR; 
			VAR pos      : SourcePosition);
  BEGIN
    GetIdent (ThisNode,pos,id);
    GetIdentRepr (id,IdRep);
  END TermIdent;

  (*--------------------------------------------------------------------------*)
 
  PROCEDURE TermIntNumber ( ThisNode : Node; VAR Attr : Attributes );
  VAR val : Value; pos : SourcePosition;
  BEGIN
    GetValue (ThisNode,pos,val);
    Attr.pos  := pos;
    Attr.kind := IsConstant;
    Attr.val  := val;
    Attr.type := TypeOfArithmeticValue (val);
  END TermIntNumber;

  (*--------------------------------------------------------------------------*)

  PROCEDURE TermRealNumber ( ThisNode : Node; VAR Attr : Attributes );
  VAR val : Value; pos : SourcePosition;
  BEGIN
    GetValue (ThisNode,pos,val);
    Attr.pos  := pos;
    Attr.kind := IsConstant;
    Attr.val  := val;
    Attr.type := TypeOfArithmeticValue (val);
  END TermRealNumber;

  (*--------------------------------------------------------------------------*)

  PROCEDURE TermChar ( ThisNode : Node; VAR Attr : Attributes );
  VAR val : Value; pos : SourcePosition;
  BEGIN
    GetValue (ThisNode,pos,val);
    Attr.pos  := pos;
    Attr.kind := IsConstant;
    Attr.val  := val;
    Attr.type := TypeCHAR;
  END TermChar;

  (*--------------------------------------------------------------------------*)

  PROCEDURE TermString ( ThisNode : Node; VAR Attr : Attributes );
  VAR val : Value; 
      pos : SourcePosition;
  BEGIN
    GetValue (ThisNode,pos,val);
    Attr.pos  := pos;
    Attr.kind := IsConstant;
    Attr.val  := val;
    Attr.type := TypeSTRING;
 END TermString;
  
END TerminalSymbolNodeHandler; 
 

 
(******************************************************************************)
(* Procedures to retrieve different kinds of information about types.         *)
(******************************************************************************)


MODULE DefTabRetrieval;
 
  IMPORT Attributes, AttrKind, FalseValue;
   
  FROM SuErrors  IMPORT ERROR, CompilerError;
  FROM CgTypeMap IMPORT MaxLongInt, MaxChar, AdjustedArrayElemSize;
  FROM SuValues  IMPORT Value, ValueRange,
		        ZeroValue, TrueValue,
		        MinCharValue, MaxCharValue,
            MaxCard32Value, MaxInt32Value, MinInt32Value,
		        MaxShortCardValue, MaxLongCardValue, MaxCard64Value,
		        MinShortIntValue, MaxShortIntValue,
		        MinLongIntValue, MaxLongIntValue,
            MinInt64Value, MaxInt64Value,
		        MinRealValue, MaxRealValue,
		        MinLongRealValue, MaxLongRealValue,
		        MaxBitSetValue,
		        ConvToBool, ConvToLongInt, OrdOfValue, ValRange;
  FROM DfScopes  IMPORT TypeSHORTCARD, TypeLONGCARD, TypeCARD64,
    TypeSHORTINT, TypeLONGINT, TypeINT64, TypeREAL, TypeLONGREAL,
		TypeSIorLI, TypeSIorSCorLIorLC, TypeSCorLIorLC, TypeLIorLC,
    TypeSRorLR, TypeADDRESS;
  FROM DfTable   IMPORT Type, TypeClass, TypeDescription;
   
  EXPORT TypeOfArithmeticValue,
	 GetRange,
	 GetStaticArrayBounds,
	 GetHighOfStaticArrayForOpenArray,
	 GetStaticArrayFieldCount,
	 SignedType,
	 IsExpression,
	 IsExpression1,
	 IsAddressable,
	 IsArithmeticType;
   
  (*--------------------------------------------------------------------------*)

  PROCEDURE TypeOfArithmeticValue ( val : Value ) : Type;
  BEGIN  (* TypeOfArithmeticValue *)
    CASE ValRange (val) OF
    | RangeLONGINT:          RETURN TypeLONGINT;
    | RangeINT64:            RETURN TypeINT64;
    | RangeLONGCARD:         RETURN TypeLONGCARD;
    | RangeCARD64:           RETURN TypeCARD64;
    | RangeLONGREAL:         RETURN TypeLONGREAL;
    | RangeSIorLI:           RETURN TypeSIorLI;
    | RangeSIorSCorLIorLC:   RETURN TypeSIorSCorLIorLC;
    | RangeSCorLIorLC:       RETURN TypeSCorLIorLC;
    | RangeLIorLC:           RETURN TypeLIorLC;
    | RangeSRorLR:           RETURN TypeSRorLR;
    ELSE
      CompilerError ("assertion violation");
    END; (* CASE *)
  END TypeOfArithmeticValue;

  (*--------------------------------------------------------------------------*)
 
  PROCEDURE GetRange ( ty : Type; VAR lwb, upb : Value );
  BEGIN
    CASE ty^.class OF
    | ClassBOOLEAN    : lwb := FalseValue;       upb := TrueValue;
    | ClassCHAR       : lwb := MinCharValue;     upb := MaxCharValue;
    | ClassSHORTCARD  : lwb := ZeroValue;        upb := MaxShortCardValue;
    | ClassCARD32     : lwb := ZeroValue;        upb := MaxCard32Value;
    | ClassLONGCARD   : lwb := ZeroValue;        upb := MaxLongCardValue;
    | ClassCARD64     : lwb := ZeroValue;        upb := MaxCard64Value;
    | ClassSHORTINT   : lwb := MinShortIntValue; upb := MaxShortIntValue;
    | ClassINT32      : lwb := MinInt32Value;    upb := MaxInt32Value;
    | ClassLONGINT    : lwb := MinLongIntValue;  upb := MaxLongIntValue;
    | ClassINT64      : lwb := MinInt64Value;    upb := MaxInt64Value;
    | ClassREAL       : lwb := MinRealValue;     upb := MaxRealValue;
    | ClassLONGREAL   : lwb := MinLongRealValue; upb := MaxLongRealValue;
    | ClassBITSET     : lwb := ZeroValue;        upb := MaxBitSetValue;
    | EnumerationType : lwb := ZeroValue;        upb := ty^.MaxVal;
    | SubrangeType    : lwb := ty^.first;        upb := ty^.last;
    | SetType         : GetRange (ty^.BaseTypeOfSetType,lwb,upb);
    | ClassADDRESS    : lwb := ZeroValue;        upb := MaxLongCardValue;
    | ArrayType       : lwb := ty^.lwb;          upb := ty^.upb;

    (* compiler types *)
    | ClassSIorLI        : lwb := MinLongIntValue; upb := MaxLongIntValue;
    | ClassSIorSCorLIorLC: lwb := ZeroValue;       upb := MaxLongCardValue;
    | ClassSCorLIorLC    : lwb := ZeroValue;       upb := MaxLongCardValue;
    | ClassLIorLC        : lwb := ZeroValue;       upb := MaxLongCardValue;
    | ClassSRorLR        : lwb := MinLongRealValue; upb := MaxLongRealValue;
    ELSE
      CompilerError ("assertion violation");
    END;
  END GetRange;
 
  (*--------------------------------------------------------------------------*)
   
  PROCEDURE GetStaticArrayBounds ( ArrayType : Type; VAR lwb, upb : LONGINT );
  VAR
    IndexDescr : TypeDescription;
    span       : Value;
    IntSpan    : SHORTINT;
    success    : BOOLEAN;
  BEGIN (* GetStaticArrayBounds *)
    IndexDescr := ArrayType^.IndexType^;
    span       := ZeroValue;
    lwb        := MaxLongInt;
    upb        := 0;
    success    := FALSE;
    CASE IndexDescr.class OF
      ClassBOOLEAN:      lwb := 0; upb := 1;
    | ClassCHAR:         lwb := 0; upb := MaxChar;
    | EnumerationType:   lwb := 0;
		         upb := OrdOfValue (IndexDescr.MaxVal);
    | SubrangeType:      
        CASE IndexDescr.BaseTypeOfSubrangeType^.class OF
          ClassBOOLEAN :
            IF ConvToBool (IndexDescr.first) THEN
              lwb := OrdOfValue (TrueValue);
            ELSE
              lwb := OrdOfValue (FalseValue);
            END; (* IF *)
            IF ConvToBool (IndexDescr.last) THEN
              upb := OrdOfValue (TrueValue);
            ELSE
              upb := OrdOfValue (FalseValue);
            END; (* IF *)
        | ClassCHAR:     lwb := OrdOfValue (IndexDescr.first);
	                 upb := OrdOfValue (IndexDescr.last);
        | ClassSHORTCARD,
          ClassCARD32,
          ClassLONGCARD,
          ClassCARD64,
          ClassSHORTINT,
          ClassINT32,
          ClassLONGINT,
          ClassINT64 :
            lwb := ConvToLongInt (IndexDescr.first);
            upb := ConvToLongInt (IndexDescr.last);
        | EnumerationType:
            lwb := ConvToLongInt (IndexDescr.first);
            upb := ConvToLongInt (IndexDescr.last);
        ELSE (* CASE *)
          CompilerError ("assertion violation");
        END; (* CASE *)
    ELSE (* CASE *)
      CompilerError ("assertion violation");
    END; (* CASE *)
  END GetStaticArrayBounds;
 
  (*--------------------------------------------------------------------------*)

  PROCEDURE GetHighOfStaticArrayForOpenArray 
	      ( ArrayType, OpenArrayComponentType : Type; VAR high : LONGINT );
  VAR StatElemSize, OpElemSize : LONGINT;
  BEGIN (* GetHighOfStaticArrayForOpenArray *)
   StatElemSize := AdjustedArrayElemSize (ArrayType^.ComponentType^.size,
       ArrayType^.ComponentType^.align); (* HE 04/90 *) 
   OpElemSize   := AdjustedArrayElemSize (OpenArrayComponentType^.size,
       ArrayType^.ComponentType^.align); (* HE 04/90 *) 
   IF StatElemSize = OpElemSize THEN
     high := GetStaticArrayFieldCount(ArrayType) - 1;
   ELSE
     high := GetStaticArrayFieldCount(ArrayType) * StatElemSize DIV OpElemSize;
   END; (* IF *)
  END GetHighOfStaticArrayForOpenArray;
 
  (*--------------------------------------------------------------------------*)
 
  PROCEDURE GetStaticArrayFieldCount ( ArrayType : Type ) : LONGINT;
  VAR lwb, upb : LONGINT;
  BEGIN
    GetStaticArrayBounds (ArrayType,lwb,upb);
    RETURN upb - lwb + 1;
  END GetStaticArrayFieldCount;
 
  (*--------------------------------------------------------------------------*)

  PROCEDURE SignedType ( ty : Type ) : BOOLEAN;
  BEGIN (* SignedType *)
    IF ty^.class = SubrangeType THEN
      ty := ty^.BaseTypeOfSubrangeType;
    END; (* IF *)
    RETURN (ty^.class = ClassSHORTINT)
      OR (ty^.class = ClassINT32)
      OR (ty^.class = ClassLONGINT)
      OR (ty^.class = ClassINT64)
      OR (ty^.class = ClassSIorLI);
  END SignedType;
 
  (*--------------------------------------------------------------------------*)
 
  PROCEDURE IsExpression ( attr : Attributes ) : BOOLEAN;
  BEGIN
    IF ((attr.kind = IsError) OR
	(attr.kind = IsVariableObj) OR
	(attr.kind = IsFieldObj) OR
	(attr.kind = IsProcedureObj) OR
	(attr.kind = IsRecordField) OR
	(attr.kind = IsArrayElement) OR
	(attr.kind = IsReferencedObject) OR
	(attr.kind = IsConstant) OR
	(attr.kind = IsDynExpression))
    THEN
      RETURN TRUE;
    ELSE
      ERROR ("expression expected",attr.pos);
      RETURN FALSE;
    END; (* IF *)
  END IsExpression;
 
  (*--------------------------------------------------------------------------*)
 
  PROCEDURE IsExpression1 ( attr : Attributes ) : BOOLEAN;
  BEGIN
    RETURN (attr.kind = IsError) OR
	   (attr.kind = IsVariableObj) OR
	   (attr.kind = IsFieldObj) OR
	   (attr.kind = IsProcedureObj) OR
	   (attr.kind = IsRecordField) OR
	   (attr.kind = IsArrayElement) OR
	   (attr.kind = IsReferencedObject) OR
	   (attr.kind = IsConstant) OR
	   (attr.kind = IsDynExpression);
  END IsExpression1;
 
  (*--------------------------------------------------------------------------*)
  
  PROCEDURE IsAddressable ( attr : Attributes ) : BOOLEAN;
  BEGIN 
    RETURN (attr.kind = IsVariableObj) OR
	   (attr.kind = IsFieldObj) OR
	   (attr.kind = IsRecordField) OR
	   (attr.kind = IsArrayElement) OR
	   (attr.kind = IsReferencedObject);
  END IsAddressable;
   
  (*--------------------------------------------------------------------------*)
     
  PROCEDURE IsArithmeticType ( ty : Type ) : BOOLEAN;
  BEGIN
    IF ty^.class = SubrangeType THEN
      ty := ty^.BaseTypeOfSubrangeType;
    END; (* IF *)
    RETURN (ty = TypeLONGCARD)
        OR (ty = TypeCARD64)
        OR (ty = TypeADDRESS)
        OR (ty = TypeSHORTCARD)
        OR (ty = TypeLONGINT)
        OR (ty = TypeINT64)
        OR (ty = TypeSHORTINT)
        OR (ty = TypeLONGREAL)
        OR (ty = TypeREAL)
        OR (ty^.class = ClassSIorLI)
        OR (ty^.class = ClassSIorSCorLIorLC)
        OR (ty^.class = ClassSCorLIorLC)
        OR (ty^.class = ClassLIorLC)
        OR (ty^.class = ClassSRorLR);
  END IsArithmeticType;
   

END DefTabRetrieval;
     


(******************************************************************************)
(*  Support procedures for intermediate code generation.                      *)
(******************************************************************************)


MODULE SupportIntermediateCodeGeneration;
 
  IMPORT INT64, CARD64, Attributes, AttrKind, StringBuffLength, SuValues;
   
  (* modules local to this compilation unit *)
  FROM DefTabRetrieval   IMPORT IsAddressable, IsArithmeticType;
  FROM ModeHandler       IMPORT ModeOf, AdjustMode;
  FROM RangeCheckHandler IMPORT ConstantIsInRange;
                        
  (* other compilation units *)
  FROM SuErrors  IMPORT SourcePosition, ERROR, CompilerError;
  FROM CgTypeMap IMPORT MaxChar, MaxLongInt, HighFieldOffset;
  FROM SuValues  IMPORT Value, ValueRange, CalcOperator,
                        ValRange, OrdOfValue, StringLength, ConvToBool, ConvToChar,
                        ConvToString, ConvToSet, ConvToShortCard, ConvToLongCard,
                        ConvToShortInt, ConvToLongInt, ConvToInt64, ConvToCard64, ConvToReal, ConvToLongReal,
                        ConvertToValue;
  FROM DfTable   IMPORT Type, TypeClass;
  FROM DfScopes  IMPORT TypeSHORTCARD, TypeSTRING, TypeERROR, TypeADDRESS,
                        TypeWORD, TypeCHAR, TypeBOOLEAN;
  FROM CgMobil   IMPORT DataOperand, AddressOperand, UndefOperand,
                        StringIndex,
                        BoolConstant, CharConstant,
                        ShortCardConstant, LongCardConstant, Card64Constant,
                        ShortIntConstant, LongIntConstant, Int64Constant,
                        RealConstant, LongRealConstant,
                        NilConstant, SetConstant,
                        DeclareString, StringAddr, Content;
   
  EXPORT ConvertCharToString,
         ConstToOp,
         ValueToOp,
         UseObject;
                    
(* -------------------------------------------------------------------------
   SupportIntermediateCodeGeneration.ConvertCharToString(attr)
   -------------------------------------------------------------------------
   Converts a constant character into a string constant.
   ------------------------------------------------------------------------- *)

  PROCEDURE ConvertCharToString ( VAR attr : Attributes );
  VAR
    buff : ARRAY [0..2] OF CHAR;
    success : BOOLEAN;
  BEGIN (* ConvertCharToString *)
    buff[0] := "'";
    buff[1] := ConvToChar(attr.val);
    buff[2] := "'";
    ConvertToValue(GetString, buff, 0, 2, attr.val, success);
    attr.type := TypeSTRING;
  END ConvertCharToString;
 
(* -------------------------------------------------------------------------
   SupportIntermediateCodeGeneration.ConstToOp(attr, TargetType)
   -------------------------------------------------------------------------
   Converts the constant (expression) denoted by 'attr' into an
   operand (description) of type 'TargetType'. The pre-condition is
   'attr.kind = IsConstant' with the constant in 'attr.val' (not checked).
   The post-condition is 'attr.kind = IsDynExpression' with the operand
   description (of type 'TargetType') in 'attr.op'.
   ------------------------------------------------------------------------- *)

  PROCEDURE ConstToOp ( VAR attr : Attributes; TargetType : Type );
  VAR
    op : DataOperand;
  BEGIN
    IF attr.type = TypeERROR THEN 
      RETURN;
    ELSE
      ValueToOp(attr.val, attr.type, TargetType, op, attr.pos);
      attr.type := TargetType; 
      attr.kind := IsDynExpression; 
      attr.op   := op;
    END; (* IF *)
  END ConstToOp;
 
(* -------------------------------------------------------------------------
   SupportIntermediateCodeGeneration.ValueToOp(val, ValType, TargetType, op, pos)
   -------------------------------------------------------------------------
   Converts the constant value 'val' of type 'ValType' into the
   corresponding operand 'op' of type 'TargetType'.
   ------------------------------------------------------------------------- *)

  PROCEDURE ValueToOp
     (    val        : Value; 
          ValType    : Type; 
          TargetType : Type;
      VAR op         : DataOperand; 
          pos        : SourcePosition);
    VAR
      stringindx     : StringIndex;
      buff           : ARRAY [0..StringBuffLength-1] OF CHAR;
      LengthOfString : SHORTCARD;

  (* -----------------------------------------------------------------------
     ValueToOp.ValueToOpOfValType(val, ValType, op)
     -----------------------------------------------------------------------
     Converts the constant value 'val' of type 'ValType' into the
     corresponding operand 'op' of type 'ValType'.
     ----------------------------------------------------------------------- *)

    PROCEDURE ValueToOpOfValType
      ( val : Value; ValType : Type; VAR op : DataOperand );
    VAR
      i64 : INT64.INT64T;
      c64 : CARD64.CARD64T;
    BEGIN
      IF ValType^.class = SubrangeType THEN 
        ValType := ValType^.BaseTypeOfSubrangeType;
      END; (* IF *)
      CASE ValType^.class OF
        ClassBOOLEAN :
          BoolConstant(ConvToBool(val), op);
      | ClassCHAR :
          CharConstant(ConvToChar(val), op);
      | ClassWORD :
          IF ValType^.size = 1 THEN
            CharConstant(VAL(CHAR, OrdOfValue(val)), op);
          ELSE
            LongCardConstant(ConvToLongCard(val), op);
          END; (* IF *)
      | ClassSHORTINT,
        ClassSIorLI,
        ClassSIorSCorLIorLC :
          ShortIntConstant(ConvToShortInt(val), op);
      | ClassSHORTCARD,
        ClassSCorLIorLC :
          ShortCardConstant(ConvToShortCard(val), op);
      | ClassINT32 :
          LongIntConstant(ConvToLongInt(val), op);
      | ClassLIorLC :
          IF val.class = SuValues.LongCardValue THEN
            LongCardConstant(ConvToLongCard(val), op);
          ELSE
            LongIntConstant(ConvToLongInt(val), op);
          END;
      | ClassLONGINT,
        ClassINT64 :
          ConvToInt64(val, i64);
          Int64Constant(i64.lowBits, i64.highBits, op);
      | ClassCARD32 :
          LongCardConstant(ConvToLongCard(val), op);
      | ClassLONGCARD,
        ClassCARD64,
        ClassADDRESS,
        ClassOPAQUE,
        PointerType :
          ConvToCard64(val, c64);
          Card64Constant(c64.lowBits, c64.highBits, op);
      | ClassREAL,
        ClassSRorLR :
          RealConstant(ConvToReal(val), op);
      | ClassLONGREAL :
          LongRealConstant(ConvToLongReal(val), op);
      | ClassNIL :
          NilConstant(op);
      | EnumerationType :
          IF ValType^.size = TypeSHORTCARD^.size THEN
            ShortCardConstant(OrdOfValue(val), op);
          ELSIF ValType^.size = TypeCHAR^.size THEN
            CharConstant(VAL(CHAR, OrdOfValue(val)), op);
          ELSE
            LongCardConstant(OrdOfValue(val), op);
          END; (* IF *)
      | ClassBITSET :
          SetConstant(ConvToSet(val), op);
      | SetType :
          SetConstant(ConvToSet(val), op);
      | ClassSTRING :
          LengthOfString := StringLength(val);
          IF LengthOfString > (HIGH(buff) - 1) THEN
            ERROR("buffer to small", pos);
          ELSE
            ConvToString(val, buff);
          END; (* IF *)
          buff[LengthOfString] := CHR(0);
          DeclareString(LengthOfString + 1, buff, stringindx);
      ELSE
        CompilerError("assertion violation");
      END; (* CASE *)
    END ValueToOpOfValType;
  
  BEGIN (* ValueToOp *)
   
    op := UndefOperand;
     
    IF (TargetType # TypeERROR) AND (ValType # TypeERROR) THEN
       
      IF ValType^.class = SubrangeType THEN 
        ValType := ValType^.BaseTypeOfSubrangeType;
      END; (* IF *)
      IF TargetType^.class = SubrangeType THEN 
        TargetType := TargetType^.BaseTypeOfSubrangeType;
      END; (* IF *)
       
      CASE TargetType^.class OF
       
        ClassBOOLEAN :
          IF ValType = TypeBOOLEAN THEN
            IF ConvToBool(val) THEN 
              BoolConstant(TRUE, op);
            ELSE
              BoolConstant(FALSE, op);
            END; (* IF *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)
      | ClassCHAR :
          IF ValType = TypeCHAR THEN
            CharConstant(ConvToChar(val), op);
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)
      | ClassSHORTCARD,
        ClassSCorLIorLC :
          IF IsArithmeticType(ValType) THEN
            IF ConstantIsInRange(TargetType, ValType, val, pos) THEN
              CASE ValRange(val) OF
                RangeLONGINT, RangeINT64 :
                  ShortCardConstant(ConvToLongInt(val), op);
              | RangeLONGCARD, RangeCARD64 :
                  ShortCardConstant(ConvToLongCard(val), op);
              | RangeSIorLI :
                  ShortCardConstant(ConvToShortInt(val), op);
              | RangeSIorSCorLIorLC :
                  ShortCardConstant(ConvToShortInt(val), op);
              | RangeSCorLIorLC :
                  ShortCardConstant(ConvToShortCard(val), op);
              | RangeLIorLC :
                  ShortCardConstant(ConvToLongInt(val), op);
              ELSE
                CompilerError("assertion violation");
              END; (* CASE *)
            ELSE (* op must have a non-nil value *)
              ShortCardConstant(0, op);
            END; (* IF *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)
      | ClassCARD32 :
          IF IsArithmeticType(ValType) THEN
            IF ConstantIsInRange(TargetType, ValType, val, pos) THEN
              CASE ValRange(val) OF
                RangeLONGCARD, RangeCARD64, RangeLIorLC :
                  LongCardConstant(ConvToLongCard(val), op);
              | RangeLONGINT, RangeINT64 :
                  LongCardConstant(ConvToLongInt(val), op);
              | RangeSIorLI, RangeSIorSCorLIorLC :
                  LongCardConstant(ConvToShortInt(val), op);
              | RangeSCorLIorLC :
                  LongCardConstant(ConvToShortCard(val), op);
              ELSE
                CompilerError("assertion violation");
              END; (* CASE *)
            ELSE (* op must have a non-nil value *)
              LongCardConstant(0, op);
            END; (* IF *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)
      | ClassLONGCARD,
        ClassCARD64 :
          IF IsArithmeticType(ValType) THEN
            IF ConstantIsInRange(TargetType, ValType, val, pos) THEN
              CASE ValRange(val) OF
                RangeLONGCARD, RangeCARD64 :
                  Card64Constant(val.LongCardVal.lowBits,
                    val.LongCardVal.highBits, op);
              | RangeLONGINT, RangeINT64 :
                  Card64Constant(val.LongIntVal.lowBits,
                    VAL(LONGCARD, val.LongIntVal.highBits), op);
              | RangeLIorLC :
                  Card64Constant
                    (val.LongCardVal.lowBits,val.LongCardVal.highBits, op);
              | RangeSIorLI, RangeSIorSCorLIorLC :
                  Card64Constant(VAL(LONGCARD, ConvToShortInt(val)), 0, op);
              | RangeSCorLIorLC :
                  Card64Constant(VAL(LONGCARD, ConvToShortCard(val)), 0, op);
              ELSE
                CompilerError("assertion violation");
              END; (* CASE *)
            ELSE
              Card64Constant(0, 0, op);
            END; (* IF *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)
      | ClassSHORTINT,
        ClassSIorSCorLIorLC,
        ClassSIorLI :
          IF IsArithmeticType(ValType) THEN
            IF ConstantIsInRange(TargetType, ValType, val, pos) THEN
              CASE ValRange(val) OF
                RangeLONGCARD, RangeCARD64 :
                  ShortIntConstant(ConvToLongCard(val), op);
              | RangeLONGINT, RangeINT64, RangeLIorLC :
                  ShortIntConstant(ConvToLongInt(val), op);
              | RangeSIorLI, RangeSIorSCorLIorLC :
                  ShortIntConstant(ConvToShortInt(val), op);
              | RangeSCorLIorLC :
                  ShortIntConstant(ConvToShortCard(val), op);
              ELSE
                CompilerError("assertion violation");
              END; (* CASE *)
            ELSE (* op must have a non-nil value *)
              ShortIntConstant(0, op);
            END; (* IF *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)
      | ClassINT32,
        ClassLIorLC :
          IF IsArithmeticType(ValType) THEN
            IF ConstantIsInRange(TargetType, ValType, val, pos) THEN
              CASE ValRange(val) OF
                RangeLONGCARD, RangeCARD64 :
                  LongIntConstant(ConvToLongCard(val), op);
              | RangeLONGINT, RangeINT64, RangeLIorLC :
                  LongIntConstant(ConvToLongInt(val), op);
              | RangeSIorLI, RangeSIorSCorLIorLC :
                  LongIntConstant(ConvToShortInt(val), op);
              | RangeSCorLIorLC :
                  LongIntConstant(ConvToShortCard(val), op);
              ELSE
                CompilerError("assertion violation");
              END; (* CASE *)
            ELSE (* op must have a non-nil value *)
              LongIntConstant(0, op);
            END; (* IF *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)
      | ClassLONGINT,
        ClassINT64 :
          IF IsArithmeticType(ValType) THEN
            IF ConstantIsInRange(TargetType, ValType, val, pos) THEN
              CASE ValRange(val) OF
                RangeLONGCARD, RangeCARD64 :
                  Int64Constant(val.LongCardVal.lowBits,
                    VAL(LONGINT, val.LongCardVal.highBits), op);
              | RangeLONGINT, RangeINT64 :
                  Int64Constant(val.LongIntVal.lowBits,
                    val.LongIntVal.highBits, op);
              | RangeLIorLC :
                  Int64Constant
                    (val.LongCardVal.lowBits,
                      VAL(LONGINT, val.LongCardVal.highBits), op);
              | RangeSIorLI :
                  IF ConvToShortInt(val) < 0 THEN
                    Int64Constant(VAL(LONGCARD,
                      VAL(LONGINT, ConvToShortInt(val))), -1, op);
                  ELSE
                    Int64Constant(VAL(LONGCARD, ConvToShortInt(val)), 0, op);
                  END; (* IF *)
              | RangeSIorSCorLIorLC :
                  Int64Constant(VAL(LONGCARD, ConvToShortInt(val)), 0, op);
              | RangeSCorLIorLC :
                  Int64Constant(VAL(LONGCARD, ConvToShortCard(val)), 0, op);
              ELSE
                CompilerError("assertion violation");
              END; (* CASE *)
            ELSE
              Int64Constant(0, 0, op);
            END; (* IF *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)

      | ClassADDRESS,
        ClassOPAQUE,
        PointerType,
        ClassPROC,
        ProcedureType :
          IF ValType^.class = ClassNIL THEN
            NilConstant(op);
          ELSIF IsArithmeticType(ValType) THEN
            CASE ValRange(val) OF
              RangeLONGCARD, RangeCARD64,
              RangeSIorSCorLIorLC,
              RangeSCorLIorLC,
              RangeLIorLC :
                LongCardConstant(ConvToLongCard(val), op);
            ELSE
              CompilerError("assertion violation");
            END; (* CASE *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)

      | ClassREAL,
        ClassSRorLR :
          IF IsArithmeticType(ValType) THEN
            IF ValRange(val) = RangeSRorLR THEN
              RealConstant(ConvToReal(val), op);
            ELSE
              CompilerError("assertion violation");
            END; (* CASE *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)

      | ClassLONGREAL :
          IF IsArithmeticType(ValType) THEN
            CASE ValRange(val) OF
              RangeLONGREAL,
              RangeSRorLR :
                LongRealConstant(ConvToLongReal(val), op);
            ELSE
              CompilerError("assertion violation");
            END; (* CASE *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)

      | ClassNIL :
          IF ValType^.class = ClassNIL THEN
            NilConstant(op);
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)

      | EnumerationType :
          IF ValType^.class = EnumerationType THEN
            IF TargetType^.size = TypeSHORTCARD^.size THEN
              ShortCardConstant(OrdOfValue(val), op);
            ELSIF TargetType^.size = TypeCHAR^.size THEN
              CharConstant(VAL(CHAR, OrdOfValue(val)), op);
            ELSE
              LongCardConstant(OrdOfValue(val), op);
            END; (* IF *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)

      | ClassBITSET :
          IF ValType^.class = ClassBITSET THEN
            SetConstant(ConvToSet(val), op);
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)

      | SetType :
          IF ValType^.class = SetType THEN
            SetConstant(ConvToSet(val), op);
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)

      | ClassSTRING :
          IF ValType^.class = ClassSTRING THEN
            LengthOfString := StringLength(val);
            IF LengthOfString > (HIGH(buff) - 1) THEN
              ERROR("buffer to small", pos);
            ELSE
              ConvToString(val, buff);
            END; (* IF *)
            buff[LengthOfString] := CHR(0);
            DeclareString(LengthOfString + 1, buff, stringindx);
            StringAddr(stringindx, op);
          ELSE
            CompilerError("assertion violation");
          END; (* IF *)

      | ClassWORD :
          IF (ValType^.class = ClassSIorLI)
            OR (ValType^.class = ClassSIorSCorLIorLC)
            OR (ValType^.class = ClassSCorLIorLC)
            OR (ValType^.class = ClassLIorLC)
            OR (ValType^.class = ClassSHORTCARD)
            OR (ValType^.class = ClassCARD32)
            OR (ValType^.class = ClassLONGCARD)
            OR (ValType^.class = ClassCARD64)
            OR (ValType^.class = ClassSHORTINT)
            OR (ValType^.class = ClassINT32)
            OR (ValType^.class = ClassLONGINT)
            OR (ValType^.class = ClassINT64) THEN
            IF TargetType^.size = 1 THEN
              CharConstant(VAL(CHAR, ConvToLongCard(val)), op);
            ELSE
              LongCardConstant(ConvToLongCard(val), op);
            END; (* IF *)
          ELSE
            ValueToOpOfValType(val, ValType, op);
            AdjustMode(ValType, TargetType, op, op);
          END; (* IF *)
      ELSE
        CompilerError("assertion violation");
      END; (* CASE *)
    END; (* IF *)
  END ValueToOp;
 
(* -------------------------------------------------------------------------
   SupportIntermediateCodeGeneration.UseObject(attr)
   -------------------------------------------------------------------------
   Gets the content of an addressable scalar object into attr.op.
   ------------------------------------------------------------------------- *)

  PROCEDURE UseObject ( VAR attr : Attributes );
  VAR
    dataOp : DataOperand;
  BEGIN
    IF IsAddressable(attr) THEN
      CASE attr.type^.class OF
        ClassBOOLEAN, ClassCHAR,
        ClassSHORTCARD, ClassCARD32,
        ClassLONGCARD, ClassCARD64,
        ClassSHORTINT, ClassINT32,
        ClassLONGINT, ClassINT64,
        EnumerationType, SubrangeType,
        ClassREAL, ClassLONGREAL,
        ClassBITSET, SetType,
        ClassADDRESS, PointerType, ClassOPAQUE,
        ClassWORD,
        ClassSIorLI, ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC,
        ClassSRorLR,
        ClassPROC, ProcedureType :
          Content(ModeOf(attr.type), attr.op, dataOp);
          attr.op := dataOp;
      ELSE
      END; (* CASE *)
    END; (* IF *)
  END UseObject;
   
END SupportIntermediateCodeGeneration;


(******************************************************************************)
(*      M o d e   H a n d l e r                                               *)
(******************************************************************************)


MODULE ModeHandler;
  (* other compilation units *)
  FROM SuErrors  IMPORT CompilerError;

  FROM CgTypeMap IMPORT ByteSize, WordSize, LongSize, DoubleSize;

  FROM DfTable   IMPORT Type, TypeClass;

  FROM DfScopes  IMPORT TypeSHORTCARD, TypeCARD32, TypeLONGCARD, TypeCARD64,
                        TypeSHORTINT, TypeINT32, TypeLONGINT, TypeINT64,
                        TypeREAL, TypeLONGREAL, TypeBOOLEAN, TypeCHAR,
                        TypeBITSET, TypeWORD, TypeADDRESS;

  FROM CgMobil   IMPORT DataOperand, UndefOperand, Mode, Coerce;
   
  EXPORT ModeSHORTCARD, ModeCARD32, ModeLONGCARD, ModeCARD64,
         ModeSHORTINT, ModeINT32, ModeLONGINT, ModeINT64,
         ModeREAL, ModeLONGREAL, ModeADDRESS, ModeCHAR,
         ModeBOOLEAN, ModeBITSET, ModeWORD,
         InitModeHandler, ModeOf, AdjustMode;
         

  VAR
    (* Modes of standard types *)
    ModeSHORTCARD,
    ModeCARD32,
    ModeLONGCARD, 
    ModeCARD64,
    ModeSHORTINT,
    ModeINT32,
    ModeLONGINT,
    ModeINT64,
    ModeREAL, 
    ModeLONGREAL, 
    ModeADDRESS, 
    ModeCHAR,
    ModeBOOLEAN, 
    ModeBITSET, 
    ModeWORD,
    UndefinedMode : Mode;
   
(* -------------------------------------------------------------------------
   ModeHandler.InitModeHandler()
   -------------------------------------------------------------------------
   Initializes mode variables to be exported.
   ------------------------------------------------------------------------- *)

  PROCEDURE InitModeHandler;
  BEGIN
     
    IF TypeSHORTCARD^.size = ByteSize THEN
      ModeSHORTCARD := UnsignedByte;
    ELSIF TypeSHORTCARD^.size = WordSize THEN
      ModeSHORTCARD := UnsignedWord;
    ELSIF TypeSHORTCARD^.size = LongSize THEN
      ModeSHORTCARD := UnsignedLong;
    ELSIF TypeSHORTCARD^.size = DoubleSize THEN
      ModeSHORTCARD := UnsignedQuad;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown SHORTCARD size");
    END; (* IF *)
     
    IF TypeLONGCARD^.size = ByteSize THEN
      ModeLONGCARD := UnsignedByte;
    ELSIF TypeLONGCARD^.size = WordSize THEN
      ModeLONGCARD := UnsignedWord;
    ELSIF TypeLONGCARD^.size = LongSize THEN
      ModeLONGCARD := UnsignedLong;
    ELSIF TypeLONGCARD^.size = DoubleSize THEN
      ModeLONGCARD := UnsignedQuad;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown LONGCARD size");
    END; (* IF *)

    IF TypeCARD32^.size = ByteSize THEN
      ModeCARD32 := UnsignedByte;
    ELSIF TypeCARD32^.size = WordSize THEN
      ModeCARD32 := UnsignedWord;
    ELSIF TypeCARD32^.size = LongSize THEN
      ModeCARD32 := UnsignedLong;
    ELSIF TypeCARD32^.size = DoubleSize THEN
      ModeCARD32 := UnsignedQuad;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown CARDINAL32 size");
    END; (* IF *)
    
    IF TypeCARD64^.size = ByteSize THEN
      ModeCARD64 := UnsignedByte;
    ELSIF TypeCARD64^.size = WordSize THEN
      ModeCARD64 := UnsignedWord;
    ELSIF TypeCARD64^.size = LongSize THEN
      ModeCARD64 := UnsignedLong;
    ELSIF TypeCARD64^.size = DoubleSize THEN
      ModeCARD64 := UnsignedQuad;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown CARDINAL64 size");
    END; (* IF *)
     
    IF TypeSHORTINT^.size = ByteSize THEN
      ModeSHORTINT := SignedByte;
    ELSIF TypeSHORTINT^.size = WordSize THEN
      ModeSHORTINT := SignedWord;
    ELSIF TypeSHORTINT^.size = LongSize THEN
      ModeSHORTINT := SignedLong;
    ELSIF TypeSHORTINT^.size = DoubleSize THEN
      ModeSHORTINT := SignedQuad;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown SHORTINT size");
    END; (* IF *)
     
    IF TypeLONGINT^.size = ByteSize THEN
      ModeLONGINT := SignedByte;
    ELSIF TypeLONGINT^.size = WordSize THEN
      ModeLONGINT := SignedWord;
    ELSIF TypeLONGINT^.size = LongSize THEN
      ModeLONGINT := SignedLong;
    ELSIF TypeLONGINT^.size = DoubleSize THEN
      ModeLONGINT := SignedQuad;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown LONGINT size");
    END; (* IF *)

    IF TypeINT32^.size = ByteSize THEN
      ModeINT32 := SignedByte;
    ELSIF TypeINT32^.size = WordSize THEN
      ModeINT32 := SignedWord;
    ELSIF TypeINT32^.size = LongSize THEN
      ModeINT32 := SignedLong;
    ELSIF TypeINT32^.size = DoubleSize THEN
      ModeINT32 := SignedQuad;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown INTEGER32 size");
    END; (* IF *)

    IF TypeINT64^.size = ByteSize THEN
      ModeINT64 := SignedByte;
    ELSIF TypeINT64^.size = WordSize THEN
      ModeINT64 := SignedWord;
    ELSIF TypeINT64^.size = LongSize THEN
      ModeINT64 := SignedLong;
    ELSIF TypeINT64^.size = DoubleSize THEN
      ModeINT64 := SignedQuad;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown INTEGER64 size");
    END; (* IF *)
     
    IF TypeREAL^.size = LongSize THEN
      ModeREAL := FloatShort;
    ELSIF TypeREAL^.size = DoubleSize THEN
      ModeREAL := FloatLong;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown REAL size");
    END; (* IF *)
     
    IF TypeLONGREAL^.size = LongSize THEN
      ModeLONGREAL := FloatShort;
    ELSIF TypeLONGREAL^.size = DoubleSize THEN
      ModeLONGREAL := FloatLong;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown LONGREAL size");
    END; (* IF *)
     
    IF TypeADDRESS^.size = ByteSize THEN
      ModeADDRESS := UnsignedByte;
    ELSIF TypeADDRESS^.size = WordSize THEN
      ModeADDRESS := UnsignedWord;
    ELSIF TypeADDRESS^.size = LongSize THEN
      ModeADDRESS := UnsignedLong;
    ELSIF TypeADDRESS^.size = DoubleSize THEN
      ModeADDRESS := UnsignedQuad;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown ADDRESS size");
    END; (* IF *)
     
    IF TypeCHAR^.size = ByteSize THEN
      ModeCHAR := UnsignedByte;
    ELSIF TypeCHAR^.size = WordSize THEN
      ModeCHAR := UnsignedWord;
    ELSIF TypeCHAR^.size = LongSize THEN
      ModeCHAR := UnsignedLong;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown CHAR size");
    END; (* IF *)
     
    IF TypeBOOLEAN^.size = ByteSize THEN
      ModeBOOLEAN := UnsignedByte;
    ELSIF TypeBOOLEAN^.size = WordSize THEN
      ModeBOOLEAN := UnsignedWord;
    ELSIF TypeBOOLEAN^.size = LongSize THEN
      ModeBOOLEAN := UnsignedLong;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown BOOLEAN size");
    END; (* IF *)
     
    IF TypeBITSET^.size = ByteSize THEN
      ModeBITSET := UnsignedByte;
    ELSIF TypeBITSET^.size = WordSize THEN
      ModeBITSET := UnsignedWord;
    ELSIF TypeBITSET^.size = LongSize THEN
      ModeBITSET := UnsignedLong;
    ELSIF TypeBITSET^.size = DoubleSize THEN
      ModeBITSET := UnsignedQuad;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown BITSET size");
    END; (* IF *)
     
    IF TypeWORD^.size = ByteSize THEN
      ModeWORD := UnsignedByte;
    ELSIF TypeWORD^.size = WordSize THEN
      ModeWORD := UnsignedWord;
    ELSIF TypeWORD^.size = LongSize THEN
      ModeWORD := UnsignedLong;
    ELSE
      CompilerError("[TrBase.InitModeHandler]: unknown WORD size");
    END; (* IF *)

    UndefinedMode := SignedByte;
     
  END InitModeHandler;
   
(* -------------------------------------------------------------------------
   ModeHandler.ModeOf(ty)
   -------------------------------------------------------------------------
   Returns the corresponding CgMobil mode of 'ty'.
   ------------------------------------------------------------------------- *)

  PROCEDURE ModeOf ( ty : Type ) : Mode;
  BEGIN
    IF ty = NIL THEN 
      CompilerError("[TrBase.ModeOf]: ty = NIL");
    ELSIF ty^.class = SubrangeType THEN
      ty := ty^.BaseTypeOfSubrangeType;
    END; (* IF *)
    CASE ty^.class OF
      ClassSHORTCARD,
      ClassSIorSCorLIorLC,
      ClassSCorLIorLC :
        RETURN ModeSHORTCARD;
    | ClassSHORTINT,
      ClassSIorLI :
        RETURN ModeSHORTINT;
    | ClassCARD32 :
        RETURN ModeCARD32;
    | ClassLONGCARD :
        RETURN ModeLONGCARD;
    | ClassCARD64 :
        RETURN ModeCARD64;
    | ClassINT32,
      ClassLIorLC :
        RETURN ModeINT32;
    | ClassLONGINT :
        RETURN ModeLONGINT;
    | ClassINT64 :
        RETURN ModeINT64;
    | ClassREAL,
      ClassSRorLR :
        RETURN ModeREAL;
    | ClassLONGREAL :
        RETURN ModeLONGREAL;
    | ClassADDRESS,
      ClassOPAQUE,
      PointerType,
      ClassNIL,
      ClassPROC,
      ProcedureType :
        RETURN ModeADDRESS;
    | ClassBOOLEAN :
        RETURN ModeBOOLEAN;
    | ClassCHAR :
        RETURN ModeCHAR;
    | EnumerationType :
        IF ty^.size = ByteSize THEN
          RETURN UnsignedByte;
        ELSIF ty^.size = WordSize THEN
          RETURN UnsignedWord;
        ELSIF ty^.size = LongSize THEN
          RETURN UnsignedLong;
        ELSE
          CompilerError("assertion violation");
        END; (* IF *)
    | ClassBITSET :
        RETURN ModeBITSET;
    | SetType :
        RETURN ModeBITSET;
    | ClassWORD :
        RETURN ModeWORD;
    | ClassERROR :
        RETURN UndefinedMode;
    ELSE
      CompilerError("assertion violation");
    END; (* CASE *)
  END ModeOf;
   
(* -------------------------------------------------------------------------
   ModeHandler.AdjustMode(SourceType, DestType, SourceOp, AdjustedOp)
   -------------------------------------------------------------------------
   Coerces 'SourceOp' (of type 'SourceType') to the mode of 'DestType'.
   ------------------------------------------------------------------------- *)

  PROCEDURE AdjustMode
    ( SourceType     : Type;
      DestType       : Type;
      SourceOp       : DataOperand;
      VAR AdjustedOp : DataOperand );
  BEGIN (* AdjustMode *)
    IF (SourceType^.class # ClassERROR) AND (DestType^.class # ClassERROR) THEN
      IF ModeOf(SourceType) = ModeOf(DestType) THEN
        AdjustedOp := SourceOp;
      ELSE
        Coerce(ModeOf(SourceType), ModeOf(DestType), SourceOp, AdjustedOp);
      END; (* IF *)
    ELSE
      AdjustedOp := UndefOperand;
    END; (* IF *)
  END AdjustMode;
  
END ModeHandler; (* MODULE *)

  
(******************************************************************************)
(* Procedures for range checks.                                               *)
(******************************************************************************)


MODULE RangeCheckHandler;

  IMPORT Attributes, AttrKind, RangeCheckOption, BitsetBaseType,
         CheckLowerBound, CheckUpperBound;
   
  (* other local modules *)
  FROM DefTabRetrieval IMPORT IsExpression, SignedType, GetRange;
  FROM ModeHandler     IMPORT ModeOf, AdjustMode;
  FROM SupportIntermediateCodeGeneration IMPORT ValueToOp;

  (* other compilation units *)
  FROM SuErrors IMPORT SourcePosition, ERROR, CompilerError;
  FROM SuValues IMPORT Value, CalcOperator, ZeroValue, MaxBitSetValue,
                       calc2, ConvToBool, ConvToLongInt;
  FROM DfScopes IMPORT TypeSHORTCARD, TypeLONGCARD, TypeBITSET;
  FROM DfTable  IMPORT Type, TypeClass;
  FROM CgMobil  IMPORT DataOperand, UndefOperand, Mode, Check;
   
  EXPORT IsInRange,
         ConstantIsInRange,
         RuntimeRangeCheck,
         IsInSetBaseRange;
   
(* -------------------------------------------------------------------------
   RangeCheckHandler.IsInRange(ty, CheckLwb, CheckUpb, attr)
   -------------------------------------------------------------------------
   Returns TRUE if the expression described by 'attr' is in the range
   described by 'ty' (checked at compile time for constants).
   ------------------------------------------------------------------------- *)

  PROCEDURE IsInRange (     ty       : Type; 
                            CheckLwb : BOOLEAN;
                            CheckUpb : BOOLEAN;
                        VAR attr     : Attributes ) : BOOLEAN;
  BEGIN (* IsInRange *)
    IF (attr.kind = IsError) 
      OR (ty^.class = ClassERROR) 
      OR (attr.type = ty) 
    THEN
      RETURN TRUE;
    ELSIF attr.kind = IsConstant THEN
      RETURN ConstantIsInRange(ty, attr.type, attr.val, attr.pos);
    ELSIF IsExpression(attr) THEN
      RETURN TRUE;
    ELSE
      CompilerError("assertion violation");
    END; (* IF *)
  END IsInRange;
 
(* -------------------------------------------------------------------------
   RangeCheckHandler.ConstantIsInRange(ty, tyVal, val, pos)
   -------------------------------------------------------------------------
   Compile-time range check for constant 'val' against type 'ty'.
   ------------------------------------------------------------------------- *)

  PROCEDURE ConstantIsInRange (ty, tyVal : Type;
                               val       : Value; 
                               pos       : SourcePosition ) : BOOLEAN;
  VAR 
    lwb, upb, result1, result2 : Value; 
    success1, success2         : BOOLEAN;
  BEGIN (* ConstantIsInRange *)
    IF ty = tyVal THEN
      RETURN TRUE;
    ELSIF (ty^.class # ClassERROR) AND (tyVal^.class # ClassERROR) THEN
      CASE ty^.class OF
        ClassBOOLEAN, ClassCHAR,
        ClassNIL, PointerType, ClassOPAQUE,
        ClassPROC, ProcedureType, ClassWORD, ArrayType, RecordType, 
        ClassBITSET, SetType :
          RETURN TRUE;
      ELSE
        success1 := FALSE;
        success2 := FALSE;
        GetRange(ty, lwb, upb);
        calc2(CalcLessOrEq, val, upb, result1, success1);
        IF success1 THEN
          IF ConvToBool(result1) THEN
            calc2(CalcLessOrEq, lwb, val, result2, success2);
            IF success2 THEN
              IF ConvToBool(result2) THEN
                RETURN TRUE;
              ELSE
                ERROR("constant out of range ( < lwb )", pos);
              END; (* IF *)
            ELSE
              CompilerError("assertion violation");
            END; (* IF *)
          ELSE
            ERROR("constant out of range ( > upb )", pos);
          END; (* IF *)
        ELSE
          CompilerError("assertion violation");
        END; (* IF *)
      END; (* CASE *)
    END; (* IF *)
    RETURN FALSE;
  END ConstantIsInRange;
     
(* -------------------------------------------------------------------------
   RangeCheckHandler.RuntimeRangeCheck(ty, CheckLwb, CheckUpb, attr)
   -------------------------------------------------------------------------
   Emits intermediate code to check that 'attr.op' is in the range of 'ty'.
   ------------------------------------------------------------------------- *)

  PROCEDURE RuntimeRangeCheck
    ( ty       : Type; 
      CheckLwb : BOOLEAN;
      CheckUpb : BOOLEAN;
      VAR attr : Attributes );
  VAR 
    MinDestVal, MaxDestVal          : Value;
    MinSourceVal, MaxSourceVal      : Value;
    bool                            : Value;
    MinDestOp, MaxDestOp            : DataOperand;
    success                         : BOOLEAN;
    SourceType, DestType, CheckType : Type;
    CheckLowerVal, CheckUpperVal    : Value;
    CheckLower, CheckUpper          : BOOLEAN;
    CheckMode                       : Mode;

  (* -----------------------------------------------------------------------
     RuntimeRangeCheck.EvalCheckType()
     -----------------------------------------------------------------------
     Calculates 'CheckType' and 'CheckMode'.
     ----------------------------------------------------------------------- *)

    PROCEDURE EvalCheckType;
    VAR
      SignedSourceType, SignedDestType : BOOLEAN;
    BEGIN (* EvalCheckType *)
      SignedSourceType := SignedType(SourceType);
      SignedDestType   := SignedType(DestType);
      IF (SignedSourceType = SignedDestType) 
        AND (DestType^.size > SourceType^.size)
      THEN
        CheckType := DestType;
      ELSE
        CheckType := SourceType;
      END; (* IF *)
      CheckMode := ModeOf(CheckType);
    END EvalCheckType;
     
  BEGIN (* RuntimeRangeCheck *)
    IF (ty = attr.type) 
      OR (ty^.class = ClassERROR)
      OR (attr.type^.class = ClassERROR)
      OR ((attr.type^.class = SubrangeType) 
        AND (attr.type^.BaseTypeOfSubrangeType = ty))
    THEN
      (* no check *)
    ELSE
      DestType   := ty;
      SourceType := attr.type;
      CASE DestType^.class OF
        ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
        ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
        ClassSIorLI, ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC,
        ClassREAL, ClassLONGREAL, ClassSRorLR,
        ClassBOOLEAN, ClassCHAR, EnumerationType, SubrangeType :
      ELSE
        RETURN; (* no checks on composite types *)
      END; (* CASE *)
      CASE SourceType^.class OF
        ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
        ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
        ClassSIorLI, ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC,
        ClassREAL, ClassLONGREAL, ClassSRorLR,
        ClassBOOLEAN, ClassCHAR, EnumerationType, SubrangeType :
      ELSE
        RETURN; (* no checks on composite types *)
      END; (* CASE *)
       
      GetRange(DestType, MinDestVal, MaxDestVal);
      GetRange(SourceType, MinSourceVal, MaxSourceVal);
      calc2(CalcLess, MinSourceVal, MinDestVal, CheckLowerVal, success);
      calc2(CalcGreater, MaxSourceVal, MaxDestVal, CheckUpperVal, success);
      CheckLower := CheckLwb AND ConvToBool(CheckLowerVal);
      CheckUpper := CheckUpb AND ConvToBool(CheckUpperVal);
       
      IF CheckLower OR CheckUpper THEN
         
        EvalCheckType;
         
        IF CheckLower THEN
          ValueToOp(MinDestVal, DestType, CheckType, MinDestOp, attr.pos);
        ELSE
          ValueToOp(MinSourceVal, SourceType, CheckType, MinDestOp, attr.pos);
        END; (* IF *)
        IF CheckUpper THEN
          ValueToOp(MaxDestVal, DestType, CheckType, MaxDestOp, attr.pos);
        ELSE
          ValueToOp(MaxSourceVal, SourceType, CheckType, MaxDestOp, attr.pos);
        END; (* IF *)
         
        AdjustMode(SourceType, CheckType, attr.op, attr.op);
        Check(
          CheckMode, CheckMode, CheckMode, CheckLower, CheckUpper,
          attr.op, MinDestOp, MaxDestOp, attr.op);
           
      END; (* IF *)
       
    END; (* IF *)
  END RuntimeRangeCheck;
 
(* -------------------------------------------------------------------------
   RangeCheckHandler.IsInSetBaseRange(elem, SetType)
   -------------------------------------------------------------------------
   Returns TRUE if 'elem' is in the range of the base type of 'SetType'.
   ------------------------------------------------------------------------- *)

  PROCEDURE IsInSetBaseRange ( VAR elem : Attributes; SetType : Type ) : BOOLEAN;
   
  (* -----------------------------------------------------------------------
     IsInSetBaseRange.IsInBitsetRange(elem)
     -----------------------------------------------------------------------
     Checks whether 'elem' is within the range of BITSET.
     ----------------------------------------------------------------------- *)

    PROCEDURE IsInBitsetRange ( VAR elem : Attributes ) : BOOLEAN;
    VAR
      bool1, bool2               : Value;
      success1, success2         : BOOLEAN;
      MinBitsetVal, MaxBitsetVal : Value;
      MinBitsetOp, MaxBitsetOp   : DataOperand;
      MinElemVal, MaxElemVal     : Value;
      CheckLwbVal, CheckUpbVal   : Value;
      CheckLwb, CheckUpb         : BOOLEAN;
      CheckMode                  : Mode;
    BEGIN (* IsInBitsetRange *)
      (* assert: Compatible (elem.type,TypeCARDINAL); *)
      IF elem.kind = IsConstant THEN
        calc2(CalcGreaterOrEq, elem.val, ZeroValue, bool1, success1);
        IF success1 THEN
          IF ConvToBool(bool1) THEN
            calc2(CalcLessOrEq, elem.val, MaxBitSetValue, bool2, success2);
            IF success2 THEN
              IF ConvToBool(bool2) THEN
                RETURN TRUE;
              ELSE
                ERROR("constant out of bitset range", elem.pos);
                RETURN FALSE;
              END; (* IF *)
            ELSE
              CompilerError("assertion violation");
            END; (* IF *)
          ELSE
            ERROR("constant out of bitset range", elem.pos);
            RETURN FALSE;
          END; (* IF *)
        ELSE
          CompilerError("assertion violation");
        END; (* IF *)
      ELSIF RangeCheckOption THEN
        GetRange(elem.type, MinElemVal, MaxElemVal);
        GetRange(TypeBITSET, MinBitsetVal, MaxBitsetVal);
        calc2(CalcLess, MinElemVal, MinBitsetVal, CheckLwbVal, success1);
        calc2(CalcGreater, MaxElemVal, MaxBitsetVal, CheckUpbVal, success2);
        CheckLwb := ConvToBool(CheckLwbVal);
        CheckUpb := ConvToBool(CheckUpbVal);
        IF CheckLwb OR CheckUpb THEN
          CheckMode := ModeOf(elem.type);
          ValueToOp(MinBitsetVal, BitsetBaseType, elem.type, MinBitsetOp, elem.pos);
          ValueToOp(MaxBitsetVal, BitsetBaseType, elem.type, MaxBitsetOp, elem.pos);
          Check(
            CheckMode, CheckMode, CheckMode, CheckLwb, CheckUpb,
            elem.op, MinBitsetOp, MaxBitsetOp, elem.op);
        END; (* IF *)
      END; (* IF *)
      RETURN TRUE;
    END IsInBitsetRange;
 
  BEGIN (* IsInSetBaseRange *)
    (* assert: IsExpression(elem); *)
    IF (elem.kind = IsError) OR (SetType^.class = ClassERROR) THEN
      RETURN FALSE;
    ELSIF SetType^.class = ClassBITSET THEN
      RETURN IsInBitsetRange(elem);
    ELSE 
      IF elem.kind = IsConstant THEN
        RETURN ConstantIsInRange(SetType, elem.type, elem.val, elem.pos);
      ELSIF RangeCheckOption THEN
        RuntimeRangeCheck(
          SetType^.BaseTypeOfSetType, CheckLowerBound, CheckUpperBound, elem);
        AdjustMode(elem.type, SetType^.BaseTypeOfSetType, elem.op, elem.op);
        RETURN TRUE;
      ELSE
        RETURN TRUE;
      END; (* IF *)
    END; (* IF *)
  END IsInSetBaseRange;
   
END RangeCheckHandler;
     
(******************************************************************************)
(* Procedures for type transfers.                                             *)
(******************************************************************************)

MODULE TypeTransfers;

  IMPORT Attributes, AttrKind, RangeCheckOption,
         CheckUpperBound, CheckLowerBound, IsAddressable,
         OneValue, FalseValue, OneCharValue, MaxCharValueAsCardinal;
   
  (* other local modules *)
  FROM ModeHandler     IMPORT ModeOf, AdjustMode;
  FROM SupportIntermediateCodeGeneration IMPORT ConstToOp, UseObject;
  FROM RangeCheckHandler IMPORT RuntimeRangeCheck, ConstantIsInRange;

  (* other compilation units *)
  FROM SuErrors IMPORT SourcePosition, ERROR;
  FROM SuValues IMPORT Value, CalcOperator, ZeroValue, TrueValue,
                       MinCharValue, calc2, ConvToBool,
                       ConvertToValue, StringLength, OrdOfValue;
  FROM DfScopes IMPORT TypeERROR,
                       TypeLONGINT, TypeSHORTINT, TypeSHORTCARD;
  FROM DfTable  IMPORT Type, TypeClass;
  FROM CgMobil  IMPORT Content, DataTempo;
  IMPORT CgMobil;

  EXPORT TypeTransfer;

(* -------------------------------------------------------------------------
   TypeTransfers.TypeTransfer(SourceAttr, TargetType, result, pos, convert)
   -------------------------------------------------------------------------
   Converts or type-transfers 'SourceAttr' into 'result' of 'TargetType'.
   ------------------------------------------------------------------------- *)

  PROCEDURE TypeTransfer
    ( SourceAttr : Attributes;
      TargetType : Type;
      VAR result : Attributes;
      pos        : SourcePosition;
      convert    : BOOLEAN );
  VAR
    SizeOfSource : LONGINT;
    bool         : Value;
    success      : BOOLEAN;
    buff         : ARRAY [0..1] OF CHAR;
    tmpTempo     : DataTempo;
    
    PROCEDURE SizeError;
    BEGIN
      ERROR(
        "argument and destination of type transfer have different sizes", pos);
    END SizeError;

    PROCEDURE ImplementationError;
    BEGIN
      IF convert THEN
        ERROR("type conversion not implemented", pos);
      ELSE
        ERROR("type transfer not implemented", pos);
      END; (* IF *)
    END ImplementationError;
    
    PROCEDURE SimpleConstTransfer (optype : Type);
    BEGIN
      result.type := TargetType;
      result.kind := IsDynExpression;
      ConstToOp(SourceAttr, optype);
      result.op := SourceAttr.op;
    END SimpleConstTransfer;
    
    PROCEDURE AdjustedConstTransfer (optype : Type);
    BEGIN
      result.type := TargetType;
      result.kind := IsDynExpression;
      ConstToOp(SourceAttr, optype);
      AdjustMode(optype, result.type, SourceAttr.op, result.op);
    END AdjustedConstTransfer;

  BEGIN (* TypeTransfer *)
    IF (TargetType = TypeERROR) OR (SourceAttr.type = TypeERROR) THEN
      RETURN;
    END; (* IF *)

    IF SourceAttr.type^.class = ClassSTRING THEN
      SizeOfSource := StringLength(SourceAttr.val);
    ELSE
      SizeOfSource := SourceAttr.type^.size;
    END; (* IF *)

    IF SourceAttr.type^.class = SubrangeType THEN 
      SourceAttr.type := SourceAttr.type^.BaseTypeOfSubrangeType;
    END; (* IF *)
    IF TargetType^.class = SubrangeType THEN 
      TargetType := TargetType^.BaseTypeOfSubrangeType;
    END; (* IF *)
       
    IF SourceAttr.kind = IsConstant THEN 
    
      CASE TargetType^.class OF
       
        ClassBOOLEAN :

          CASE SourceAttr.type^.class OF
          
            ClassBOOLEAN :
              result := SourceAttr;
          
          | ClassCHAR :
              calc2(CalcLessOrEq, SourceAttr.val, OneCharValue, bool, success);
              IF ConvToBool(bool) THEN
                calc2(CalcGreaterOrEq, SourceAttr.val, MinCharValue, bool, success);
                IF ConvToBool(bool) THEN
                  calc2(CalcEq, SourceAttr.val, OneCharValue, bool, success);
                  IF ConvToBool(bool) THEN
                    result.val := TrueValue;
                  ELSE
                    result.val := FalseValue;
                  END; (* IF *)
                  result.type := TargetType;
                  result.kind := IsConstant;
                ELSE
                  ERROR("non-negative ordinal expected", SourceAttr.pos);
                END; (* IF *)
              ELSE
                ERROR("ordinal exceeds range of destination type",
                      SourceAttr.pos);
              END; (* IF *)
             
          | ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
            ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
            ClassSIorLI, ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC,
            EnumerationType :
          
              calc2(CalcLessOrEq, SourceAttr.val, OneValue, bool, success);
              IF ConvToBool(bool) THEN
                calc2(CalcGreaterOrEq, SourceAttr.val, ZeroValue, bool, success);
                IF ConvToBool(bool) THEN
                  calc2(CalcEq, SourceAttr.val, OneValue, bool, success);
                  IF ConvToBool(bool) THEN
                    result.val := TrueValue;
                  ELSE
                    result.val := FalseValue;
                  END; (* IF *)
                  result.type := TargetType;
                  result.kind := IsConstant;
                ELSE
                  ERROR("non-negative ordinal expected", SourceAttr.pos);
                END; (* IF *)
              ELSE
                ERROR("ordinal exceeds range of destination type",
                      SourceAttr.pos);
              END; (* IF *)
             
          | ClassREAL, ClassLONGREAL, ClassSRorLR, ClassBITSET, ClassPROC,
            ClassWORD, ClassADDRESS, ClassNIL, ClassSTRING, ClassOPAQUE,
            SetType, PointerType, ProcedureType :

              IF (NOT convert) AND (TargetType^.size # SizeOfSource) THEN
                SizeError;
              ELSE
                ImplementationError;
              END; (* IF *)
                
          ELSE
            ImplementationError;
          END; (* CASE *)
             
      | ClassCHAR : 
       
          CASE SourceAttr.type^.class OF
          
            ClassBOOLEAN :
              IF ConvToBool(SourceAttr.val) THEN
                result.val := OneCharValue;
              ELSE
                result.val := MinCharValue;
              END; (* IF *)
              result.type := TargetType;
              result.kind := IsConstant;
              
          | ClassCHAR :
              result := SourceAttr;

          | ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
            ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
            ClassSIorLI, ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC,
            EnumerationType :
          
              calc2(CalcLessOrEq, SourceAttr.val, MaxCharValueAsCardinal,
                    bool, success);
              IF ConvToBool(bool) THEN
                calc2(CalcGreaterOrEq, SourceAttr.val, ZeroValue, bool, success);
                IF ConvToBool(bool) THEN
                  buff[0] := VAL(CHAR, OrdOfValue(SourceAttr.val));
                  buff[1] := CHR(0);
                  ConvertToValue(GetChar, buff, 0, 0, result.val, success);
                  result.type := TargetType;
                  result.kind := IsConstant;
                ELSE
                  ERROR("non-negative ordinal expected", SourceAttr.pos);
                END; (* IF *)
              ELSE
                ERROR("ordinal exceeds range of destination type",
                      SourceAttr.pos);
              END; (* IF *)
             
          | ClassREAL, ClassLONGREAL, ClassSRorLR, ClassBITSET, ClassPROC,
            ClassWORD, ClassADDRESS, ClassNIL, ClassSTRING, ClassOPAQUE,
            SetType, PointerType, ProcedureType :

              IF (NOT convert) AND (TargetType^.size # SizeOfSource) THEN
                SizeError;
              ELSE
                ImplementationError;
              END; (* IF *)
                
          ELSE
            ImplementationError;
          END; (* CASE *)
             
      | ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
        ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64 :

          CASE SourceAttr.type^.class OF
          
            ClassBOOLEAN, ClassCHAR :
              AdjustedConstTransfer(SourceAttr.type);

          | ClassSHORTCARD, ClassLONGCARD, ClassCARD64,
            ClassSHORTINT, ClassLONGINT, ClassINT64,
            ClassSIorLI, ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC,
            EnumerationType :
          
              IF ConstantIsInRange(TargetType, SourceAttr.type,
                                   SourceAttr.val, SourceAttr.pos)
              THEN
                SimpleConstTransfer(TargetType);
              ELSE
                ERROR("ordinal number exceeds range of destination type",
                      SourceAttr.pos);
              END; (* IF *)

          | ClassREAL, ClassLONGREAL, ClassSRorLR, ClassBITSET, ClassPROC,
            ClassWORD, ClassADDRESS, ClassNIL, ClassSTRING, ClassOPAQUE,
            SetType, PointerType, ProcedureType :

              IF convert THEN
                ImplementationError;
              ELSE
                IF TargetType^.size # SizeOfSource THEN
                  SizeError;
                ELSE
                  AdjustedConstTransfer(SourceAttr.type);
                END; (* IF *)
              END; (* IF *)
                
          ELSE
            ImplementationError;
          END; (* CASE *)
             
      | EnumerationType :
       
          CASE SourceAttr.type^.class OF
          
            ClassBOOLEAN, ClassCHAR :
              AdjustedConstTransfer(SourceAttr.type);

          | ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
            ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
            ClassSIorLI, ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC,
            EnumerationType :
          
              calc2(CalcGreaterOrEq, SourceAttr.val, ZeroValue, bool, success);
              IF ConvToBool(bool) THEN
                calc2(CalcLessOrEq, SourceAttr.val, TargetType^.MaxVal, bool,
                      success);
                IF ConvToBool(bool) THEN
                  result.type := TargetType;
                  result.kind := IsConstant;
                  result.val  := SourceAttr.val;
                ELSE
                  SizeError;
                END; (* IF *)
              ELSE
                ERROR("non-negative ordinal expected", SourceAttr.pos);
              END; (* IF *)
             
          | ClassREAL, ClassLONGREAL, ClassSRorLR, ClassBITSET, ClassPROC,
            ClassWORD, ClassADDRESS, ClassNIL, ClassSTRING, ClassOPAQUE,
            SetType, PointerType, ProcedureType :

              IF convert THEN
                ImplementationError;
              ELSE
                IF TargetType^.size # SizeOfSource THEN
                  SizeError;
                ELSE
                  AdjustedConstTransfer(SourceAttr.type);
                END; (* IF *)
              END; (* IF *)
                
          ELSE
            ImplementationError;
          END; (* CASE *)
             
      | ClassREAL, ClassLONGREAL,
        ClassBITSET, ClassPROC, ClassWORD, ClassADDRESS, ClassOPAQUE,
        SetType, PointerType, ProcedureType :

          CASE SourceAttr.type^.class OF
          
            ClassBOOLEAN, ClassCHAR,
            ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
            ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
            ClassREAL, ClassLONGREAL, ClassSRorLR,
            ClassBITSET, ClassPROC, ClassWORD, ClassADDRESS, ClassNIL,
            ClassOPAQUE, EnumerationType, SetType, PointerType, ProcedureType :

              IF convert THEN
                ImplementationError;
              ELSE
                IF TargetType^.size = SizeOfSource THEN
                  AdjustedConstTransfer(SourceAttr.type);
                ELSIF (TargetType^.class = ClassLONGREAL) AND
                      ((SourceAttr.type^.class = ClassREAL) OR
                       (SourceAttr.type^.class = ClassSRorLR)) THEN
                  SimpleConstTransfer(TargetType);
                ELSE
                  SizeError;
                END; (* IF *)
              END; (* IF *)
            
          | ClassSIorLI, ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC :
            
              IF convert THEN
                ImplementationError;
              ELSE
                IF TargetType^.size = TypeLONGINT^.size THEN
                  AdjustedConstTransfer(TypeLONGINT);
                ELSIF (TargetType^.size = TypeSHORTINT^.size) AND
                      ((SourceAttr.type^.class = ClassSIorLI) OR  
                       (SourceAttr.type^.class = ClassSIorSCorLIorLC)) THEN
                  AdjustedConstTransfer(TypeSHORTINT);
                ELSIF (TargetType^.size = TypeSHORTCARD^.size) AND
                      ((SourceAttr.type^.class = ClassSCorLIorLC) OR  
                       (SourceAttr.type^.class = ClassSIorSCorLIorLC)) THEN
                  AdjustedConstTransfer(TypeSHORTCARD);
                ELSE
                  SizeError;
                END; (* IF *)
              END; (* IF *)
            
          ELSE
            ImplementationError;
          END; (* CASE *)
             
      | ArrayType, RecordType :
          IF convert THEN
            ERROR("type conversion not implemented", pos);
          ELSE
            IF SourceAttr.type^.class = ClassSTRING THEN
              IF TargetType^.size # SizeOfSource THEN
                SizeError;
              ELSE
                SimpleConstTransfer(SourceAttr.type);
              END; (* IF *)
            ELSE
              ERROR("type transfer not implemented for non-variables", pos);
            END; (* IF *)
          END; (* IF *)

      ELSE (* CASE TargetType^.class *)
        ImplementationError;
      END; (* CASE *)

    ELSE (* NOT SourceAttr.kind = IsConstant *)

      CASE TargetType^.class OF
       
        ClassBOOLEAN, ClassCHAR,
        ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
        ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
        ClassREAL, ClassLONGREAL,
        ClassBITSET, ClassPROC, ClassWORD, ClassADDRESS, ClassOPAQUE,
        EnumerationType, SetType, PointerType, ProcedureType :

          CASE SourceAttr.type^.class OF
          
            ClassBOOLEAN, ClassCHAR,
            ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
            ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
            ClassREAL, ClassLONGREAL,
            ClassBITSET, ClassPROC, ClassWORD, ClassADDRESS, ClassOPAQUE,
            EnumerationType, SetType, PointerType, ProcedureType :

              IF (NOT convert) AND (TargetType^.size # SizeOfSource) THEN
                SizeError;
                RETURN;
              END; (* IF *)
              IF (NOT convert) AND IsAddressable(SourceAttr) THEN
                result.type := TargetType;
                result.kind := IsDynExpression;
                CgMobil.Content(ModeOf(result.type), SourceAttr.op, result.op);
              ELSIF (NOT convert)
                    AND ((SourceAttr.type^.class = ClassREAL)
                         OR (SourceAttr.type^.class = ClassLONGREAL)
                         OR (TargetType^.class = ClassREAL)
                         OR (TargetType^.class = ClassLONGREAL))
                    AND (ModeOf(SourceAttr.type) # ModeOf(TargetType)) THEN
                UseObject(SourceAttr);
                result.type := TargetType;
                result.kind := IsDynExpression;
                CgMobil.DeclareDataTempo(ModeOf(SourceAttr.type), tmpTempo);
                CgMobil.AssignDataTempo(
                  ModeOf(SourceAttr.type), tmpTempo, SourceAttr.op);
                CgMobil.UseDataTempo(ModeOf(result.type), tmpTempo, result.op);
              ELSE
                UseObject(SourceAttr);
                result.type := TargetType;
                result.kind := IsDynExpression;
                IF convert AND RangeCheckOption THEN
                  RuntimeRangeCheck(
                    TargetType, CheckLowerBound, CheckUpperBound, SourceAttr);
                END; (* IF *)
                AdjustMode(SourceAttr.type, result.type,
                           SourceAttr.op, result.op);
              END; (* IF *)

          | ArrayType, RecordType :

              IF convert THEN
                ImplementationError;
              ELSE
                IF TargetType^.size # SizeOfSource THEN
                  SizeError;
                ELSE
                  result.type := TargetType;
                  result.kind := IsDynExpression;
                  Content(ModeOf(result.type), SourceAttr.op, result.op);
                END; (* IF *)
              END; (* IF *)
          
          ELSE
            ImplementationError;
          END; (* CASE *)

      | ArrayType, RecordType :
          IF convert THEN
            ImplementationError;
          ELSE
            IF TargetType^.size # SizeOfSource THEN
              SizeError;
            ELSIF SourceAttr.kind = IsVariableObj THEN
              result := SourceAttr;
              result.type := TargetType;
            ELSE
              ERROR("type transfer not implemented for non-variables", pos);
            END; (* IF *)
          END; (* IF *)

      | ClassERROR :
       
      ELSE (* CASE *)
        ImplementationError;
      END; (* CASE *)

    END; (* IF *)
  END TypeTransfer;

END TypeTransfers;


(* -------------------------------------------------------------------------
   TrBase.MaxArgForPOW(proc, argType)
   -------------------------------------------------------------------------
   Returns the maximum valid argument that may be passed to pervasive
   procedures POW2 or POW10 denoted by 'proc' for argument type 'argType'.
   ------------------------------------------------------------------------- *)

PROCEDURE MaxArgForPOW
   ( proc    : StandardProcedure;
     argType : Type ) : LONGCARD;
VAR
  baseType : Type;
BEGIN (* MaxArgForPOW *)
  IF argType^.class = SubrangeType THEN
    baseType := argType^.BaseTypeOfSubrangeType;
  ELSE
    baseType := argType;
  END; (* IF *)

  IF proc = ProcPOW2 THEN
    IF (baseType^.class = ClassSHORTCARD)
       OR ((argType^.class = SubrangeType) AND (argType^.size <= 2)) THEN
      RETURN 15;
    ELSIF (baseType^.class = ClassCARD32)
          OR ((argType^.class = SubrangeType) AND (argType^.size = 4)) THEN
      RETURN 31;
    ELSE
      RETURN 63;
    END; (* IF *)
  ELSE (* ProcPOW10 *)
    IF (baseType^.class = ClassSHORTCARD)
       OR ((argType^.class = SubrangeType) AND (argType^.size <= 2)) THEN
      RETURN 4;
    ELSIF (baseType^.class = SubrangeType) AND (argType^.size = 4)
          OR (baseType^.class = ClassCARD32) THEN
      RETURN 9;
    ELSE
      RETURN 19;
    END; (* IF *)
  END; (* IF *)
END MaxArgForPOW;

(* -------------------------------------------------------------------------
   TrBase.EvalConstBitOp(proc, argType, valOp1, valOp2, res)
   -------------------------------------------------------------------------
   Evaluates invocations of BWAND, BWOR, and BWNOT in constant expressions
   for operands 'valOp1' and 'valOp2' (unused for BWNOT) of type 'argType'.
   Passes the result back in 'res'.
   ------------------------------------------------------------------------- *)

PROCEDURE EvalConstBitOp
   ( proc    : StandardProcedure;
     argType : Type;
     valOp1  : Value;
     valOp2  : Value;
     VAR res : Value );
TYPE
  (* little endian *)
  Word64LE = RECORD low, high : CARDINAL END;
VAR
  c64a, c64b : CARD64.CARD64T;
  b8a, b8b   : SYSTEM.BYTE;
  w16a, w16b : SHORTCARD;
  w64a, w64b : CARDINAL64;
  w64Rec     : Word64LE;
  bits       : CARDINAL;
BEGIN
  bits := argType^.size * 8;
  ValueToBits64(valOp1, c64a);
  IF proc # ProcBWNOT THEN
    ValueToBits64(valOp2, c64b);
  ELSE
    c64b.lowBits  := 0;
    c64b.highBits := 0;
  END; (* IF *)
  CASE bits OF
  | 8 :
      b8a := SYSTEM.CAST(SYSTEM.BYTE, CHR(c64a.lowBits MOD 256));
      b8b := SYSTEM.CAST(SYSTEM.BYTE, CHR(c64b.lowBits MOD 256));
      IF proc = ProcBWAND THEN
        b8a := BitOp.BwAnd8(b8a, b8b);
      ELSIF proc = ProcBWOR THEN
        b8a := BitOp.BwOr8(b8a, b8b);
      ELSE
        b8a := BitOp.BwNot8(b8a);
      END; (* IF *)
      c64a.lowBits  := ORD(SYSTEM.CAST(CHAR, b8a));
      c64a.highBits := 0;
  | 16 :
      w16a := VAL(SHORTCARD, c64a.lowBits MOD 65536);
      w16b := VAL(SHORTCARD, c64b.lowBits MOD 65536);
      IF proc = ProcBWAND THEN
        w16a := BitOp.BwAnd16(w16a, w16b);
      ELSIF proc = ProcBWOR THEN
        w16a := BitOp.BwOr16(w16a, w16b);
      ELSE
        w16a := BitOp.BwNot16(w16a);
      END; (* IF *)
      c64a.lowBits  := w16a;
      c64a.highBits := 0;
  | 32 :
      IF proc = ProcBWAND THEN
        c64a.lowBits := BitOp.BwAnd32(c64a.lowBits, c64b.lowBits);
      ELSIF proc = ProcBWOR THEN
        c64a.lowBits := BitOp.BwOr32(c64a.lowBits, c64b.lowBits);
      ELSE
        c64a.lowBits := BitOp.BwNot32(c64a.lowBits);
      END; (* IF *)
      c64a.highBits := 0;
  | 64 :
      w64Rec.low  := c64a.lowBits;
      w64Rec.high := c64a.highBits;
      w64a := SYSTEM.CAST(CARDINAL64, w64Rec);
      w64Rec.low  := c64b.lowBits;
      w64Rec.high := c64b.highBits;
      w64b := SYSTEM.CAST(CARDINAL64, w64Rec);
      IF proc = ProcBWAND THEN
        w64a := BitOp.BwAnd64(w64a, w64b);
      ELSIF proc = ProcBWOR THEN
        w64a := BitOp.BwOr64(w64a, w64b);
      ELSE
        w64a := BitOp.BwNot64(w64a);
      END; (* IF *)
      w64Rec := SYSTEM.CAST(Word64LE, w64a);
      c64a.lowBits  := w64Rec.low;
      c64a.highBits := w64Rec.high;
  END; (* CASE *)
  Bits64ToValue(argType, c64a, res);
END EvalConstBitOp;

(* -------------------------------------------------------------------------
   TrBase.EvalConstBitShift(proc, argType, valOp, shift, res)
   -------------------------------------------------------------------------
   Evaluates invocations of SHL, SHR, and ASHR in constant expressions for
   operands 'valOp' of type 'argType' and shift factor 'shift'.
   Passes the result back in 'res'.
   ------------------------------------------------------------------------- *)

PROCEDURE EvalConstBitShift
   ( proc    : StandardProcedure;
     argType : Type;
     valOp   : Value;
     shift   : CARDINAL;
     VAR res : Value );
TYPE
  (* little endian *)
  Word64LE = RECORD low, high : CARDINAL END;
VAR
  c64    : CARD64.CARD64T;
  b8     : SYSTEM.BYTE;
  w16    : SHORTCARD;
  w64    : CARDINAL64;
  w64Rec : Word64LE;
  bits   : CARDINAL;
BEGIN
  bits := argType^.size * 8;
  ValueToBits64(valOp, c64);
  CASE bits OF
  | 8 :
      b8 := SYSTEM.CAST(SYSTEM.BYTE, CHR(c64.lowBits MOD 256));
      IF proc = ProcSHL THEN
        b8 := BitShift.Shl8(b8, shift);
      ELSIF proc = ProcSHR THEN
        b8 := BitShift.Shr8(b8, shift);
      ELSE
        b8 := BitShift.AShr8(b8, shift);
      END; (* IF *)
      c64.lowBits  := ORD(SYSTEM.CAST(CHAR, b8));
      c64.highBits := 0;
  | 16 :
      w16 := VAL(SHORTCARD, c64.lowBits MOD 65536);
      IF proc = ProcSHL THEN
        w16 := BitShift.Shl16(w16, shift);
      ELSIF proc = ProcSHR THEN
        w16 := BitShift.Shr16(w16, shift);
      ELSE
        w16 := BitShift.AShr16(w16, shift);
      END; (* IF *)
      c64.lowBits  := w16;
      c64.highBits := 0;
  | 32 :
      IF proc = ProcSHL THEN
        c64.lowBits := BitShift.Shl32(c64.lowBits, shift);
      ELSIF proc = ProcSHR THEN
        c64.lowBits := BitShift.Shr32(c64.lowBits, shift);
      ELSE
        c64.lowBits := BitShift.AShr32(c64.lowBits, shift);
      END; (* IF *)
      c64.highBits := 0;
  | 64 :
      w64Rec.low  := c64.lowBits;
      w64Rec.high := c64.highBits;
      w64 := SYSTEM.CAST(CARDINAL64, w64Rec);
      IF proc = ProcSHL THEN
        w64 := BitShift.Shl64(w64, shift);
      ELSIF proc = ProcSHR THEN
        w64 := BitShift.Shr64(w64, shift);
      ELSE
        w64 := BitShift.AShr64(w64, shift);
      END; (* IF *)
      w64Rec := SYSTEM.CAST(Word64LE, w64);
      c64.lowBits  := w64Rec.low;
      c64.highBits := w64Rec.high;
  END; (* CASE *)
  Bits64ToValue(argType, c64, res);
END EvalConstBitShift;


(* -------------------------------------------------------------------------
   TrBase.ValueToBits64(proc, bits)
   -------------------------------------------------------------------------
   Converts an instance of type Value for use by SHL, SHR and ASHR.
   ------------------------------------------------------------------------- *)

PROCEDURE ValueToBits64
   ( valOp    : Value;
     VAR bits : CARD64.CARD64T );
VAR
  i64 : INT64.INT64T;
BEGIN
  CASE valOp.class OF
  | BoolValue, CharValue :
      bits.lowBits  := OrdOfValue(valOp);
      bits.highBits := 0;
  | SetValue :
      bits.lowBits := SYSTEM.CAST(CARDINAL, ConvToSet(valOp));
      bits.highBits := 0;
  | IntegerValue, LongIntValue :
      ConvToInt64(valOp, i64);
      bits.lowBits  := i64.lowBits;
      bits.highBits := i64.highBits;
  ELSE
    ConvToCard64(valOp, bits);
  END; (* CASE *)
END ValueToBits64;


(* -------------------------------------------------------------------------
   TrBase.ValueToBits64(proc, bits)
   -------------------------------------------------------------------------
   Converts a CARD64T value to type Value for use by SHL, SHR and ASHR.
   ------------------------------------------------------------------------- *)

PROCEDURE Bits64ToValue
   ( argType : Type;
     bits    : CARD64.CARD64T;
     VAR res : Value );
VAR
  baseType : Type;
  w32      : CARDINAL;
  i64      : INT64.INT64T;
  buff     : ARRAY [0..1] OF CHAR;
  ok       : BOOLEAN;
BEGIN
  IF argType^.class = SubrangeType THEN
    baseType := argType^.BaseTypeOfSubrangeType;
  ELSE
    baseType := argType;
  END; (* IF *)
  CASE baseType^.class OF
  | ClassBOOLEAN :
      IF (bits.lowBits MOD 2) # 0 THEN res := TrueValue; ELSE res := ZeroValue; END;
  | ClassCHAR :
      buff[0] := VAL(CHAR, bits.lowBits MOD 256);
      buff[1] := CHR(0);
      ConvertToValue(GetChar, buff, 0, 0, res, ok);
  | ClassBITSET, SetType :
      w32        := bits.lowBits;
      res.class  := SetValue;
      res.SetVal := SYSTEM.CAST(BITSET, w32);
  | ClassSHORTINT :
      i64.lowBits := bits.lowBits MOD 65536;
      IF i64.lowBits >= 32768 THEN
        i64.lowBits := i64.lowBits + 0FFFF0000H;
        i64.highBits := -1;
      ELSE
        i64.highBits := 0;
      END; (* IF *)
      ConvertInt64ToValue(i64, res);
  | ClassINT32 :
      i64.lowBits := bits.lowBits;
      IF (i64.lowBits DIV 080000000H) # 0 THEN
        i64.highBits := -1;
      ELSE
        i64.highBits := 0;
      END; (* IF *)
      ConvertInt64ToValue(i64, res);
  | ClassLONGINT,
    ClassINT64 :
      i64.lowBits  := bits.lowBits;
      i64.highBits := bits.highBits;
      ConvertInt64ToValue(i64, res);
  ELSE
    ConvertCard64ToValue(bits, res);
  END; (* CASE *)
END Bits64ToValue;


(******************************************************************************)
(* Initialization of this module.                                             *)
(******************************************************************************)
 
PROCEDURE InitTrBase;
 
VAR 
  buffer : ARRAY [0..2] OF CHAR; 
  dummysuccess : BOOLEAN;
   
BEGIN (* InitTrBase *)

  calc1 (CalcNot,TrueValue,FalseValue,dummysuccess);
  buffer [0] := "0"; buffer [1] := "."; buffer [2] := "0";
  ConvertToValue (GetReal,buffer,0,2,RealZeroValue,dummysuccess);
  ConvertToValue (GetReal,buffer,0,2,LongRealZeroValue,dummysuccess);
  (*ConvertToValue (GetLongReal,buffer,0,2,LongRealZeroValue,dummysuccess);*)
   
  calc1 (CalcIncr,ZeroValue,OneValue,dummysuccess);
  calc1 (CalcIncr,OneValue,TwoValue,dummysuccess);
   
  buffer [0] := "2"; buffer [1] := "5"; buffer [2] := "5";
  ConvertToValue (GetDecimal,buffer,0,2,OrdMaxCharValue,dummysuccess);

  calc1 (CalcIncr,MinCharValue,OneCharValue,dummysuccess);
  ConvertShortCardToValue (OrdOfValue (MaxCharValue), MaxCharValueAsCardinal);
  
  InhibitConstFold            := FALSE;
  DemandConstFold             := FALSE;
  InConditionContext          := FALSE;
  OddCalledInConditionContext := FALSE;
  InNotContext                := FALSE;
  (*BL.trueLabel                := *)
  (*BL.falseLabel               := *)
  BL.trueLabelFollows         := TRUE;
   
  RangeCheckOption := SuBase.SubrangeCheckOption IN SuBase.CurOptions;
  IndexCheckOption := SuBase.IndexCheckOption    IN SuBase.CurOptions;
  StringOption     := TRUE;
   
  InitAttr.pos  := UndefSourcePos;
  InitAttr.type := TypeERROR;
  InitAttr.kind := IsError;

  ModeHandler.InitModeHandler;
   
  BitsetBaseType := TypeSHORTCARD;
		    (* should be declared in a more central compiler module.  *)

  (* Note: modification of the following assignment causes modifications of   *)
  (* the implementations of parameter passing (TrParam) and of the standard   *)
  (* procedure SIZE (TrStProc).                                               *)
  OpenArrayIndexType := TypeLONGCARD;
  OpenArrayIndexMode := ModeOf (OpenArrayIndexType);
   
END InitTrBase;
 
(*----------------------------------------------------------------------------*)
 
END TrBase.
