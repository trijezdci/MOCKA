	.comm INT64_s, 536
	.text
	.stabs "/mnt/mocka32/ver2610/lib64/",100,0,0,.LBB0
	.stabs "INT64.mod",100,0,0,.LBB0
.LBB0:
	.stabs "BOOLEAN:t1=eTRUE:1,FALSE:0,;",0x80,0,0,0
	.stabs "CHAR:t2=r2;0;255;",0x80,0,0,0
	.stabs "SHORTCARD:t3=r3;0;65535;",0x80,0,0,0
	.stabs "LONGCARD:t4=r4;0;-1;",0x80,0,0,0
	.stabs "CARDINAL:t5=r5;0;-1;",0x80,0,0,0
	.stabs "SHORTINT:t6=r6;-32768;32767;",0x80,0,0,0
	.stabs "LONGINT:t7=r7;-2147483648;2147483647;",0x80,0,0,0
	.stabs "INTEGER:t8=r8;-2147483648;2147483647;",0x80,0,0,0
	.stabs "REAL:t9=r8;4;0;",0x80,0,0,0
	.stabs "LONGREAL:t10=r8;8;0;",0x80,0,0,0
	.stabs "BITSET:t11=r4;0;-1",0x80,0,0,0
	.stabs "WORD:t13=r13;0;255;",0x80,0,0,0
	.stabs "BYTE:t14=r2;0;255",0x80,0,0,0
	.stabs "VOID:t16=16",0x80,0,0,0
	.stabs "ADDRESS:t15=*16",0x80,0,0,0
	.stabs "PROC:t12=*f16;",0x80,0,0,0
	.stabs "CARDINAL64:t17=r17;0;01777777777777777777777;",0x80,0,0,0
	.stabs "INTEGER64:t18=r18;01000000000000000000000;0777777777777777777777;",0x80,0,0,0
	.globl	NumStatus_identString
	.globl	CARD64_Shr
	.globl	CARD64_Shl
	.globl	CARD64_Log10
	.globl	CARD64_Pow10
	.globl	CARD64_Log2
	.globl	CARD64_Pow2
	.globl	CARD64_Mod
	.globl	CARD64_Div
	.globl	CARD64_Mul
	.globl	CARD64_Sub
	.globl	CARD64_Dec
	.globl	CARD64_Add
	.globl	CARD64_Inc
	.globl	CARD64_digitCount
	.globl	CARD64_lteq
	.globl	CARD64_lt
	.globl	CARD64_gteq
	.globl	CARD64_gt
	.globl	CARD64_neq
	.globl	CARD64_eq
	.globl	CARD64_odd
	.globl	CARD64_isMax
	.globl	CARD64_isOne
	.globl	CARD64_isZero
	.globl	CARD64_ToString
	.globl	CARD64_ToLongCard
	.globl	CARD64_ToCard
	.globl	CARD64_FromString
	.globl	CARD64_FromLongCard
	.globl	CARD64_FromCard
	.globl	CARD64_SetMax
	.globl	CARD64_SetOne
	.globl	CARD64_SetZero
	.globl	INT64
	.globl	INT64_InitPow2Table
	.globl	INT64_AssignMinIntStr
	.globl	INT64_prodUnderflowsLI
	.globl	INT64_prodOverflowsLI
	.globl	INT64_prodOverflowsLC
	.globl	INT64_diffUnderflowsLI
	.globl	INT64_diffOverflowsLI
	.globl	INT64_diffBorrowsLC
	.globl	INT64_sumUnderflowsLI
	.globl	INT64_sumOverflowsLI
	.globl	INT64_sumOverflowsLC
	.globl	INT64_TwosComplement
	.globl	INT64_AbsToCard64
	.globl	INT64_AShr
	.globl	INT64_Shl
	.globl	INT64_Mod
	.globl	INT64_Div
	.globl	INT64_Mul
	.globl	INT64_Sub
	.globl	INT64_Dec
	.globl	INT64_Add
	.globl	INT64_Inc
	.globl	INT64_Neg
	.globl	INT64_Abs
	.globl	INT64_lteq
	.globl	INT64_lt
	.globl	INT64_gteq
	.globl	INT64_gt
	.globl	INT64_neq
	.globl	INT64_eq
	.globl	INT64_odd
	.globl	INT64_isMax
	.globl	INT64_isMin
	.globl	INT64_isOne
	.globl	INT64_isZero
	.globl	INT64_ToString
	.globl	INT64_ToLongInt
	.globl	INT64_ToInt
	.globl	INT64_ToCard64
	.globl	INT64_ToLongCard
	.globl	INT64_ToCard
	.globl	INT64_FromLongInt
	.globl	INT64_FromInt
	.globl	INT64_FromCard64
	.globl	INT64_FromLongCard
	.globl	INT64_FromCard
	.globl	INT64_SetMax
	.globl	INT64_SetMin
	.globl	INT64_SetOne
	.globl	INT64_SetZero
	.stabs "INT64_InitPow2Table:F16",36,0,0,INT64_InitPow2Table
	.align 4
INT64_InitPow2Table:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,1279,.LN1-INT64_InitPow2Table		# line 1279, column 1
.LBB1:
.LN2:
	.stabn  68,0,1280,.LN2-INT64_InitPow2Table		# line 1280, column 24
	movl	$0,INT64_s + 24 
.LN3:
	.stabn  68,0,1281,.LN3-INT64_InitPow2Table		# line 1281, column 23
	movl	$1,INT64_s + 28 
.LN4:
	.stabn  68,0,1283,.LN4-INT64_InitPow2Table		# line 1283, column 3
	movl	$1,-8(%ebp) 
.Lab2:
.LN5:
	.stabn  68,0,1284,.LN5-INT64_InitPow2Table		# line 1284, column 30
	movl	-8(%ebp),%eax
	movl	$0,INT64_s + 24(,%eax,8) 
.LN6:
	.stabn  68,0,1285,.LN6-INT64_InitPow2Table		# line 1285, column 29
	movl	-8(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	INT64_s + 20(,%eax,8),%eax
	addl	%eax, %eax 
	movl	%eax,INT64_s + 28(,%ebx,8) 
.LN7:
	.stabn  68,0,1283,.LN7-INT64_InitPow2Table		# line 1283, column 3
	cmpl	$31,-8(%ebp)
	jae	.Lab3
	incl	-8(%ebp) 
	jmp	.Lab2
.Lab3:
.LN8:
	.stabn  68,0,1288,.LN8-INT64_InitPow2Table		# line 1288, column 25
	movl	$1,INT64_s + 280 
.LN9:
	.stabn  68,0,1289,.LN9-INT64_InitPow2Table		# line 1289, column 24
	movl	$0,INT64_s + 284 
.LN10:
	.stabn  68,0,1291,.LN10-INT64_InitPow2Table		# line 1291, column 3
	movl	$33,-8(%ebp) 
.Lab4:
.LN11:
	.stabn  68,0,1292,.LN11-INT64_InitPow2Table		# line 1292, column 30
	movl	-8(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	INT64_s + 16(,%eax,8),%eax
	addl	%eax, %eax 
	movl	%eax,INT64_s + 24(,%ebx,8) 
.LN12:
	.stabn  68,0,1293,.LN12-INT64_InitPow2Table		# line 1293, column 29
	movl	-8(%ebp),%eax
	movl	$0,INT64_s + 28(,%eax,8) 
.LN13:
	.stabn  68,0,1291,.LN13-INT64_InitPow2Table		# line 1291, column 3
	cmpl	$63,-8(%ebp)
	jae	.Lab5
	incl	-8(%ebp) 
	jmp	.Lab4
.Lab5:
.LN14:
	.stabn  68,0,1292,.LN14-INT64_InitPow2Table		# line 1292, column 0
.LBE1:
	leave
	ret
	.Lab1 = 8
	.stabs "index:4",128,0,4,-8
	.stabn 192,0,0,.LBB1-INT64_InitPow2Table
	.stabn 224,0,0,.LBE1-INT64_InitPow2Table
	.stabs "INT64_AssignMinIntStr:F16",36,0,0,INT64_AssignMinIntStr
	.align 4
INT64_AssignMinIntStr:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab6, %esp
.LN15:
	.stabn  68,0,1255,.LN15-INT64_AssignMinIntStr		# line 1255, column 1
.LBB2:
.LN16:
	.stabn  68,0,1256,.LN16-INT64_AssignMinIntStr		# line 1256, column 3
	movl	$0,-8(%ebp) 
.Lab7:
.LN17:
	.stabn  68,0,1257,.LN17-INT64_AssignMinIntStr		# line 1257, column 16
	movl	-8(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movl	-8(%ebp),%eax
	movb	INT64_s(%eax),%al
	movb	%al,(%ebx) 
.LN18:
	.stabn  68,0,1256,.LN18-INT64_AssignMinIntStr		# line 1256, column 3
	cmpl	$22,-8(%ebp)
	jae	.Lab8
	incl	-8(%ebp) 
	jmp	.Lab7
.Lab8:
.LN19:
	.stabn  68,0,1257,.LN19-INT64_AssignMinIntStr		# line 1257, column 0
.LBE2:
	leave
	ret
	.Lab6 = 8
	.stabs "index:4",128,0,4,-8
	.stabs "str:p19=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB2-INT64_AssignMinIntStr
	.stabn 224,0,0,.LBE2-INT64_AssignMinIntStr
	.stabs "INT64_prodUnderflowsLI:F1",36,0,0,INT64_prodUnderflowsLI
	.align 4
INT64_prodUnderflowsLI:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab9, %esp
.LN20:
	.stabn  68,0,1211,.LN20-INT64_prodUnderflowsLI		# line 1211, column 1
.LBB3:
.LN21:
	.stabn  68,0,1213,.LN21-INT64_prodUnderflowsLI		# line 1213, column 3
	cmpl	$0,8(%ebp)
	jle	.Lab13
.Lab14:
	cmpl	$0,12(%ebp)
	jl	.Lab11
.Lab13:
	cmpl	$0,8(%ebp)
	jge	.Lab12
.Lab15:
	cmpl	$0,12(%ebp)
	jle	.Lab12
.Lab11:
.LN22:
	.stabn  68,0,1214,.LN22-INT64_prodUnderflowsLI		# line 1214, column 5
	cmpl	$-2147483648,8(%ebp)
	jne	.Lab18
.Lab17:
.LN23:
	.stabn  68,0,1215,.LN23-INT64_prodUnderflowsLI		# line 1215, column 7
	cmpl	$1,12(%ebp)
	setne	%al
	leave
	ret
	jmp	.Lab16
.Lab18:
.LN24:
	.stabn  68,0,1216,.LN24-INT64_prodUnderflowsLI		# line 1216, column 5
	cmpl	$-2147483648,12(%ebp)
	jne	.Lab19
.Lab20:
.LN25:
	.stabn  68,0,1217,.LN25-INT64_prodUnderflowsLI		# line 1217, column 7
	cmpl	$1,8(%ebp)
	setne	%al
	leave
	ret
.Lab19:
.Lab16:
.LN26:
	.stabn  68,0,1219,.LN26-INT64_prodUnderflowsLI		# line 1219, column 5
	cmpl	$0,8(%ebp)
	jge	.Lab23
.Lab22:
.LN27:
	.stabn  68,0,1219,.LN27-INT64_prodUnderflowsLI		# line 1219, column 24
	movl	8(%ebp),%eax
	negl	%eax
	movl	%eax,-8(%ebp) 
	jmp	.Lab21
.Lab23:
.LN28:
	.stabn  68,0,1219,.LN28-INT64_prodUnderflowsLI		# line 1219, column 40
	movl	8(%ebp),%eax
	movl	%eax,-8(%ebp) 
.Lab21:
.LN29:
	.stabn  68,0,1220,.LN29-INT64_prodUnderflowsLI		# line 1220, column 5
	cmpl	$0,12(%ebp)
	jge	.Lab26
.Lab25:
.LN30:
	.stabn  68,0,1220,.LN30-INT64_prodUnderflowsLI		# line 1220, column 24
	movl	12(%ebp),%eax
	negl	%eax
	movl	%eax,-12(%ebp) 
	jmp	.Lab24
.Lab26:
.LN31:
	.stabn  68,0,1220,.LN31-INT64_prodUnderflowsLI		# line 1220, column 40
	movl	12(%ebp),%eax
	movl	%eax,-12(%ebp) 
.Lab24:
.LN32:
	.stabn  68,0,1222,.LN32-INT64_prodUnderflowsLI		# line 1222, column 5
	movl	$2147483647,%eax
	movl	-12(%ebp),%ebx
	cdq
	idivl	%ebx
	cmpl	%eax,-8(%ebp)
	jle	.Lab29
.Lab28:
.LN33:
	.stabn  68,0,1223,.LN33-INT64_prodUnderflowsLI		# line 1223, column 7
	movl	$2147483647,%eax
	movl	-12(%ebp),%ebx
	cdq
	idivl	%ebx
 	addl	$1,%eax 
	cmpl	%eax,-8(%ebp)
	jne	.Lab32
.Lab33:
	movl	$2147483647,%eax
	movl	-12(%ebp),%ebx
	cdq
	idivl	%ebx
	movl	-12(%ebp),%eax
 	subl	$1,%eax 
	cmpl	%eax,%edx
	jne	.Lab32
.Lab31:
.LN34:
	.stabn  68,0,1225,.LN34-INT64_prodUnderflowsLI		# line 1225, column 9
	movb	$0,%al
	leave
	ret
	jmp	.Lab30
.Lab32:
.LN35:
	.stabn  68,0,1227,.LN35-INT64_prodUnderflowsLI		# line 1227, column 9
	movb	$1,%al
	leave
	ret
.Lab30:
	jmp	.Lab27
.Lab29:
.LN36:
	.stabn  68,0,1230,.LN36-INT64_prodUnderflowsLI		# line 1230, column 7
	movb	$0,%al
	leave
	ret
.Lab27:
	jmp	.Lab10
.Lab12:
.LN37:
	.stabn  68,0,1233,.LN37-INT64_prodUnderflowsLI		# line 1233, column 5
	movb	$0,%al
	leave
	ret
.Lab10:
.LN38:
	.stabn  68,0,1234,.LN38-INT64_prodUnderflowsLI		# line 1234, column 0
	call	ReturnErr_
.LBE3:
	leave
	ret
	.Lab9 = 12
	.stabs "absJ:7",128,0,4,-12
	.stabs "absI:7",128,0,4,-8
	.stabs "j:p7",160,0,4,12
	.stabs "i:p7",160,0,4,8
	.stabn 192,0,0,.LBB3-INT64_prodUnderflowsLI
	.stabn 224,0,0,.LBE3-INT64_prodUnderflowsLI
	.stabs "INT64_prodOverflowsLI:F1",36,0,0,INT64_prodOverflowsLI
	.align 4
INT64_prodOverflowsLI:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab34, %esp
.LN39:
	.stabn  68,0,1186,.LN39-INT64_prodOverflowsLI		# line 1186, column 1
.LBB4:
.LN40:
	.stabn  68,0,1188,.LN40-INT64_prodOverflowsLI		# line 1188, column 3
	cmpl	$0,8(%ebp)
	jle	.Lab38
.Lab39:
	cmpl	$0,12(%ebp)
	jg	.Lab36
.Lab38:
	cmpl	$0,8(%ebp)
	jge	.Lab37
.Lab40:
	cmpl	$0,12(%ebp)
	jge	.Lab37
.Lab36:
.LN41:
	.stabn  68,0,1189,.LN41-INT64_prodOverflowsLI		# line 1189, column 5
	cmpl	$-2147483648,8(%ebp)
	je	.Lab42
.Lab44:
	cmpl	$-2147483648,12(%ebp)
	jne	.Lab43
.Lab42:
.LN42:
	.stabn  68,0,1190,.LN42-INT64_prodOverflowsLI		# line 1190, column 7
	movb	$1,%al
	leave
	ret
	jmp	.Lab41
.Lab43:
.LN43:
	.stabn  68,0,1192,.LN43-INT64_prodOverflowsLI		# line 1192, column 7
	cmpl	$0,8(%ebp)
	jge	.Lab47
.Lab46:
.LN44:
	.stabn  68,0,1192,.LN44-INT64_prodOverflowsLI		# line 1192, column 26
	movl	8(%ebp),%eax
	negl	%eax
	movl	%eax,-8(%ebp) 
	jmp	.Lab45
.Lab47:
.LN45:
	.stabn  68,0,1192,.LN45-INT64_prodOverflowsLI		# line 1192, column 42
	movl	8(%ebp),%eax
	movl	%eax,-8(%ebp) 
.Lab45:
.LN46:
	.stabn  68,0,1193,.LN46-INT64_prodOverflowsLI		# line 1193, column 7
	cmpl	$0,12(%ebp)
	jge	.Lab50
.Lab49:
.LN47:
	.stabn  68,0,1193,.LN47-INT64_prodOverflowsLI		# line 1193, column 26
	movl	12(%ebp),%eax
	negl	%eax
	movl	%eax,-12(%ebp) 
	jmp	.Lab48
.Lab50:
.LN48:
	.stabn  68,0,1193,.LN48-INT64_prodOverflowsLI		# line 1193, column 42
	movl	12(%ebp),%eax
	movl	%eax,-12(%ebp) 
.Lab48:
.LN49:
	.stabn  68,0,1194,.LN49-INT64_prodOverflowsLI		# line 1194, column 7
	movl	$2147483647,%eax
	movl	-12(%ebp),%ebx
	cdq
	idivl	%ebx
	cmpl	%eax,-8(%ebp)
	setg	%al
	leave
	ret
.Lab41:
	jmp	.Lab35
.Lab37:
.LN50:
	.stabn  68,0,1197,.LN50-INT64_prodOverflowsLI		# line 1197, column 5
	movb	$0,%al
	leave
	ret
.Lab35:
.LN51:
	.stabn  68,0,1198,.LN51-INT64_prodOverflowsLI		# line 1198, column 0
	call	ReturnErr_
.LBE4:
	leave
	ret
	.Lab34 = 12
	.stabs "absJ:7",128,0,4,-12
	.stabs "absI:7",128,0,4,-8
	.stabs "j:p7",160,0,4,12
	.stabs "i:p7",160,0,4,8
	.stabn 192,0,0,.LBB4-INT64_prodOverflowsLI
	.stabn 224,0,0,.LBE4-INT64_prodOverflowsLI
	.stabs "INT64_prodOverflowsLC:F1",36,0,0,INT64_prodOverflowsLC
	.align 4
INT64_prodOverflowsLC:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab51, %esp
.LN52:
	.stabn  68,0,1168,.LN52-INT64_prodOverflowsLC		# line 1168, column 1
.LBB5:
.LN53:
	.stabn  68,0,1169,.LN53-INT64_prodOverflowsLC		# line 1169, column 3
	cmpl	$0,8(%ebp)
	je	.Lab53
.Lab54:
	cmpl	$0,12(%ebp)
	jne	.Lab52
.Lab53:
.LN54:
	.stabn  68,0,1170,.LN54-INT64_prodOverflowsLC		# line 1170, column 5
	movb	$0,%al
	leave
	ret
.Lab52:
.LN55:
	.stabn  68,0,1173,.LN55-INT64_prodOverflowsLC		# line 1173, column 3
	movl	$-1,%eax
	movl	12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	cmpl	%eax,8(%ebp)
	seta	%al
	leave
	ret
.LN56:
	.stabn  68,0,1174,.LN56-INT64_prodOverflowsLC		# line 1174, column 0
	call	ReturnErr_
.LBE5:
	leave
	ret
	.Lab51 = 4
	.stabs "m:p4",160,0,4,12
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB5-INT64_prodOverflowsLC
	.stabn 224,0,0,.LBE5-INT64_prodOverflowsLC
	.stabs "INT64_diffUnderflowsLI:F1",36,0,0,INT64_diffUnderflowsLI
	.align 4
INT64_diffUnderflowsLI:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab55, %esp
.LN57:
	.stabn  68,0,1150,.LN57-INT64_diffUnderflowsLI		# line 1150, column 1
.LBB6:
.LN58:
	.stabn  68,0,1151,.LN58-INT64_diffUnderflowsLI		# line 1151, column 3
	cmpl	$0,8(%ebp)
	jge	.Lab58
.Lab59:
	cmpl	$0,12(%ebp)
	jl	.Lab58
.Lab57:
.LN59:
	.stabn  68,0,1152,.LN59-INT64_diffUnderflowsLI		# line 1152, column 7
	movl	16(%ebp),%eax
	movl	%eax,-8(%ebp) 
.LN60:
	.stabn  68,0,1154,.LN60-INT64_diffUnderflowsLI		# line 1154, column 5
	movl	12(%ebp),%eax
 	addl	$-2147483648,%eax 
 	addl	-8(%ebp),%eax 
	cmpl	%eax,8(%ebp)
	setl	%al
	leave
	ret
	jmp	.Lab56
.Lab58:
.LN61:
	.stabn  68,0,1156,.LN61-INT64_diffUnderflowsLI		# line 1156, column 5
	movb	$0,%al
	leave
	ret
.Lab56:
.LN62:
	.stabn  68,0,1157,.LN62-INT64_diffUnderflowsLI		# line 1157, column 0
	call	ReturnErr_
.LBE6:
	leave
	ret
	.Lab55 = 8
	.stabs "b:7",128,0,4,-8
	.stabs "borrow:p4",160,0,4,16
	.stabs "j:p7",160,0,4,12
	.stabs "i:p7",160,0,4,8
	.stabn 192,0,0,.LBB6-INT64_diffUnderflowsLI
	.stabn 224,0,0,.LBE6-INT64_diffUnderflowsLI
	.stabs "INT64_diffOverflowsLI:F1",36,0,0,INT64_diffOverflowsLI
	.align 4
INT64_diffOverflowsLI:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab60, %esp
.LN63:
	.stabn  68,0,1123,.LN63-INT64_diffOverflowsLI		# line 1123, column 1
.LBB7:
.LN64:
	.stabn  68,0,1124,.LN64-INT64_diffOverflowsLI		# line 1124, column 3
	cmpl	$0,8(%ebp)
	jl	.Lab63
.Lab64:
	cmpl	$0,12(%ebp)
	jge	.Lab63
.Lab62:
.LN65:
	.stabn  68,0,1125,.LN65-INT64_diffOverflowsLI		# line 1125, column 7
	movl	16(%ebp),%eax
	movl	%eax,-8(%ebp) 
.LN66:
	.stabn  68,0,1126,.LN66-INT64_diffOverflowsLI		# line 1126, column 5
	cmpl	$-2147483648,12(%ebp)
	jne	.Lab65
.Lab66:
.LN67:
	.stabn  68,0,1127,.LN67-INT64_diffOverflowsLI		# line 1127, column 7
	cmpl	$0,8(%ebp)
	jne	.Lab69
.Lab70:
	cmpl	$1,-8(%ebp)
	jne	.Lab69
.Lab68:
.LN68:
	.stabn  68,0,1128,.LN68-INT64_diffOverflowsLI		# line 1128, column 9
	movb	$0,%al
	leave
	ret
	jmp	.Lab67
.Lab69:
.LN69:
	.stabn  68,0,1130,.LN69-INT64_diffOverflowsLI		# line 1130, column 9
	movb	$1,%al
	leave
	ret
.Lab67:
.Lab65:
.LN70:
	.stabn  68,0,1134,.LN70-INT64_diffOverflowsLI		# line 1134, column 5
	movl	12(%ebp),%eax
 	addl	$2147483647,%eax 
 	addl	-8(%ebp),%eax 
	cmpl	%eax,8(%ebp)
	setg	%al
	leave
	ret
	jmp	.Lab61
.Lab63:
.LN71:
	.stabn  68,0,1136,.LN71-INT64_diffOverflowsLI		# line 1136, column 5
	movb	$0,%al
	leave
	ret
.Lab61:
.LN72:
	.stabn  68,0,1137,.LN72-INT64_diffOverflowsLI		# line 1137, column 0
	call	ReturnErr_
.LBE7:
	leave
	ret
	.Lab60 = 8
	.stabs "b:7",128,0,4,-8
	.stabs "borrow:p4",160,0,4,16
	.stabs "j:p7",160,0,4,12
	.stabs "i:p7",160,0,4,8
	.stabn 192,0,0,.LBB7-INT64_diffOverflowsLI
	.stabn 224,0,0,.LBE7-INT64_diffOverflowsLI
	.stabs "INT64_diffBorrowsLC:F1",36,0,0,INT64_diffBorrowsLC
	.align 4
INT64_diffBorrowsLC:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab71, %esp
.LN73:
	.stabn  68,0,1109,.LN73-INT64_diffBorrowsLC		# line 1109, column 1
.LBB8:
.LN74:
	.stabn  68,0,1110,.LN74-INT64_diffBorrowsLC		# line 1110, column 3
	movl	8(%ebp),%eax
	cmpl	12(%ebp),%eax
	setb	%al
	leave
	ret
.LN75:
	.stabn  68,0,1111,.LN75-INT64_diffBorrowsLC		# line 1111, column 0
	call	ReturnErr_
.LBE8:
	leave
	ret
	.Lab71 = 4
	.stabs "m:p4",160,0,4,12
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB8-INT64_diffBorrowsLC
	.stabn 224,0,0,.LBE8-INT64_diffBorrowsLC
	.stabs "INT64_sumUnderflowsLI:F1",36,0,0,INT64_sumUnderflowsLI
	.align 4
INT64_sumUnderflowsLI:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab72, %esp
.LN76:
	.stabn  68,0,1091,.LN76-INT64_sumUnderflowsLI		# line 1091, column 1
.LBB9:
.LN77:
	.stabn  68,0,1092,.LN77-INT64_sumUnderflowsLI		# line 1092, column 3
	cmpl	$0,8(%ebp)
	jge	.Lab75
.Lab76:
	cmpl	$0,12(%ebp)
	jge	.Lab75
.Lab74:
.LN78:
	.stabn  68,0,1093,.LN78-INT64_sumUnderflowsLI		# line 1093, column 7
	movl	16(%ebp),%eax
	movl	%eax,-8(%ebp) 
.LN79:
	.stabn  68,0,1095,.LN79-INT64_sumUnderflowsLI		# line 1095, column 5
	movl	-8(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movl	$-2147483648,%eax
 	subl	12(%ebp),%eax 
	cmpl	%eax,%ebx
	setl	%al
	leave
	ret
	jmp	.Lab73
.Lab75:
.LN80:
	.stabn  68,0,1097,.LN80-INT64_sumUnderflowsLI		# line 1097, column 5
	movb	$0,%al
	leave
	ret
.Lab73:
.LN81:
	.stabn  68,0,1098,.LN81-INT64_sumUnderflowsLI		# line 1098, column 0
	call	ReturnErr_
.LBE9:
	leave
	ret
	.Lab72 = 8
	.stabs "c:7",128,0,4,-8
	.stabs "carry:p4",160,0,4,16
	.stabs "j:p7",160,0,4,12
	.stabs "i:p7",160,0,4,8
	.stabn 192,0,0,.LBB9-INT64_sumUnderflowsLI
	.stabn 224,0,0,.LBE9-INT64_sumUnderflowsLI
	.stabs "INT64_sumOverflowsLI:F1",36,0,0,INT64_sumOverflowsLI
	.align 4
INT64_sumOverflowsLI:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab77, %esp
.LN82:
	.stabn  68,0,1067,.LN82-INT64_sumOverflowsLI		# line 1067, column 1
.LBB10:
.LN83:
	.stabn  68,0,1068,.LN83-INT64_sumOverflowsLI		# line 1068, column 3
	cmpl	$0,8(%ebp)
	jle	.Lab80
.Lab81:
	cmpl	$0,12(%ebp)
	jl	.Lab80
.Lab79:
.LN84:
	.stabn  68,0,1069,.LN84-INT64_sumOverflowsLI		# line 1069, column 7
	movl	16(%ebp),%eax
	movl	%eax,-8(%ebp) 
.LN85:
	.stabn  68,0,1071,.LN85-INT64_sumOverflowsLI		# line 1071, column 5
	movl	$2147483647,%eax
 	subl	-8(%ebp),%eax 
	cmpl	%eax,8(%ebp)
	jle	.Lab84
.Lab83:
.LN86:
	.stabn  68,0,1072,.LN86-INT64_sumOverflowsLI		# line 1072, column 7
	movb	$1,%al
	leave
	ret
	jmp	.Lab82
.Lab84:
.LN87:
	.stabn  68,0,1074,.LN87-INT64_sumOverflowsLI		# line 1074, column 7
	movl	-8(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movl	$2147483647,%eax
 	subl	12(%ebp),%eax 
	cmpl	%eax,%ebx
	setg	%al
	leave
	ret
.Lab82:
	jmp	.Lab78
.Lab80:
.LN88:
	.stabn  68,0,1077,.LN88-INT64_sumOverflowsLI		# line 1077, column 5
	movb	$0,%al
	leave
	ret
.Lab78:
.LN89:
	.stabn  68,0,1078,.LN89-INT64_sumOverflowsLI		# line 1078, column 0
	call	ReturnErr_
.LBE10:
	leave
	ret
	.Lab77 = 8
	.stabs "c:7",128,0,4,-8
	.stabs "carry:p4",160,0,4,16
	.stabs "j:p7",160,0,4,12
	.stabs "i:p7",160,0,4,8
	.stabn 192,0,0,.LBB10-INT64_sumOverflowsLI
	.stabn 224,0,0,.LBE10-INT64_sumOverflowsLI
	.stabs "INT64_sumOverflowsLC:F1",36,0,0,INT64_sumOverflowsLC
	.align 4
INT64_sumOverflowsLC:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab85, %esp
.LN90:
	.stabn  68,0,1053,.LN90-INT64_sumOverflowsLC		# line 1053, column 1
.LBB11:
.LN91:
	.stabn  68,0,1054,.LN91-INT64_sumOverflowsLC		# line 1054, column 3
	movl	$-1,%eax
 	subl	12(%ebp),%eax 
	cmpl	%eax,8(%ebp)
	seta	%al
	leave
	ret
.LN92:
	.stabn  68,0,1055,.LN92-INT64_sumOverflowsLC		# line 1055, column 0
	call	ReturnErr_
.LBE11:
	leave
	ret
	.Lab85 = 4
	.stabs "m:p4",160,0,4,12
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB11-INT64_sumOverflowsLC
	.stabn 224,0,0,.LBE11-INT64_sumOverflowsLC
	.stabs "INT64_TwosComplement:F16",36,0,0,INT64_TwosComplement
	.align 4
INT64_TwosComplement:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab86, %esp
.LN93:
	.stabn  68,0,1028,.LN93-INT64_TwosComplement		# line 1028, column 1
.LBB12:
.LN94:
	.stabn  68,0,1030,.LN94-INT64_TwosComplement		# line 1030, column 3
	cmpl	$-2147483648,8(%ebp)
	jne	.Lab87
.Lab89:
	cmpl	$0,12(%ebp)
	jne	.Lab87
.Lab88:
.LN95:
	.stabn  68,0,1031,.LN95-INT64_TwosComplement		# line 1031, column 10
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN96:
	.stabn  68,0,1032,.LN96-INT64_TwosComplement		# line 1032, column 5
	leave
	ret
.Lab87:
.LN97:
	.stabn  68,0,1035,.LN97-INT64_TwosComplement		# line 1035, column 3
	cmpl	$0,12(%ebp)
	jne	.Lab92
.Lab91:
.LN98:
	.stabn  68,0,1036,.LN98-INT64_TwosComplement		# line 1036, column 17
	movl	16(%ebp),%eax
	movl	$0,4(%eax) 
.LN99:
	.stabn  68,0,1037,.LN99-INT64_TwosComplement		# line 1037, column 18
	movl	16(%ebp),%ebx
	movl	$0,%eax
 	subl	8(%ebp),%eax 
	movl	%eax,(%ebx) 
	jmp	.Lab90
.Lab92:
.LN100:
	.stabn  68,0,1039,.LN100-INT64_TwosComplement		# line 1039, column 17
	movl	16(%ebp),%ebx
	movl	$-1,%eax
 	subl	12(%ebp),%eax 
 	addl	$1,%eax 
	movl	%eax,4(%ebx) 
.LN101:
	.stabn  68,0,1040,.LN101-INT64_TwosComplement		# line 1040, column 18
	movl	16(%ebp),%ebx
	movl	$0,%eax
 	subl	8(%ebp),%eax 
 	subl	$1,%eax 
	movl	%eax,(%ebx) 
.Lab90:
.LN102:
	.stabn  68,0,1042,.LN102-INT64_TwosComplement		# line 1042, column 8
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.LN103:
	.stabn  68,0,1043,.LN103-INT64_TwosComplement		# line 1043, column 0
.LBE12:
	leave
	ret
	.Lab86 = 4
	.stabs "Status:t20=eInvalidInput:6,NoInput:5,StrLenTooShort:4,DivByZero:3,Overflow:2,Underflow:1,Success:0,;",128,0,0,0
	.stabs "stat:v20",160,0,1,20
	.stabs "INT64T:t21=s8lowBits:4,32,32;highBits:7,0,32;;",128,0,0,0
	.stabs "res:v21",160,0,8,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB12-INT64_TwosComplement
	.stabn 224,0,0,.LBE12-INT64_TwosComplement
	.stabs "INT64_AbsToCard64:F16",36,0,0,INT64_AbsToCard64
	.align 4
INT64_AbsToCard64:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab93, %esp
.LN104:
	.stabn  68,0,1010,.LN104-INT64_AbsToCard64		# line 1010, column 1
.LBB13:
.LN105:
	.stabn  68,0,1011,.LN105-INT64_AbsToCard64		# line 1011, column 3
	cmpl	$0,8(%ebp)
	jge	.Lab96
.Lab95:
.LN106:
	.stabn  68,0,1012,.LN106-INT64_AbsToCard64		# line 1012, column 18
	movl	16(%ebp),%ebx
	movl	$1,%eax
 	addl	8(%ebp),%eax 
	negl	%eax
	movl	%eax,(%ebx) 
.LN107:
	.stabn  68,0,1013,.LN107-INT64_AbsToCard64		# line 1013, column 17
	movl	16(%ebp),%ebx
	movl	$-1,%eax
 	subl	12(%ebp),%eax 
	movl	%eax,4(%ebx) 
.LN108:
	.stabn  68,0,1014,.LN108-INT64_AbsToCard64		# line 1014, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	16(%ebp)
	call	CARD64_Inc
	addl	$8, %esp
	jmp	.Lab94
.Lab96:
.LN109:
	.stabn  68,0,1016,.LN109-INT64_AbsToCard64		# line 1016, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	16(%ebp)
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_ToCard64
	addl	$16, %esp
.Lab94:
.LN110:
	.stabn  68,0,1017,.LN110-INT64_AbsToCard64		# line 1017, column 0
.LBE13:
	leave
	ret
	.Lab93 = 8
	.stabs "ignore:20",128,0,1,-5
	.stabs "CARD64T:t22=s8lowBits:4,32,32;highBits:4,0,32;;",128,0,0,0
	.stabs "res:v22",160,0,8,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB13-INT64_AbsToCard64
	.stabn 224,0,0,.LBE13-INT64_AbsToCard64
	.stabs "INT64_AShr:F16",36,0,0,INT64_AShr
	.align 4
INT64_AShr:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab97, %esp
.LN111:
	.stabn  68,0,958,.LN111-INT64_AShr		# line 958, column 1
.LBB14:
.LN112:
	.stabn  68,0,959,.LN112-INT64_AShr		# line 959, column 3
	cmpl	$0,16(%ebp)
	jne	.Lab98
.Lab99:
.LN113:
	.stabn  68,0,960,.LN113-INT64_AShr		# line 960, column 9
	movl	20(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN114:
	.stabn  68,0,961,.LN114-INT64_AShr		# line 961, column 5
	leave
	ret
.Lab98:
.LN115:
	.stabn  68,0,965,.LN115-INT64_AShr		# line 965, column 3
	cmpl	$0,8(%ebp)
	jl	.Lab100
.Lab101:
.LN116:
	.stabn  68,0,966,.LN116-INT64_AShr		# line 966, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	leal	-16(%ebp),%eax
	pushl	%eax
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_ToCard64
	addl	$16, %esp
.LN117:
	.stabn  68,0,967,.LN117-INT64_AShr		# line 967, column 5
	leal	-24(%ebp),%eax
	pushl	%eax
	pushl	16(%ebp)
	leal	-16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Shr
	addl	$16, %esp
.LN118:
	.stabn  68,0,968,.LN118-INT64_AShr		# line 968, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	20(%ebp)
	leal	-24(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_FromCard64
	addl	$16, %esp
.LN119:
	.stabn  68,0,969,.LN119-INT64_AShr		# line 969, column 5
	leave
	ret
.Lab100:
.LN120:
	.stabn  68,0,973,.LN120-INT64_AShr		# line 973, column 3
	cmpl	$64,16(%ebp)
	jb	.Lab104
.Lab103:
.LN121:
	.stabn  68,0,974,.LN121-INT64_AShr		# line 974, column 18
	movl	20(%ebp),%eax
	movl	$2147483647,(%eax) 
.LN122:
	.stabn  68,0,975,.LN122-INT64_AShr		# line 975, column 17
	movl	20(%ebp),%eax
	movl	$-1,4(%eax) 
	jmp	.Lab102
.Lab104:
.LN123:
	.stabn  68,0,976,.LN123-INT64_AShr		# line 976, column 3
	cmpl	$32,16(%ebp)
	jne	.Lab107
.Lab106:
.LN124:
	.stabn  68,0,977,.LN124-INT64_AShr		# line 977, column 18
	movl	20(%ebp),%eax
	movl	$2147483647,(%eax) 
.LN125:
	.stabn  68,0,978,.LN125-INT64_AShr		# line 978, column 17
	movl	20(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	%eax,4(%ebx) 
	jmp	.Lab105
.Lab107:
.LN126:
	.stabn  68,0,979,.LN126-INT64_AShr		# line 979, column 3
	cmpl	$32,16(%ebp)
	jbe	.Lab110
.Lab109:
.LN127:
	.stabn  68,0,981,.LN127-INT64_AShr		# line 981, column 18
	movl	20(%ebp),%eax
	movl	$2147483647,(%eax) 
.LN128:
	.stabn  68,0,982,.LN128-INT64_AShr		# line 982, column 10
	movl	16(%ebp),%eax
	movl	INT64_s - 228(,%eax,8),%eax
	movl	%eax,-28(%ebp) 
.LN129:
	.stabn  68,0,983,.LN129-INT64_AShr		# line 983, column 10
	movl	$-1,%eax
	movl	-28(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	imull	-28(%ebp),%eax 
	movl	%eax,-36(%ebp) 
.LN130:
	.stabn  68,0,984,.LN130-INT64_AShr		# line 984, column 17
	movl	20(%ebp),%ebx
	movl	$-1,%eax
 	subl	-36(%ebp),%eax 
 	addl	12(%ebp),%eax 
	movl	%eax,4(%ebx) 
	jmp	.Lab108
.Lab110:
.LN131:
	.stabn  68,0,986,.LN131-INT64_AShr		# line 986, column 10
	movl	16(%ebp),%eax
	movl	INT64_s + 28(,%eax,8),%eax
	movl	%eax,-28(%ebp) 
.LN132:
	.stabn  68,0,987,.LN132-INT64_AShr		# line 987, column 12
	movl	$32,%eax
 	subl	16(%ebp),%eax 
	movl	INT64_s + 28(,%eax,8),%eax
	movl	%eax,-32(%ebp) 
.LN133:
	.stabn  68,0,988,.LN133-INT64_AShr		# line 988, column 15
	movl	8(%ebp),%eax
	movl	-28(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%edx,-40(%ebp) 
.LN134:
	.stabn  68,0,989,.LN134-INT64_AShr		# line 989, column 19
	movl	8(%ebp),%eax
	movl	-28(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,-44(%ebp) 
.LN135:
	.stabn  68,0,990,.LN135-INT64_AShr		# line 990, column 10
	movl	$-1,%eax
	movl	-28(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	imull	-28(%ebp),%eax 
	movl	%eax,-36(%ebp) 
.LN136:
	.stabn  68,0,991,.LN136-INT64_AShr		# line 991, column 17
	movl	20(%ebp),%ecx
	movl	12(%ebp),%eax
	movl	-28(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
 	movl	%eax, %ebx
	movl	-32(%ebp),%eax
	imull	-40(%ebp),%eax 
 	addl	%ebx,%eax 
	movl	%eax,4(%ecx) 
.LN137:
	.stabn  68,0,992,.LN137-INT64_AShr		# line 992, column 18
	movl	20(%ebp),%ebx
	movl	$-1,%eax
 	subl	-36(%ebp),%eax 
 	addl	-44(%ebp),%eax 
	movl	%eax,(%ebx) 
.Lab108:
.Lab105:
.Lab102:
.LN138:
	.stabn  68,0,993,.LN138-INT64_AShr		# line 993, column 0
.LBE14:
	leave
	ret
	.Lab97 = 44
	.stabs "remainingBits:4",128,0,4,-44
	.stabs "carryBits:4",128,0,4,-40
	.stabs "mask:4",128,0,4,-36
	.stabs "powInv:4",128,0,4,-32
	.stabs "powS:4",128,0,4,-28
	.stabs "cardRes:22",128,0,8,-24
	.stabs "magnitude:22",128,0,8,-16
	.stabs "ignore:20",128,0,1,-5
	.stabs "res:v21",160,0,8,20
	.stabs "shift:p4",160,0,4,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB14-INT64_AShr
	.stabn 224,0,0,.LBE14-INT64_AShr
	.stabs "INT64_Shl:F16",36,0,0,INT64_Shl
	.align 4
INT64_Shl:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab111, %esp
.LN139:
	.stabn  68,0,917,.LN139-INT64_Shl		# line 917, column 1
.LBB15:
.LN140:
	.stabn  68,0,918,.LN140-INT64_Shl		# line 918, column 3
	cmpl	$0,16(%ebp)
	jne	.Lab114
.Lab113:
.LN141:
	.stabn  68,0,919,.LN141-INT64_Shl		# line 919, column 9
	movl	20(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN142:
	.stabn  68,0,920,.LN142-INT64_Shl		# line 920, column 5
	leave
	ret
	jmp	.Lab112
.Lab114:
.LN143:
	.stabn  68,0,921,.LN143-INT64_Shl		# line 921, column 3
	cmpl	$64,16(%ebp)
	jb	.Lab117
.Lab116:
.LN144:
	.stabn  68,0,922,.LN144-INT64_Shl		# line 922, column 18
	movl	20(%ebp),%eax
	movl	$0,(%eax) 
.LN145:
	.stabn  68,0,923,.LN145-INT64_Shl		# line 923, column 17
	movl	20(%ebp),%eax
	movl	$0,4(%eax) 
.LN146:
	.stabn  68,0,924,.LN146-INT64_Shl		# line 924, column 5
	leave
	ret
	jmp	.Lab115
.Lab117:
.LN147:
	.stabn  68,0,925,.LN147-INT64_Shl		# line 925, column 3
	cmpl	$32,16(%ebp)
	jne	.Lab120
.Lab119:
.LN148:
	.stabn  68,0,926,.LN148-INT64_Shl		# line 926, column 18
	movl	20(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	%eax,(%ebx) 
.LN149:
	.stabn  68,0,927,.LN149-INT64_Shl		# line 927, column 17
	movl	20(%ebp),%eax
	movl	$0,4(%eax) 
.LN150:
	.stabn  68,0,928,.LN150-INT64_Shl		# line 928, column 5
	leave
	ret
	jmp	.Lab118
.Lab120:
.LN151:
	.stabn  68,0,929,.LN151-INT64_Shl		# line 929, column 3
	cmpl	$32,16(%ebp)
	jbe	.Lab123
.Lab122:
.LN152:
	.stabn  68,0,930,.LN152-INT64_Shl		# line 930, column 17
	movl	20(%ebp),%eax
	movl	$0,4(%eax) 
.LN153:
	.stabn  68,0,931,.LN153-INT64_Shl		# line 931, column 10
	movl	16(%ebp),%eax
	movl	INT64_s - 228(,%eax,8),%eax
	movl	%eax,-8(%ebp) 
.LN154:
	.stabn  68,0,932,.LN154-INT64_Shl		# line 932, column 12
	movl	$64,%eax
 	subl	16(%ebp),%eax 
	movl	INT64_s + 28(,%eax,8),%eax
	movl	%eax,-12(%ebp) 
.LN155:
	.stabn  68,0,933,.LN155-INT64_Shl		# line 933, column 18
	movl	20(%ebp),%ecx
	movl	12(%ebp),%eax
	movl	-12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	imull	-8(%ebp),%edx 
	movl	%edx,(%ecx) 
.LN156:
	.stabn  68,0,934,.LN156-INT64_Shl		# line 934, column 5
	leave
	ret
	jmp	.Lab121
.Lab123:
.LN157:
	.stabn  68,0,936,.LN157-INT64_Shl		# line 936, column 10
	movl	16(%ebp),%eax
	movl	INT64_s + 28(,%eax,8),%eax
	movl	%eax,-8(%ebp) 
.LN158:
	.stabn  68,0,937,.LN158-INT64_Shl		# line 937, column 12
	movl	$32,%eax
 	subl	16(%ebp),%eax 
	movl	INT64_s + 28(,%eax,8),%eax
	movl	%eax,-12(%ebp) 
.LN159:
	.stabn  68,0,938,.LN159-INT64_Shl		# line 938, column 15
	movl	12(%ebp),%eax
	movl	-12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,-16(%ebp) 
.LN160:
	.stabn  68,0,939,.LN160-INT64_Shl		# line 939, column 17
	movl	20(%ebp),%ecx
	movl	12(%ebp),%eax
	movl	-12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	imull	-8(%ebp),%edx 
	movl	%edx,4(%ecx) 
.LN161:
	.stabn  68,0,940,.LN161-INT64_Shl		# line 940, column 18
	movl	20(%ebp),%ecx
	movl	8(%ebp),%eax
	movl	-12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	imull	-8(%ebp),%edx 
 	addl	-16(%ebp),%edx 
	movl	%edx,(%ecx) 
.LN162:
	.stabn  68,0,942,.LN162-INT64_Shl		# line 942, column 5
	leave
	ret
.Lab121:
.Lab118:
.Lab115:
.Lab112:
.LN163:
	.stabn  68,0,943,.LN163-INT64_Shl		# line 943, column 0
.LBE15:
	leave
	ret
	.Lab111 = 16
	.stabs "carryBits:4",128,0,4,-16
	.stabs "powInv:4",128,0,4,-12
	.stabs "powS:4",128,0,4,-8
	.stabs "res:v21",160,0,8,20
	.stabs "shift:p4",160,0,4,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB15-INT64_Shl
	.stabn 224,0,0,.LBE15-INT64_Shl
	.stabs "INT64_Mod:F16",36,0,0,INT64_Mod
	.align 4
INT64_Mod:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab124, %esp
.LN164:
	.stabn  68,0,861,.LN164-INT64_Mod		# line 861, column 1
.LBB16:
.LN165:
	.stabn  68,0,862,.LN165-INT64_Mod		# line 862, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isZero
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab125
.Lab126:
.LN166:
	.stabn  68,0,863,.LN166-INT64_Mod		# line 863, column 10
	movl	28(%ebp),%eax
	movb	$3,(%eax) 
.LN167:
	.stabn  68,0,864,.LN167-INT64_Mod		# line 864, column 5
	leave
	ret
.Lab125:
.LN168:
	.stabn  68,0,867,.LN168-INT64_Mod		# line 867, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isZero
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab127
.Lab128:
.LN169:
	.stabn  68,0,868,.LN169-INT64_Mod		# line 868, column 9
	movl	24(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN170:
	.stabn  68,0,869,.LN170-INT64_Mod		# line 869, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN171:
	.stabn  68,0,870,.LN171-INT64_Mod		# line 870, column 5
	leave
	ret
.Lab127:
.LN172:
	.stabn  68,0,873,.LN172-INT64_Mod		# line 873, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isOne
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab129
.Lab130:
.LN173:
	.stabn  68,0,874,.LN173-INT64_Mod		# line 874, column 5
	pushl	24(%ebp)
	call	INT64_SetZero
	addl	$4, %esp
.LN174:
	.stabn  68,0,875,.LN174-INT64_Mod		# line 875, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN175:
	.stabn  68,0,876,.LN175-INT64_Mod		# line 876, column 5
	leave
	ret
.Lab129:
.LN176:
	.stabn  68,0,879,.LN176-INT64_Mod		# line 879, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_eq
	addl	$16, %esp
	cmpb	$0,%al
	je	.Lab131
.Lab132:
.LN177:
	.stabn  68,0,880,.LN177-INT64_Mod		# line 880, column 5
	pushl	24(%ebp)
	call	INT64_SetZero
	addl	$4, %esp
.LN178:
	.stabn  68,0,881,.LN178-INT64_Mod		# line 881, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN179:
	.stabn  68,0,882,.LN179-INT64_Mod		# line 882, column 5
	leave
	ret
.Lab131:
.LN180:
	.stabn  68,0,886,.LN180-INT64_Mod		# line 886, column 3
	cmpl	$0,16(%ebp)
	jl	.Lab133
.Lab135:
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isOne
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab133
.Lab134:
.LN181:
	.stabn  68,0,887,.LN181-INT64_Mod		# line 887, column 9
	movl	24(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN182:
	.stabn  68,0,888,.LN182-INT64_Mod		# line 888, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN183:
	.stabn  68,0,889,.LN183-INT64_Mod		# line 889, column 5
	leave
	ret
.Lab133:
.LN184:
	.stabn  68,0,892,.LN184-INT64_Mod		# line 892, column 3
	leal	-12(%ebp),%eax
	pushl	%eax
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_AbsToCard64
	addl	$12, %esp
.LN185:
	.stabn  68,0,893,.LN185-INT64_Mod		# line 893, column 3
	leal	-20(%ebp),%eax
	pushl	%eax
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_AbsToCard64
	addl	$12, %esp
.LN186:
	.stabn  68,0,895,.LN186-INT64_Mod		# line 895, column 3
	pushl	28(%ebp)
	leal	-28(%ebp),%eax
	pushl	%eax
	leal	-20(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Mod
	addl	$24, %esp
.LN187:
	.stabn  68,0,896,.LN187-INT64_Mod		# line 896, column 3
	movl	28(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab136
.Lab137:
.LN188:
	.stabn  68,0,896,.LN188-INT64_Mod		# line 896, column 26
	leave
	ret
.Lab136:
.LN189:
	.stabn  68,0,898,.LN189-INT64_Mod		# line 898, column 3
	pushl	28(%ebp)
	pushl	24(%ebp)
	leal	-28(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_FromCard64
	addl	$16, %esp
.LN190:
	.stabn  68,0,899,.LN190-INT64_Mod		# line 899, column 3
	movl	28(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab138
.Lab139:
.LN191:
	.stabn  68,0,899,.LN191-INT64_Mod		# line 899, column 26
	leave
	ret
.Lab138:
.LN192:
	.stabn  68,0,902,.LN192-INT64_Mod		# line 902, column 3
	cmpl	$0,8(%ebp)
	jge	.Lab140
.Lab141:
.LN193:
	.stabn  68,0,903,.LN193-INT64_Mod		# line 903, column 5
	pushl	28(%ebp)
	pushl	24(%ebp)
	movl	24(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_Neg
	addl	$16, %esp
.Lab140:
.LN194:
	.stabn  68,0,904,.LN194-INT64_Mod		# line 904, column 0
.LBE16:
	leave
	ret
	.Lab124 = 28
	.stabs "cardRem:22",128,0,8,-28
	.stabs "cardRight:22",128,0,8,-20
	.stabs "cardLeft:22",128,0,8,-12
	.stabs "stat:v20",160,0,1,28
	.stabs "res:v21",160,0,8,24
	.stabs "right:p21",160,0,8,16
	.stabs "left:p21",160,0,8,8
	.stabn 192,0,0,.LBB16-INT64_Mod
	.stabn 224,0,0,.LBE16-INT64_Mod
	.stabs "INT64_Div:F16",36,0,0,INT64_Div
	.align 4
INT64_Div:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab142, %esp
.LN195:
	.stabn  68,0,805,.LN195-INT64_Div		# line 805, column 1
.LBB17:
.LN196:
	.stabn  68,0,806,.LN196-INT64_Div		# line 806, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isZero
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab143
.Lab144:
.LN197:
	.stabn  68,0,807,.LN197-INT64_Div		# line 807, column 10
	movl	28(%ebp),%eax
	movb	$3,(%eax) 
.LN198:
	.stabn  68,0,808,.LN198-INT64_Div		# line 808, column 5
	leave
	ret
.Lab143:
.LN199:
	.stabn  68,0,811,.LN199-INT64_Div		# line 811, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isZero
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab145
.Lab146:
.LN200:
	.stabn  68,0,812,.LN200-INT64_Div		# line 812, column 9
	movl	24(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN201:
	.stabn  68,0,813,.LN201-INT64_Div		# line 813, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN202:
	.stabn  68,0,814,.LN202-INT64_Div		# line 814, column 5
	leave
	ret
.Lab145:
.LN203:
	.stabn  68,0,817,.LN203-INT64_Div		# line 817, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isOne
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab147
.Lab148:
.LN204:
	.stabn  68,0,818,.LN204-INT64_Div		# line 818, column 9
	movl	24(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN205:
	.stabn  68,0,819,.LN205-INT64_Div		# line 819, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN206:
	.stabn  68,0,820,.LN206-INT64_Div		# line 820, column 5
	leave
	ret
.Lab147:
.LN207:
	.stabn  68,0,823,.LN207-INT64_Div		# line 823, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_eq
	addl	$16, %esp
	cmpb	$0,%al
	je	.Lab149
.Lab150:
.LN208:
	.stabn  68,0,824,.LN208-INT64_Div		# line 824, column 5
	pushl	24(%ebp)
	call	INT64_SetOne
	addl	$4, %esp
.LN209:
	.stabn  68,0,825,.LN209-INT64_Div		# line 825, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN210:
	.stabn  68,0,826,.LN210-INT64_Div		# line 826, column 5
	leave
	ret
.Lab149:
.LN211:
	.stabn  68,0,830,.LN211-INT64_Div		# line 830, column 3
	cmpl	$0,16(%ebp)
	jl	.Lab151
.Lab153:
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isOne
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab151
.Lab152:
.LN212:
	.stabn  68,0,831,.LN212-INT64_Div		# line 831, column 5
	pushl	24(%ebp)
	call	INT64_SetZero
	addl	$4, %esp
.LN213:
	.stabn  68,0,832,.LN213-INT64_Div		# line 832, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN214:
	.stabn  68,0,833,.LN214-INT64_Div		# line 833, column 5
	leave
	ret
.Lab151:
.LN215:
	.stabn  68,0,836,.LN215-INT64_Div		# line 836, column 3
	leal	-12(%ebp),%eax
	pushl	%eax
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_AbsToCard64
	addl	$12, %esp
.LN216:
	.stabn  68,0,837,.LN216-INT64_Div		# line 837, column 3
	leal	-20(%ebp),%eax
	pushl	%eax
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_AbsToCard64
	addl	$12, %esp
.LN217:
	.stabn  68,0,839,.LN217-INT64_Div		# line 839, column 3
	pushl	28(%ebp)
	leal	-28(%ebp),%eax
	pushl	%eax
	leal	-20(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Div
	addl	$24, %esp
.LN218:
	.stabn  68,0,840,.LN218-INT64_Div		# line 840, column 3
	movl	28(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab154
.Lab155:
.LN219:
	.stabn  68,0,840,.LN219-INT64_Div		# line 840, column 26
	leave
	ret
.Lab154:
.LN220:
	.stabn  68,0,842,.LN220-INT64_Div		# line 842, column 3
	pushl	28(%ebp)
	pushl	24(%ebp)
	leal	-28(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_FromCard64
	addl	$16, %esp
.LN221:
	.stabn  68,0,843,.LN221-INT64_Div		# line 843, column 3
	movl	28(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab156
.Lab157:
.LN222:
	.stabn  68,0,843,.LN222-INT64_Div		# line 843, column 26
	leave
	ret
.Lab156:
.LN223:
	.stabn  68,0,846,.LN223-INT64_Div		# line 846, column 3
	cmpl	$0,8(%ebp)
	setl	%bl
	cmpl	$0,16(%ebp)
	setl	%al
	cmpb	%al,%bl
	je	.Lab158
.Lab159:
.LN224:
	.stabn  68,0,847,.LN224-INT64_Div		# line 847, column 5
	pushl	28(%ebp)
	pushl	24(%ebp)
	movl	24(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_Neg
	addl	$16, %esp
.Lab158:
.LN225:
	.stabn  68,0,848,.LN225-INT64_Div		# line 848, column 0
.LBE17:
	leave
	ret
	.Lab142 = 28
	.stabs "cardQuot:22",128,0,8,-28
	.stabs "cardRight:22",128,0,8,-20
	.stabs "cardLeft:22",128,0,8,-12
	.stabs "stat:v20",160,0,1,28
	.stabs "res:v21",160,0,8,24
	.stabs "right:p21",160,0,8,16
	.stabs "left:p21",160,0,8,8
	.stabn 192,0,0,.LBB17-INT64_Div
	.stabn 224,0,0,.LBE17-INT64_Div
	.stabs "INT64_Mul:F16",36,0,0,INT64_Mul
	.align 4
INT64_Mul:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab160, %esp
.LN226:
	.stabn  68,0,731,.LN226-INT64_Mul		# line 731, column 1
.LBB18:
.LN227:
	.stabn  68,0,733,.LN227-INT64_Mul		# line 733, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isZero
	addl	$8, %esp
	cmpb	$1,%al
	je	.Lab162
.Lab163:
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isZero
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab161
.Lab162:
.LN228:
	.stabn  68,0,734,.LN228-INT64_Mul		# line 734, column 5
	pushl	24(%ebp)
	call	INT64_SetZero
	addl	$4, %esp
.LN229:
	.stabn  68,0,735,.LN229-INT64_Mul		# line 735, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN230:
	.stabn  68,0,736,.LN230-INT64_Mul		# line 736, column 5
	leave
	ret
.Lab161:
.LN231:
	.stabn  68,0,740,.LN231-INT64_Mul		# line 740, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isOne
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab164
.Lab165:
.LN232:
	.stabn  68,0,741,.LN232-INT64_Mul		# line 741, column 9
	movl	24(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN233:
	.stabn  68,0,742,.LN233-INT64_Mul		# line 742, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN234:
	.stabn  68,0,743,.LN234-INT64_Mul		# line 743, column 5
	leave
	ret
.Lab164:
.LN235:
	.stabn  68,0,747,.LN235-INT64_Mul		# line 747, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isOne
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab166
.Lab167:
.LN236:
	.stabn  68,0,748,.LN236-INT64_Mul		# line 748, column 9
	movl	24(%ebp),%eax
	movl	16(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	20(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN237:
	.stabn  68,0,749,.LN237-INT64_Mul		# line 749, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN238:
	.stabn  68,0,750,.LN238-INT64_Mul		# line 750, column 5
	leave
	ret
.Lab166:
.LN239:
	.stabn  68,0,754,.LN239-INT64_Mul		# line 754, column 3
	cmpl	$0,8(%ebp)
	jne	.Lab168
.Lab171:
	cmpl	$0,16(%ebp)
	jne	.Lab168
.Lab170:
	movl	$-1,%eax
	movl	20(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	cmpl	%eax,12(%ebp)
	ja	.Lab168
.Lab169:
.LN240:
	.stabn  68,0,757,.LN240-INT64_Mul		# line 757, column 18
	movl	24(%ebp),%eax
	movl	$0,(%eax) 
.LN241:
	.stabn  68,0,758,.LN241-INT64_Mul		# line 758, column 17
	movl	24(%ebp),%ebx
	movl	20(%ebp),%eax
	imull	12(%ebp),%eax 
	movl	%eax,4(%ebx) 
.LN242:
	.stabn  68,0,759,.LN242-INT64_Mul		# line 759, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN243:
	.stabn  68,0,760,.LN243-INT64_Mul		# line 760, column 5
	leave
	ret
.Lab168:
.LN244:
	.stabn  68,0,763,.LN244-INT64_Mul		# line 763, column 3
	pushl	28(%ebp)
	leal	-12(%ebp),%eax
	pushl	%eax
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_Abs
	addl	$16, %esp
.LN245:
	.stabn  68,0,764,.LN245-INT64_Mul		# line 764, column 3
	movl	28(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab172
.Lab173:
.LN246:
	.stabn  68,0,764,.LN246-INT64_Mul		# line 764, column 26
	leave
	ret
.Lab172:
.LN247:
	.stabn  68,0,765,.LN247-INT64_Mul		# line 765, column 3
	pushl	28(%ebp)
	leal	-20(%ebp),%eax
	pushl	%eax
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_Abs
	addl	$16, %esp
.LN248:
	.stabn  68,0,766,.LN248-INT64_Mul		# line 766, column 3
	movl	28(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab174
.Lab175:
.LN249:
	.stabn  68,0,766,.LN249-INT64_Mul		# line 766, column 26
	leave
	ret
.Lab174:
.LN250:
	.stabn  68,0,768,.LN250-INT64_Mul		# line 768, column 3
	pushl	28(%ebp)
	leal	-28(%ebp),%eax
	pushl	%eax
	leal	-12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_ToCard64
	addl	$16, %esp
.LN251:
	.stabn  68,0,769,.LN251-INT64_Mul		# line 769, column 3
	pushl	28(%ebp)
	leal	-36(%ebp),%eax
	pushl	%eax
	leal	-20(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_ToCard64
	addl	$16, %esp
.LN252:
	.stabn  68,0,771,.LN252-INT64_Mul		# line 771, column 3
	pushl	28(%ebp)
	leal	-44(%ebp),%eax
	pushl	%eax
	leal	-36(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-28(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Mul
	addl	$24, %esp
.LN253:
	.stabn  68,0,772,.LN253-INT64_Mul		# line 772, column 3
	movl	28(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab176
.Lab177:
.LN254:
	.stabn  68,0,772,.LN254-INT64_Mul		# line 772, column 26
	leave
	ret
.Lab176:
.LN255:
	.stabn  68,0,775,.LN255-INT64_Mul		# line 775, column 3
	cmpl	$0,8(%ebp)
	setl	%bl
	cmpl	$0,16(%ebp)
	setl	%al
	cmpb	%al,%bl
	je	.Lab180
.Lab179:
.LN256:
	.stabn  68,0,776,.LN256-INT64_Mul		# line 776, column 5
	cmpl	$-2147483648,-44(%ebp)
	ja	.Lab182
.Lab184:
	cmpl	$-2147483648,-44(%ebp)
	jne	.Lab183
.Lab185:
	cmpl	$0,-40(%ebp)
	je	.Lab183
.Lab182:
.LN257:
	.stabn  68,0,778,.LN257-INT64_Mul		# line 778, column 12
	movl	28(%ebp),%eax
	movb	$1,(%eax) 
.LN258:
	.stabn  68,0,779,.LN258-INT64_Mul		# line 779, column 7
	leave
	ret
	jmp	.Lab181
.Lab183:
.LN259:
	.stabn  68,0,781,.LN259-INT64_Mul		# line 781, column 7
	pushl	28(%ebp)
	pushl	24(%ebp)
	leal	-44(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_FromCard64
	addl	$16, %esp
.LN260:
	.stabn  68,0,782,.LN260-INT64_Mul		# line 782, column 7
	pushl	28(%ebp)
	pushl	24(%ebp)
	movl	24(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_Neg
	addl	$16, %esp
.Lab181:
	jmp	.Lab178
.Lab180:
.LN261:
	.stabn  68,0,785,.LN261-INT64_Mul		# line 785, column 5
	cmpl	$2147483647,-44(%ebp)
	jbe	.Lab188
.Lab187:
.LN262:
	.stabn  68,0,786,.LN262-INT64_Mul		# line 786, column 12
	movl	28(%ebp),%eax
	movb	$2,(%eax) 
.LN263:
	.stabn  68,0,787,.LN263-INT64_Mul		# line 787, column 7
	leave
	ret
	jmp	.Lab186
.Lab188:
.LN264:
	.stabn  68,0,789,.LN264-INT64_Mul		# line 789, column 7
	pushl	28(%ebp)
	pushl	24(%ebp)
	leal	-44(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_FromCard64
	addl	$16, %esp
.LN265:
	.stabn  68,0,790,.LN265-INT64_Mul		# line 790, column 12
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.Lab186:
.Lab178:
.LN266:
	.stabn  68,0,791,.LN266-INT64_Mul		# line 791, column 0
.LBE18:
	leave
	ret
	.Lab160 = 44
	.stabs "cardProd:22",128,0,8,-44
	.stabs "cardRight:22",128,0,8,-36
	.stabs "cardLeft:22",128,0,8,-28
	.stabs "absRight:21",128,0,8,-20
	.stabs "absLeft:21",128,0,8,-12
	.stabs "stat:v20",160,0,1,28
	.stabs "res:v21",160,0,8,24
	.stabs "right:p21",160,0,8,16
	.stabs "left:p21",160,0,8,8
	.stabn 192,0,0,.LBB18-INT64_Mul
	.stabn 224,0,0,.LBE18-INT64_Mul
	.stabs "INT64_Sub:F16",36,0,0,INT64_Sub
	.align 4
INT64_Sub:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab189, %esp
.LN267:
	.stabn  68,0,679,.LN267-INT64_Sub		# line 679, column 1
.LBB19:
.LN268:
	.stabn  68,0,681,.LN268-INT64_Sub		# line 681, column 3
	pushl	20(%ebp)
	pushl	12(%ebp)
	call	INT64_diffBorrowsLC
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab192
.Lab191:
.LN269:
	.stabn  68,0,682,.LN269-INT64_Sub		# line 682, column 15
	movl	$1,-16(%ebp) 
.LN270:
	.stabn  68,0,683,.LN270-INT64_Sub		# line 683, column 12
	movl	$-1,%ebx
	movl	20(%ebp),%eax
 	subl	12(%ebp),%eax 
 	subl	%eax,%ebx 
 	addl	$1,%ebx 
	movl	%ebx,-8(%ebp) 
	jmp	.Lab190
.Lab192:
.LN271:
	.stabn  68,0,685,.LN271-INT64_Sub		# line 685, column 15
	movl	$0,-16(%ebp) 
.LN272:
	.stabn  68,0,686,.LN272-INT64_Sub		# line 686, column 12
	movl	12(%ebp),%eax
 	subl	20(%ebp),%eax 
	movl	%eax,-8(%ebp) 
.Lab190:
.LN273:
	.stabn  68,0,690,.LN273-INT64_Sub		# line 690, column 3
	cmpl	$0,8(%ebp)
	jl	.Lab195
.Lab196:
	cmpl	$0,16(%ebp)
	jl	.Lab195
.Lab194:
.LN274:
	.stabn  68,0,691,.LN274-INT64_Sub		# line 691, column 13
	movl	8(%ebp),%eax
 	subl	16(%ebp),%eax 
 	subl	-16(%ebp),%eax 
	movl	%eax,-12(%ebp) 
	jmp	.Lab193
.Lab195:
.LN275:
	.stabn  68,0,694,.LN275-INT64_Sub		# line 694, column 3
	cmpl	$0,8(%ebp)
	jl	.Lab199
.Lab200:
	cmpl	$0,16(%ebp)
	jge	.Lab199
.Lab198:
.LN276:
	.stabn  68,0,695,.LN276-INT64_Sub		# line 695, column 5
	pushl	-16(%ebp)
	pushl	16(%ebp)
	pushl	8(%ebp)
	call	INT64_diffOverflowsLI
	addl	$12, %esp
	cmpb	$0,%al
	je	.Lab201
.Lab202:
.LN277:
	.stabn  68,0,696,.LN277-INT64_Sub		# line 696, column 12
	movl	28(%ebp),%eax
	movb	$2,(%eax) 
.LN278:
	.stabn  68,0,697,.LN278-INT64_Sub		# line 697, column 7
	leave
	ret
.Lab201:
.LN279:
	.stabn  68,0,699,.LN279-INT64_Sub		# line 699, column 13
	movl	8(%ebp),%eax
 	subl	16(%ebp),%eax 
 	subl	-16(%ebp),%eax 
	movl	%eax,-12(%ebp) 
	jmp	.Lab197
.Lab199:
.LN280:
	.stabn  68,0,702,.LN280-INT64_Sub		# line 702, column 3
	cmpl	$0,8(%ebp)
	jge	.Lab205
.Lab206:
	cmpl	$0,16(%ebp)
	jl	.Lab205
.Lab204:
.LN281:
	.stabn  68,0,703,.LN281-INT64_Sub		# line 703, column 5
	pushl	-16(%ebp)
	pushl	16(%ebp)
	pushl	8(%ebp)
	call	INT64_diffUnderflowsLI
	addl	$12, %esp
	cmpb	$0,%al
	je	.Lab207
.Lab208:
.LN282:
	.stabn  68,0,704,.LN282-INT64_Sub		# line 704, column 12
	movl	28(%ebp),%eax
	movb	$1,(%eax) 
.LN283:
	.stabn  68,0,705,.LN283-INT64_Sub		# line 705, column 7
	leave
	ret
.Lab207:
.LN284:
	.stabn  68,0,707,.LN284-INT64_Sub		# line 707, column 13
	movl	8(%ebp),%eax
 	subl	16(%ebp),%eax 
 	subl	-16(%ebp),%eax 
	movl	%eax,-12(%ebp) 
	jmp	.Lab203
.Lab205:
.LN285:
	.stabn  68,0,711,.LN285-INT64_Sub		# line 711, column 13
	movl	8(%ebp),%eax
 	subl	16(%ebp),%eax 
 	subl	-16(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.Lab203:
.Lab197:
.Lab193:
.LN286:
	.stabn  68,0,715,.LN286-INT64_Sub		# line 715, column 15
	movl	24(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN287:
	.stabn  68,0,716,.LN287-INT64_Sub		# line 716, column 16
	movl	24(%ebp),%ebx
	movl	-12(%ebp),%eax
	movl	%eax,(%ebx) 
.LN288:
	.stabn  68,0,717,.LN288-INT64_Sub		# line 717, column 8
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN289:
	.stabn  68,0,718,.LN289-INT64_Sub		# line 718, column 0
.LBE19:
	leave
	ret
	.Lab189 = 16
	.stabs "lowBorrow:4",128,0,4,-16
	.stabs "resHigh:7",128,0,4,-12
	.stabs "resLow:4",128,0,4,-8
	.stabs "stat:v20",160,0,1,28
	.stabs "res:v21",160,0,8,24
	.stabs "right:p21",160,0,8,16
	.stabs "left:p21",160,0,8,8
	.stabn 192,0,0,.LBB19-INT64_Sub
	.stabn 224,0,0,.LBE19-INT64_Sub
	.stabs "INT64_Dec:F16",36,0,0,INT64_Dec
	.align 4
INT64_Dec:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab209, %esp
.LN290:
	.stabn  68,0,652,.LN290-INT64_Dec		# line 652, column 1
.LBB20:
.LN291:
	.stabn  68,0,653,.LN291-INT64_Dec		# line 653, column 3
	movl	8(%ebp),%eax
	cmpl	$-2147483648,(%eax)
	jne	.Lab210
.Lab212:
	movl	8(%ebp),%eax
	cmpl	$0,4(%eax)
	jne	.Lab210
.Lab211:
.LN292:
	.stabn  68,0,654,.LN292-INT64_Dec		# line 654, column 10
	movl	12(%ebp),%eax
	movb	$1,(%eax) 
.LN293:
	.stabn  68,0,655,.LN293-INT64_Dec		# line 655, column 5
	leave
	ret
.Lab210:
.LN294:
	.stabn  68,0,658,.LN294-INT64_Dec		# line 658, column 3
	movl	8(%ebp),%eax
	cmpl	$0,4(%eax)
	jne	.Lab215
.Lab214:
.LN295:
	.stabn  68,0,659,.LN295-INT64_Dec		# line 659, column 15
	movl	8(%ebp),%eax
	movl	$-1,4(%eax) 
.LN296:
	.stabn  68,0,660,.LN296-INT64_Dec		# line 660, column 5
	movl	8(%ebp),%eax
	decl	(%eax) 
	jmp	.Lab213
.Lab215:
.LN297:
	.stabn  68,0,662,.LN297-INT64_Dec		# line 662, column 5
	movl	8(%ebp),%eax
	decl	4(%eax) 
.Lab213:
.LN298:
	.stabn  68,0,664,.LN298-INT64_Dec		# line 664, column 8
	movl	12(%ebp),%eax
	movb	$0,(%eax) 
.LN299:
	.stabn  68,0,665,.LN299-INT64_Dec		# line 665, column 0
.LBE20:
	leave
	ret
	.Lab209 = 4
	.stabs "stat:v20",160,0,1,12
	.stabs "i:v21",160,0,8,8
	.stabn 192,0,0,.LBB20-INT64_Dec
	.stabn 224,0,0,.LBE20-INT64_Dec
	.stabs "INT64_Add:F16",36,0,0,INT64_Add
	.align 4
INT64_Add:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab216, %esp
.LN300:
	.stabn  68,0,605,.LN300-INT64_Add		# line 605, column 1
.LBB21:
.LN301:
	.stabn  68,0,607,.LN301-INT64_Add		# line 607, column 3
	pushl	20(%ebp)
	pushl	12(%ebp)
	call	INT64_sumOverflowsLC
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab219
.Lab218:
.LN302:
	.stabn  68,0,608,.LN302-INT64_Add		# line 608, column 14
	movl	$1,-16(%ebp) 
.LN303:
	.stabn  68,0,609,.LN303-INT64_Add		# line 609, column 12
	movl	12(%ebp),%ebx
	movl	$-1,%eax
 	subl	20(%ebp),%eax 
 	subl	%eax,%ebx 
 	subl	$1,%ebx 
	movl	%ebx,-8(%ebp) 
	jmp	.Lab217
.Lab219:
.LN304:
	.stabn  68,0,611,.LN304-INT64_Add		# line 611, column 14
	movl	$0,-16(%ebp) 
.LN305:
	.stabn  68,0,612,.LN305-INT64_Add		# line 612, column 12
	movl	20(%ebp),%eax
 	addl	12(%ebp),%eax 
	movl	%eax,-8(%ebp) 
.Lab217:
.LN306:
	.stabn  68,0,616,.LN306-INT64_Add		# line 616, column 3
	cmpl	$0,8(%ebp)
	jl	.Lab222
.Lab223:
	cmpl	$0,16(%ebp)
	jl	.Lab222
.Lab221:
.LN307:
	.stabn  68,0,617,.LN307-INT64_Add		# line 617, column 5
	pushl	-16(%ebp)
	pushl	16(%ebp)
	pushl	8(%ebp)
	call	INT64_sumOverflowsLI
	addl	$12, %esp
	cmpb	$0,%al
	je	.Lab224
.Lab225:
.LN308:
	.stabn  68,0,618,.LN308-INT64_Add		# line 618, column 12
	movl	28(%ebp),%eax
	movb	$2,(%eax) 
.LN309:
	.stabn  68,0,619,.LN309-INT64_Add		# line 619, column 7
	leave
	ret
.Lab224:
.LN310:
	.stabn  68,0,621,.LN310-INT64_Add		# line 621, column 13
	movl	16(%ebp),%eax
 	addl	8(%ebp),%eax 
 	addl	-16(%ebp),%eax 
	movl	%eax,-12(%ebp) 
	jmp	.Lab220
.Lab222:
.LN311:
	.stabn  68,0,624,.LN311-INT64_Add		# line 624, column 3
	cmpl	$0,8(%ebp)
	jl	.Lab229
.Lab230:
	cmpl	$0,16(%ebp)
	jl	.Lab227
.Lab229:
	cmpl	$0,8(%ebp)
	jge	.Lab228
.Lab231:
	cmpl	$0,16(%ebp)
	jl	.Lab228
.Lab227:
.LN312:
	.stabn  68,0,626,.LN312-INT64_Add		# line 626, column 13
	movl	16(%ebp),%eax
 	addl	8(%ebp),%eax 
 	addl	-16(%ebp),%eax 
	movl	%eax,-12(%ebp) 
	jmp	.Lab226
.Lab228:
.LN313:
	.stabn  68,0,630,.LN313-INT64_Add		# line 630, column 5
	pushl	-16(%ebp)
	pushl	16(%ebp)
	pushl	8(%ebp)
	call	INT64_sumUnderflowsLI
	addl	$12, %esp
	cmpb	$0,%al
	je	.Lab232
.Lab233:
.LN314:
	.stabn  68,0,631,.LN314-INT64_Add		# line 631, column 12
	movl	28(%ebp),%eax
	movb	$1,(%eax) 
.LN315:
	.stabn  68,0,632,.LN315-INT64_Add		# line 632, column 7
	leave
	ret
.Lab232:
.LN316:
	.stabn  68,0,634,.LN316-INT64_Add		# line 634, column 13
	movl	16(%ebp),%eax
 	addl	8(%ebp),%eax 
 	addl	-16(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.Lab226:
.Lab220:
.LN317:
	.stabn  68,0,638,.LN317-INT64_Add		# line 638, column 15
	movl	24(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN318:
	.stabn  68,0,639,.LN318-INT64_Add		# line 639, column 16
	movl	24(%ebp),%ebx
	movl	-12(%ebp),%eax
	movl	%eax,(%ebx) 
.LN319:
	.stabn  68,0,640,.LN319-INT64_Add		# line 640, column 8
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN320:
	.stabn  68,0,641,.LN320-INT64_Add		# line 641, column 0
.LBE21:
	leave
	ret
	.Lab216 = 16
	.stabs "lowCarry:4",128,0,4,-16
	.stabs "resHigh:7",128,0,4,-12
	.stabs "resLow:4",128,0,4,-8
	.stabs "stat:v20",160,0,1,28
	.stabs "res:v21",160,0,8,24
	.stabs "right:p21",160,0,8,16
	.stabs "left:p21",160,0,8,8
	.stabn 192,0,0,.LBB21-INT64_Add
	.stabn 224,0,0,.LBE21-INT64_Add
	.stabs "INT64_Inc:F16",36,0,0,INT64_Inc
	.align 4
INT64_Inc:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab234, %esp
.LN321:
	.stabn  68,0,578,.LN321-INT64_Inc		# line 578, column 1
.LBB22:
.LN322:
	.stabn  68,0,579,.LN322-INT64_Inc		# line 579, column 3
	movl	8(%ebp),%eax
	cmpl	$2147483647,(%eax)
	jne	.Lab235
.Lab237:
	movl	8(%ebp),%eax
	cmpl	$-1,4(%eax)
	jne	.Lab235
.Lab236:
.LN323:
	.stabn  68,0,580,.LN323-INT64_Inc		# line 580, column 10
	movl	12(%ebp),%eax
	movb	$2,(%eax) 
.LN324:
	.stabn  68,0,581,.LN324-INT64_Inc		# line 581, column 5
	leave
	ret
.Lab235:
.LN325:
	.stabn  68,0,584,.LN325-INT64_Inc		# line 584, column 3
	movl	8(%ebp),%eax
	cmpl	$-1,4(%eax)
	jne	.Lab240
.Lab239:
.LN326:
	.stabn  68,0,585,.LN326-INT64_Inc		# line 585, column 15
	movl	8(%ebp),%eax
	movl	$0,4(%eax) 
.LN327:
	.stabn  68,0,586,.LN327-INT64_Inc		# line 586, column 5
	movl	8(%ebp),%eax
	incl	(%eax) 
	jmp	.Lab238
.Lab240:
.LN328:
	.stabn  68,0,588,.LN328-INT64_Inc		# line 588, column 5
	movl	8(%ebp),%eax
	incl	4(%eax) 
.Lab238:
.LN329:
	.stabn  68,0,590,.LN329-INT64_Inc		# line 590, column 8
	movl	12(%ebp),%eax
	movb	$0,(%eax) 
.LN330:
	.stabn  68,0,591,.LN330-INT64_Inc		# line 591, column 0
.LBE22:
	leave
	ret
	.Lab234 = 4
	.stabs "stat:v20",160,0,1,12
	.stabs "i:v21",160,0,8,8
	.stabn 192,0,0,.LBB22-INT64_Inc
	.stabn 224,0,0,.LBE22-INT64_Inc
	.stabs "INT64_Neg:F16",36,0,0,INT64_Neg
	.align 4
INT64_Neg:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab241, %esp
.LN331:
	.stabn  68,0,565,.LN331-INT64_Neg		# line 565, column 1
.LBB23:
.LN332:
	.stabn  68,0,566,.LN332-INT64_Neg		# line 566, column 3
	pushl	20(%ebp)
	pushl	16(%ebp)
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_TwosComplement
	addl	$16, %esp
.LN333:
	.stabn  68,0,567,.LN333-INT64_Neg		# line 567, column 0
.LBE23:
	leave
	ret
	.Lab241 = 4
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v21",160,0,8,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB23-INT64_Neg
	.stabn 224,0,0,.LBE23-INT64_Neg
	.stabs "INT64_Abs:F16",36,0,0,INT64_Abs
	.align 4
INT64_Abs:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab242, %esp
.LN334:
	.stabn  68,0,548,.LN334-INT64_Abs		# line 548, column 1
.LBB24:
.LN335:
	.stabn  68,0,549,.LN335-INT64_Abs		# line 549, column 3
	cmpl	$0,8(%ebp)
	jl	.Lab245
.Lab244:
.LN336:
	.stabn  68,0,550,.LN336-INT64_Abs		# line 550, column 9
	movl	16(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN337:
	.stabn  68,0,551,.LN337-INT64_Abs		# line 551, column 10
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
	jmp	.Lab243
.Lab245:
.LN338:
	.stabn  68,0,553,.LN338-INT64_Abs		# line 553, column 5
	pushl	20(%ebp)
	pushl	16(%ebp)
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_TwosComplement
	addl	$16, %esp
.Lab243:
.LN339:
	.stabn  68,0,554,.LN339-INT64_Abs		# line 554, column 0
.LBE24:
	leave
	ret
	.Lab242 = 4
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v21",160,0,8,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB24-INT64_Abs
	.stabn 224,0,0,.LBE24-INT64_Abs
	.stabs "INT64_lteq:F1",36,0,0,INT64_lteq
	.align 4
INT64_lteq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab246, %esp
.LN340:
	.stabn  68,0,535,.LN340-INT64_lteq		# line 535, column 1
.LBB25:
.LN341:
	.stabn  68,0,536,.LN341-INT64_lteq		# line 536, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jl	.Lab248
.Lab247:
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jne	.Lab249
.Lab250:
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	ja	.Lab249
.Lab248:
	movb	$1,-8(%ebp) 
	jmp	.Lab251
.Lab249:
	movb	$0,-8(%ebp) 
.Lab251:
	movb	-8(%ebp),%al
	leave
	ret
.LN342:
	.stabn  68,0,537,.LN342-INT64_lteq		# line 537, column 0
	call	ReturnErr_
.LBE25:
	leave
	ret
	.Lab246 = 8
	.stabs "right:p21",160,0,8,16
	.stabs "left:p21",160,0,8,8
	.stabn 192,0,0,.LBB25-INT64_lteq
	.stabn 224,0,0,.LBE25-INT64_lteq
	.stabs "INT64_lt:F1",36,0,0,INT64_lt
	.align 4
INT64_lt:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab252, %esp
.LN343:
	.stabn  68,0,522,.LN343-INT64_lt		# line 522, column 1
.LBB26:
.LN344:
	.stabn  68,0,523,.LN344-INT64_lt		# line 523, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jl	.Lab254
.Lab253:
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jne	.Lab255
.Lab256:
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	jae	.Lab255
.Lab254:
	movb	$1,-8(%ebp) 
	jmp	.Lab257
.Lab255:
	movb	$0,-8(%ebp) 
.Lab257:
	movb	-8(%ebp),%al
	leave
	ret
.LN345:
	.stabn  68,0,524,.LN345-INT64_lt		# line 524, column 0
	call	ReturnErr_
.LBE26:
	leave
	ret
	.Lab252 = 8
	.stabs "right:p21",160,0,8,16
	.stabs "left:p21",160,0,8,8
	.stabn 192,0,0,.LBB26-INT64_lt
	.stabn 224,0,0,.LBE26-INT64_lt
	.stabs "INT64_gteq:F1",36,0,0,INT64_gteq
	.align 4
INT64_gteq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab258, %esp
.LN346:
	.stabn  68,0,509,.LN346-INT64_gteq		# line 509, column 1
.LBB27:
.LN347:
	.stabn  68,0,510,.LN347-INT64_gteq		# line 510, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jg	.Lab260
.Lab259:
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jne	.Lab261
.Lab262:
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	jb	.Lab261
.Lab260:
	movb	$1,-8(%ebp) 
	jmp	.Lab263
.Lab261:
	movb	$0,-8(%ebp) 
.Lab263:
	movb	-8(%ebp),%al
	leave
	ret
.LN348:
	.stabn  68,0,511,.LN348-INT64_gteq		# line 511, column 0
	call	ReturnErr_
.LBE27:
	leave
	ret
	.Lab258 = 8
	.stabs "right:p21",160,0,8,16
	.stabs "left:p21",160,0,8,8
	.stabn 192,0,0,.LBB27-INT64_gteq
	.stabn 224,0,0,.LBE27-INT64_gteq
	.stabs "INT64_gt:F1",36,0,0,INT64_gt
	.align 4
INT64_gt:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab264, %esp
.LN349:
	.stabn  68,0,496,.LN349-INT64_gt		# line 496, column 1
.LBB28:
.LN350:
	.stabn  68,0,497,.LN350-INT64_gt		# line 497, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jg	.Lab266
.Lab265:
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jne	.Lab267
.Lab268:
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	jbe	.Lab267
.Lab266:
	movb	$1,-8(%ebp) 
	jmp	.Lab269
.Lab267:
	movb	$0,-8(%ebp) 
.Lab269:
	movb	-8(%ebp),%al
	leave
	ret
.LN351:
	.stabn  68,0,498,.LN351-INT64_gt		# line 498, column 0
	call	ReturnErr_
.LBE28:
	leave
	ret
	.Lab264 = 8
	.stabs "right:p21",160,0,8,16
	.stabs "left:p21",160,0,8,8
	.stabn 192,0,0,.LBB28-INT64_gt
	.stabn 224,0,0,.LBE28-INT64_gt
	.stabs "INT64_neq:F1",36,0,0,INT64_neq
	.align 4
INT64_neq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab270, %esp
.LN352:
	.stabn  68,0,484,.LN352-INT64_neq		# line 484, column 1
.LBB29:
.LN353:
	.stabn  68,0,485,.LN353-INT64_neq		# line 485, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jne	.Lab272
.Lab271:
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	je	.Lab273
.Lab272:
	movb	$1,-8(%ebp) 
	jmp	.Lab274
.Lab273:
	movb	$0,-8(%ebp) 
.Lab274:
	movb	-8(%ebp),%al
	leave
	ret
.LN354:
	.stabn  68,0,486,.LN354-INT64_neq		# line 486, column 0
	call	ReturnErr_
.LBE29:
	leave
	ret
	.Lab270 = 8
	.stabs "right:p21",160,0,8,16
	.stabs "left:p21",160,0,8,8
	.stabn 192,0,0,.LBB29-INT64_neq
	.stabn 224,0,0,.LBE29-INT64_neq
	.stabs "INT64_eq:F1",36,0,0,INT64_eq
	.align 4
INT64_eq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab275, %esp
.LN355:
	.stabn  68,0,472,.LN355-INT64_eq		# line 472, column 1
.LBB30:
.LN356:
	.stabn  68,0,473,.LN356-INT64_eq		# line 473, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jne	.Lab278
.Lab276:
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	jne	.Lab278
.Lab277:
	movb	$1,-8(%ebp) 
	jmp	.Lab279
.Lab278:
	movb	$0,-8(%ebp) 
.Lab279:
	movb	-8(%ebp),%al
	leave
	ret
.LN357:
	.stabn  68,0,474,.LN357-INT64_eq		# line 474, column 0
	call	ReturnErr_
.LBE30:
	leave
	ret
	.Lab275 = 8
	.stabs "right:p21",160,0,8,16
	.stabs "left:p21",160,0,8,8
	.stabn 192,0,0,.LBB30-INT64_eq
	.stabn 224,0,0,.LBE30-INT64_eq
	.stabs "INT64_odd:F1",36,0,0,INT64_odd
	.align 4
INT64_odd:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab280, %esp
.LN358:
	.stabn  68,0,460,.LN358-INT64_odd		# line 460, column 1
.LBB31:
.LN359:
	.stabn  68,0,461,.LN359-INT64_odd		# line 461, column 3
	movl	12(%ebp),%eax
	andl	$1,%eax
	leave
	ret
.LN360:
	.stabn  68,0,462,.LN360-INT64_odd		# line 462, column 0
	call	ReturnErr_
.LBE31:
	leave
	ret
	.Lab280 = 4
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB31-INT64_odd
	.stabn 224,0,0,.LBE31-INT64_odd
	.stabs "INT64_isMax:F1",36,0,0,INT64_isMax
	.align 4
INT64_isMax:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab281, %esp
.LN361:
	.stabn  68,0,448,.LN361-INT64_isMax		# line 448, column 1
.LBB32:
.LN362:
	.stabn  68,0,449,.LN362-INT64_isMax		# line 449, column 3
	cmpl	$2147483647,8(%ebp)
	jne	.Lab284
.Lab282:
	cmpl	$-1,12(%ebp)
	jne	.Lab284
.Lab283:
	movb	$1,-8(%ebp) 
	jmp	.Lab285
.Lab284:
	movb	$0,-8(%ebp) 
.Lab285:
	movb	-8(%ebp),%al
	leave
	ret
.LN363:
	.stabn  68,0,450,.LN363-INT64_isMax		# line 450, column 0
	call	ReturnErr_
.LBE32:
	leave
	ret
	.Lab281 = 8
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB32-INT64_isMax
	.stabn 224,0,0,.LBE32-INT64_isMax
	.stabs "INT64_isMin:F1",36,0,0,INT64_isMin
	.align 4
INT64_isMin:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab286, %esp
.LN364:
	.stabn  68,0,436,.LN364-INT64_isMin		# line 436, column 1
.LBB33:
.LN365:
	.stabn  68,0,437,.LN365-INT64_isMin		# line 437, column 3
	cmpl	$-2147483648,8(%ebp)
	jne	.Lab289
.Lab287:
	cmpl	$0,12(%ebp)
	jne	.Lab289
.Lab288:
	movb	$1,-8(%ebp) 
	jmp	.Lab290
.Lab289:
	movb	$0,-8(%ebp) 
.Lab290:
	movb	-8(%ebp),%al
	leave
	ret
.LN366:
	.stabn  68,0,438,.LN366-INT64_isMin		# line 438, column 0
	call	ReturnErr_
.LBE33:
	leave
	ret
	.Lab286 = 8
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB33-INT64_isMin
	.stabn 224,0,0,.LBE33-INT64_isMin
	.stabs "INT64_isOne:F1",36,0,0,INT64_isOne
	.align 4
INT64_isOne:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab291, %esp
.LN367:
	.stabn  68,0,424,.LN367-INT64_isOne		# line 424, column 1
.LBB34:
.LN368:
	.stabn  68,0,425,.LN368-INT64_isOne		# line 425, column 3
	cmpl	$0,8(%ebp)
	jne	.Lab294
.Lab292:
	cmpl	$1,12(%ebp)
	jne	.Lab294
.Lab293:
	movb	$1,-8(%ebp) 
	jmp	.Lab295
.Lab294:
	movb	$0,-8(%ebp) 
.Lab295:
	movb	-8(%ebp),%al
	leave
	ret
.LN369:
	.stabn  68,0,426,.LN369-INT64_isOne		# line 426, column 0
	call	ReturnErr_
.LBE34:
	leave
	ret
	.Lab291 = 8
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB34-INT64_isOne
	.stabn 224,0,0,.LBE34-INT64_isOne
	.stabs "INT64_isZero:F1",36,0,0,INT64_isZero
	.align 4
INT64_isZero:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab296, %esp
.LN370:
	.stabn  68,0,412,.LN370-INT64_isZero		# line 412, column 1
.LBB35:
.LN371:
	.stabn  68,0,413,.LN371-INT64_isZero		# line 413, column 3
	cmpl	$0,8(%ebp)
	jne	.Lab299
.Lab297:
	cmpl	$0,12(%ebp)
	jne	.Lab299
.Lab298:
	movb	$1,-8(%ebp) 
	jmp	.Lab300
.Lab299:
	movb	$0,-8(%ebp) 
.Lab300:
	movb	-8(%ebp),%al
	leave
	ret
.LN372:
	.stabn  68,0,414,.LN372-INT64_isZero		# line 414, column 0
	call	ReturnErr_
.LBE35:
	leave
	ret
	.Lab296 = 8
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB35-INT64_isZero
	.stabn 224,0,0,.LBE35-INT64_isZero
	.stabs "INT64_ToString:F16",36,0,0,INT64_ToString
	.align 4
INT64_ToString:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab301, %esp
.LN373:
	.stabn  68,0,340,.LN373-INT64_ToString		# line 340, column 1
.LBB36:
.LN374:
	.stabn  68,0,342,.LN374-INT64_ToString		# line 342, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isMin
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab302
.Lab303:
.LN375:
	.stabn  68,0,343,.LN375-INT64_ToString		# line 343, column 5
	cmpl	$21,20(%ebp)
	jae	.Lab304
.Lab305:
.LN376:
	.stabn  68,0,344,.LN376-INT64_ToString		# line 344, column 12
	movl	24(%ebp),%eax
	movb	$4,(%eax) 
.LN377:
	.stabn  68,0,345,.LN377-INT64_ToString		# line 345, column 7
	leave
	ret
.Lab304:
.LN378:
	.stabn  68,0,347,.LN378-INT64_ToString		# line 347, column 5
	pushl	20(%ebp)
	pushl	16(%ebp)
	call	INT64_AssignMinIntStr
	addl	$8, %esp
.LN379:
	.stabn  68,0,348,.LN379-INT64_ToString		# line 348, column 10
	movl	24(%ebp),%eax
	movb	$0,(%eax) 
.LN380:
	.stabn  68,0,349,.LN380-INT64_ToString		# line 349, column 5
	leave
	ret
.Lab302:
.LN381:
	.stabn  68,0,353,.LN381-INT64_ToString		# line 353, column 3
	pushl	24(%ebp)
	leal	-20(%ebp),%eax
	pushl	%eax
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_Abs
	addl	$16, %esp
.LN382:
	.stabn  68,0,354,.LN382-INT64_ToString		# line 354, column 3
	pushl	24(%ebp)
	leal	-36(%ebp),%eax
	pushl	%eax
	leal	-20(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_ToCard64
	addl	$16, %esp
.LN383:
	.stabn  68,0,357,.LN383-INT64_ToString		# line 357, column 9
	leal	-36(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_digitCount
	addl	$8, %esp
	movl	%eax,-8(%ebp) 
.LN384:
	.stabn  68,0,358,.LN384-INT64_ToString		# line 358, column 12
	movl	$0,-12(%ebp) 
.LN385:
	.stabn  68,0,361,.LN385-INT64_ToString		# line 361, column 3
	cmpl	$0,8(%ebp)
	jge	.Lab306
.Lab307:
.LN386:
	.stabn  68,0,362,.LN386-INT64_ToString		# line 362, column 5
	incl	-12(%ebp) 
.LN387:
	.stabn  68,0,363,.LN387-INT64_ToString		# line 363, column 5
	incl	-8(%ebp) 
.Lab306:
.LN388:
	.stabn  68,0,367,.LN388-INT64_ToString		# line 367, column 3
	movl	20(%ebp),%eax
	cmpl	-8(%ebp),%eax
	jae	.Lab308
.Lab309:
.LN389:
	.stabn  68,0,368,.LN389-INT64_ToString		# line 368, column 10
	movl	24(%ebp),%eax
	movb	$4,(%eax) 
.LN390:
	.stabn  68,0,369,.LN390-INT64_ToString		# line 369, column 5
	leave
	ret
.Lab308:
.LN391:
	.stabn  68,0,373,.LN391-INT64_ToString		# line 373, column 10
	movl	16(%ebp),%eax
	movb	$0,1(%eax) 
.LN392:
	.stabn  68,0,374,.LN392-INT64_ToString		# line 374, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isZero
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab312
.Lab311:
.LN393:
	.stabn  68,0,375,.LN393-INT64_ToString		# line 375, column 12
	movl	16(%ebp),%eax
	movb	$48,(%eax) 
.LN394:
	.stabn  68,0,376,.LN394-INT64_ToString		# line 376, column 10
	movl	24(%ebp),%eax
	movb	$0,(%eax) 
.LN395:
	.stabn  68,0,377,.LN395-INT64_ToString		# line 377, column 5
	leave
	ret
	jmp	.Lab310
.Lab312:
.LN396:
	.stabn  68,0,378,.LN396-INT64_ToString		# line 378, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isOne
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab313
.Lab314:
.LN397:
	.stabn  68,0,379,.LN397-INT64_ToString		# line 379, column 12
	movl	16(%ebp),%eax
	movb	$49,(%eax) 
.LN398:
	.stabn  68,0,380,.LN398-INT64_ToString		# line 380, column 10
	movl	24(%ebp),%eax
	movb	$0,(%eax) 
.LN399:
	.stabn  68,0,381,.LN399-INT64_ToString		# line 381, column 5
	leave
	ret
.Lab313:
.Lab310:
.LN400:
	.stabn  68,0,384,.LN400-INT64_ToString		# line 384, column 16
	movl	$0,-28(%ebp) 
.LN401:
	.stabn  68,0,385,.LN401-INT64_ToString		# line 385, column 15
	movl	$10,-24(%ebp) 
.LN402:
	.stabn  68,0,388,.LN402-INT64_ToString		# line 388, column 14
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	$0,(%eax) 
	jmp	.Lab315
.Lab316:
.LN403:
	.stabn  68,0,392,.LN403-INT64_ToString		# line 392, column 5
	decl	-8(%ebp) 
.LN404:
	.stabn  68,0,393,.LN404-INT64_ToString		# line 393, column 5
	pushl	24(%ebp)
	leal	-44(%ebp),%eax
	pushl	%eax
	leal	-28(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-36(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Mod
	addl	$24, %esp
.LN405:
	.stabn  68,0,394,.LN405-INT64_ToString		# line 394, column 5
	pushl	24(%ebp)
	leal	-36(%ebp),%eax
	pushl	%eax
	leal	-28(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-36(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Div
	addl	$24, %esp
.LN406:
	.stabn  68,0,395,.LN406-INT64_ToString		# line 395, column 16
	movl	-8(%ebp),%ebx
 	addl	16(%ebp),%ebx 
	movl	-40(%ebp),%eax
 	addl	$48,%eax 
	movb	%al,(%ebx) 
.Lab315:
.LN407:
	.stabn  68,0,391,.LN407-INT64_ToString		# line 391, column 15
	movl	-8(%ebp),%eax
	cmpl	-12(%ebp),%eax
	ja	.Lab316
.Lab317:
.LN408:
	.stabn  68,0,399,.LN408-INT64_ToString		# line 399, column 3
	cmpl	$0,8(%ebp)
	jge	.Lab318
.Lab319:
.LN409:
	.stabn  68,0,400,.LN409-INT64_ToString		# line 400, column 12
	movl	16(%ebp),%eax
	movb	$45,(%eax) 
.Lab318:
.LN410:
	.stabn  68,0,401,.LN410-INT64_ToString		# line 401, column 0
.LBE36:
	leave
	ret
	.Lab301 = 44
	.stabs "digitVal:22",128,0,8,-44
	.stabs "rem:22",128,0,8,-36
	.stabs "ten:22",128,0,8,-28
	.stabs "magnitude:21",128,0,8,-20
	.stabs "minIndex:4",128,0,4,-12
	.stabs "index:4",128,0,4,-8
	.stabs "stat:v20",160,0,1,24
	.stabs "res:p23=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB36-INT64_ToString
	.stabn 224,0,0,.LBE36-INT64_ToString
	.stabs "INT64_ToLongInt:F16",36,0,0,INT64_ToLongInt
	.align 4
INT64_ToLongInt:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab320, %esp
.LN411:
	.stabn  68,0,295,.LN411-INT64_ToLongInt		# line 295, column 1
.LBB37:
.LN412:
	.stabn  68,0,296,.LN412-INT64_ToLongInt		# line 296, column 3
	cmpl	$0,8(%ebp)
	jle	.Lab323
.Lab322:
.LN413:
	.stabn  68,0,297,.LN413-INT64_ToLongInt		# line 297, column 10
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN414:
	.stabn  68,0,298,.LN414-INT64_ToLongInt		# line 298, column 5
	leave
	ret
	jmp	.Lab321
.Lab323:
.LN415:
	.stabn  68,0,299,.LN415-INT64_ToLongInt		# line 299, column 3
	cmpl	$0,8(%ebp)
	jne	.Lab326
.Lab325:
.LN416:
	.stabn  68,0,300,.LN416-INT64_ToLongInt		# line 300, column 5
	cmpl	$2147483647,12(%ebp)
	jbe	.Lab329
.Lab328:
.LN417:
	.stabn  68,0,301,.LN417-INT64_ToLongInt		# line 301, column 12
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN418:
	.stabn  68,0,302,.LN418-INT64_ToLongInt		# line 302, column 7
	leave
	ret
	jmp	.Lab327
.Lab329:
.LN419:
	.stabn  68,0,304,.LN419-INT64_ToLongInt		# line 304, column 11
	movl	16(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	%eax,(%ebx) 
.LN420:
	.stabn  68,0,305,.LN420-INT64_ToLongInt		# line 305, column 12
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.Lab327:
	jmp	.Lab324
.Lab326:
.LN421:
	.stabn  68,0,307,.LN421-INT64_ToLongInt		# line 307, column 3
	cmpl	$-1,8(%ebp)
	jne	.Lab332
.Lab331:
.LN422:
	.stabn  68,0,308,.LN422-INT64_ToLongInt		# line 308, column 5
	cmpl	$0,12(%ebp)
	jne	.Lab335
.Lab334:
.LN423:
	.stabn  68,0,309,.LN423-INT64_ToLongInt		# line 309, column 12
	movl	20(%ebp),%eax
	movb	$1,(%eax) 
.LN424:
	.stabn  68,0,310,.LN424-INT64_ToLongInt		# line 310, column 7
	leave
	ret
	jmp	.Lab333
.Lab335:
.LN425:
	.stabn  68,0,312,.LN425-INT64_ToLongInt		# line 312, column 17
	movl	$-1,%eax
 	subl	12(%ebp),%eax 
 	addl	$1,%eax 
	movl	%eax,-8(%ebp) 
.LN426:
	.stabn  68,0,313,.LN426-INT64_ToLongInt		# line 313, column 7
	cmpl	$-2147483648,-8(%ebp)
	jbe	.Lab338
.Lab337:
.LN427:
	.stabn  68,0,314,.LN427-INT64_ToLongInt		# line 314, column 14
	movl	20(%ebp),%eax
	movb	$1,(%eax) 
.LN428:
	.stabn  68,0,315,.LN428-INT64_ToLongInt		# line 315, column 9
	leave
	ret
	jmp	.Lab336
.Lab338:
.LN429:
	.stabn  68,0,317,.LN429-INT64_ToLongInt		# line 317, column 13
	movl	16(%ebp),%ebx
	movl	-8(%ebp),%eax
	negl	%eax
	movl	%eax,(%ebx) 
.LN430:
	.stabn  68,0,318,.LN430-INT64_ToLongInt		# line 318, column 14
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.Lab336:
.Lab333:
	jmp	.Lab330
.Lab332:
.LN431:
	.stabn  68,0,322,.LN431-INT64_ToLongInt		# line 322, column 10
	movl	20(%ebp),%eax
	movb	$1,(%eax) 
.LN432:
	.stabn  68,0,323,.LN432-INT64_ToLongInt		# line 323, column 5
	leave
	ret
.Lab330:
.Lab324:
.Lab321:
.LN433:
	.stabn  68,0,324,.LN433-INT64_ToLongInt		# line 324, column 0
.LBE37:
	leave
	ret
	.Lab320 = 8
	.stabs "magnitude:4",128,0,4,-8
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v7",160,0,4,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB37-INT64_ToLongInt
	.stabn 224,0,0,.LBE37-INT64_ToLongInt
	.stabs "INT64_ToInt:F16",36,0,0,INT64_ToInt
	.align 4
INT64_ToInt:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab339, %esp
.LN434:
	.stabn  68,0,253,.LN434-INT64_ToInt		# line 253, column 1
.LBB38:
.LN435:
	.stabn  68,0,254,.LN435-INT64_ToInt		# line 254, column 3
	cmpl	$0,8(%ebp)
	jle	.Lab342
.Lab341:
.LN436:
	.stabn  68,0,255,.LN436-INT64_ToInt		# line 255, column 10
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN437:
	.stabn  68,0,256,.LN437-INT64_ToInt		# line 256, column 5
	leave
	ret
	jmp	.Lab340
.Lab342:
.LN438:
	.stabn  68,0,257,.LN438-INT64_ToInt		# line 257, column 3
	cmpl	$0,8(%ebp)
	jne	.Lab345
.Lab344:
.LN439:
	.stabn  68,0,258,.LN439-INT64_ToInt		# line 258, column 5
	cmpl	$2147483647,12(%ebp)
	jbe	.Lab348
.Lab347:
.LN440:
	.stabn  68,0,259,.LN440-INT64_ToInt		# line 259, column 12
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN441:
	.stabn  68,0,260,.LN441-INT64_ToInt		# line 260, column 7
	leave
	ret
	jmp	.Lab346
.Lab348:
.LN442:
	.stabn  68,0,262,.LN442-INT64_ToInt		# line 262, column 11
	movl	16(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	%eax,(%ebx) 
.LN443:
	.stabn  68,0,263,.LN443-INT64_ToInt		# line 263, column 12
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.Lab346:
	jmp	.Lab343
.Lab345:
.LN444:
	.stabn  68,0,265,.LN444-INT64_ToInt		# line 265, column 3
	cmpl	$-1,8(%ebp)
	jne	.Lab351
.Lab350:
.LN445:
	.stabn  68,0,266,.LN445-INT64_ToInt		# line 266, column 5
	cmpl	$0,12(%ebp)
	jne	.Lab354
.Lab353:
.LN446:
	.stabn  68,0,267,.LN446-INT64_ToInt		# line 267, column 12
	movl	20(%ebp),%eax
	movb	$1,(%eax) 
.LN447:
	.stabn  68,0,268,.LN447-INT64_ToInt		# line 268, column 7
	leave
	ret
	jmp	.Lab352
.Lab354:
.LN448:
	.stabn  68,0,270,.LN448-INT64_ToInt		# line 270, column 17
	movl	$-1,%eax
 	subl	12(%ebp),%eax 
 	addl	$1,%eax 
	movl	%eax,-8(%ebp) 
.LN449:
	.stabn  68,0,271,.LN449-INT64_ToInt		# line 271, column 7
	cmpl	$-2147483648,-8(%ebp)
	jbe	.Lab357
.Lab356:
.LN450:
	.stabn  68,0,272,.LN450-INT64_ToInt		# line 272, column 14
	movl	20(%ebp),%eax
	movb	$1,(%eax) 
.LN451:
	.stabn  68,0,273,.LN451-INT64_ToInt		# line 273, column 9
	leave
	ret
	jmp	.Lab355
.Lab357:
.LN452:
	.stabn  68,0,275,.LN452-INT64_ToInt		# line 275, column 13
	movl	16(%ebp),%ebx
	movl	-8(%ebp),%eax
	negl	%eax
	movl	%eax,(%ebx) 
.LN453:
	.stabn  68,0,276,.LN453-INT64_ToInt		# line 276, column 14
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.Lab355:
.Lab352:
	jmp	.Lab349
.Lab351:
.LN454:
	.stabn  68,0,280,.LN454-INT64_ToInt		# line 280, column 10
	movl	20(%ebp),%eax
	movb	$1,(%eax) 
.LN455:
	.stabn  68,0,281,.LN455-INT64_ToInt		# line 281, column 5
	leave
	ret
.Lab349:
.Lab343:
.Lab340:
.LN456:
	.stabn  68,0,282,.LN456-INT64_ToInt		# line 282, column 0
.LBE38:
	leave
	ret
	.Lab339 = 8
	.stabs "magnitude:4",128,0,4,-8
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v7",160,0,4,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB38-INT64_ToInt
	.stabn 224,0,0,.LBE38-INT64_ToInt
	.stabs "INT64_ToCard64:F16",36,0,0,INT64_ToCard64
	.align 4
INT64_ToCard64:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab358, %esp
.LN457:
	.stabn  68,0,229,.LN457-INT64_ToCard64		# line 229, column 1
.LBB39:
.LN458:
	.stabn  68,0,231,.LN458-INT64_ToCard64		# line 231, column 3
	cmpl	$0,8(%ebp)
	jge	.Lab361
.Lab360:
.LN459:
	.stabn  68,0,232,.LN459-INT64_ToCard64		# line 232, column 10
	movl	20(%ebp),%eax
	movb	$1,(%eax) 
.LN460:
	.stabn  68,0,233,.LN460-INT64_ToCard64		# line 233, column 18
	movl	16(%ebp),%eax
	movl	$0,(%eax) 
.LN461:
	.stabn  68,0,234,.LN461-INT64_ToCard64		# line 234, column 17
	movl	16(%ebp),%eax
	movl	$0,4(%eax) 
.LN462:
	.stabn  68,0,235,.LN462-INT64_ToCard64		# line 235, column 5
	leave
	ret
	jmp	.Lab359
.Lab361:
.LN463:
	.stabn  68,0,237,.LN463-INT64_ToCard64		# line 237, column 18
	movl	16(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	%eax,(%ebx) 
.LN464:
	.stabn  68,0,238,.LN464-INT64_ToCard64		# line 238, column 17
	movl	16(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN465:
	.stabn  68,0,239,.LN465-INT64_ToCard64		# line 239, column 10
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.Lab359:
.LN466:
	.stabn  68,0,240,.LN466-INT64_ToCard64		# line 240, column 0
.LBE39:
	leave
	ret
	.Lab358 = 4
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v22",160,0,8,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB39-INT64_ToCard64
	.stabn 224,0,0,.LBE39-INT64_ToCard64
	.stabs "INT64_ToLongCard:F16",36,0,0,INT64_ToLongCard
	.align 4
INT64_ToLongCard:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab362, %esp
.LN467:
	.stabn  68,0,208,.LN467-INT64_ToLongCard		# line 208, column 1
.LBB40:
.LN468:
	.stabn  68,0,209,.LN468-INT64_ToLongCard		# line 209, column 3
	cmpl	$0,8(%ebp)
	jle	.Lab365
.Lab364:
.LN469:
	.stabn  68,0,210,.LN469-INT64_ToLongCard		# line 210, column 10
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN470:
	.stabn  68,0,211,.LN470-INT64_ToLongCard		# line 211, column 5
	leave
	ret
	jmp	.Lab363
.Lab365:
.LN471:
	.stabn  68,0,212,.LN471-INT64_ToLongCard		# line 212, column 3
	cmpl	$0,8(%ebp)
	jne	.Lab368
.Lab367:
.LN472:
	.stabn  68,0,213,.LN472-INT64_ToLongCard		# line 213, column 9
	movl	16(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	%eax,(%ebx) 
.LN473:
	.stabn  68,0,214,.LN473-INT64_ToLongCard		# line 214, column 10
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
	jmp	.Lab366
.Lab368:
.LN474:
	.stabn  68,0,216,.LN474-INT64_ToLongCard		# line 216, column 10
	movl	20(%ebp),%eax
	movb	$1,(%eax) 
.LN475:
	.stabn  68,0,217,.LN475-INT64_ToLongCard		# line 217, column 5
	leave
	ret
.Lab366:
.Lab363:
.LN476:
	.stabn  68,0,218,.LN476-INT64_ToLongCard		# line 218, column 0
.LBE40:
	leave
	ret
	.Lab362 = 4
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v4",160,0,4,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB40-INT64_ToLongCard
	.stabn 224,0,0,.LBE40-INT64_ToLongCard
	.stabs "INT64_ToCard:F16",36,0,0,INT64_ToCard
	.align 4
INT64_ToCard:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab369, %esp
.LN477:
	.stabn  68,0,182,.LN477-INT64_ToCard		# line 182, column 1
.LBB41:
.LN478:
	.stabn  68,0,183,.LN478-INT64_ToCard		# line 183, column 3
	cmpl	$0,8(%ebp)
	jle	.Lab372
.Lab371:
.LN479:
	.stabn  68,0,184,.LN479-INT64_ToCard		# line 184, column 10
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN480:
	.stabn  68,0,185,.LN480-INT64_ToCard		# line 185, column 5
	leave
	ret
	jmp	.Lab370
.Lab372:
.LN481:
	.stabn  68,0,186,.LN481-INT64_ToCard		# line 186, column 3
	cmpl	$0,8(%ebp)
	jne	.Lab375
.Lab374:
.LN482:
	.stabn  68,0,187,.LN482-INT64_ToCard		# line 187, column 5
	cmpl	$-1,12(%ebp)
	jbe	.Lab378
.Lab377:
.LN483:
	.stabn  68,0,188,.LN483-INT64_ToCard		# line 188, column 12
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN484:
	.stabn  68,0,189,.LN484-INT64_ToCard		# line 189, column 7
	leave
	ret
	jmp	.Lab376
.Lab378:
.LN485:
	.stabn  68,0,191,.LN485-INT64_ToCard		# line 191, column 11
	movl	16(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	%eax,(%ebx) 
.LN486:
	.stabn  68,0,192,.LN486-INT64_ToCard		# line 192, column 12
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.Lab376:
	jmp	.Lab373
.Lab375:
.LN487:
	.stabn  68,0,195,.LN487-INT64_ToCard		# line 195, column 10
	movl	20(%ebp),%eax
	movb	$1,(%eax) 
.LN488:
	.stabn  68,0,196,.LN488-INT64_ToCard		# line 196, column 5
	leave
	ret
.Lab373:
.Lab370:
.LN489:
	.stabn  68,0,197,.LN489-INT64_ToCard		# line 197, column 0
.LBE41:
	leave
	ret
	.Lab369 = 4
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v4",160,0,4,16
	.stabs "i:p21",160,0,8,8
	.stabn 192,0,0,.LBB41-INT64_ToCard
	.stabn 224,0,0,.LBE41-INT64_ToCard
	.stabs "INT64_FromLongInt:F16",36,0,0,INT64_FromLongInt
	.align 4
INT64_FromLongInt:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab379, %esp
.LN490:
	.stabn  68,0,158,.LN490-INT64_FromLongInt		# line 158, column 1
.LBB42:
.LN491:
	.stabn  68,0,159,.LN491-INT64_FromLongInt		# line 159, column 3
	cmpl	$-2147483648,8(%ebp)
	jne	.Lab380
.Lab381:
.LN492:
	.stabn  68,0,160,.LN492-INT64_FromLongInt		# line 160, column 18
	movl	12(%ebp),%eax
	movl	$-1,(%eax) 
.LN493:
	.stabn  68,0,161,.LN493-INT64_FromLongInt		# line 161, column 17
	movl	12(%ebp),%eax
	movl	$-2147483648,4(%eax) 
.LN494:
	.stabn  68,0,162,.LN494-INT64_FromLongInt		# line 162, column 5
	leave
	ret
.Lab380:
.LN495:
	.stabn  68,0,165,.LN495-INT64_FromLongInt		# line 165, column 16
	movl	12(%ebp),%eax
	movl	$0,(%eax) 
.LN496:
	.stabn  68,0,166,.LN496-INT64_FromLongInt		# line 166, column 3
	cmpl	$0,8(%ebp)
	jl	.Lab384
.Lab383:
.LN497:
	.stabn  68,0,167,.LN497-INT64_FromLongInt		# line 167, column 17
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	%eax,4(%ebx) 
	jmp	.Lab382
.Lab384:
.LN498:
	.stabn  68,0,169,.LN498-INT64_FromLongInt		# line 169, column 17
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	cmpl	$0,%eax
	jg	.Lab385
	negl	%eax
.Lab385:
	movl	%eax,4(%ebx) 
.LN499:
	.stabn  68,0,170,.LN499-INT64_FromLongInt		# line 170, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	12(%ebp)
	movl	12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_TwosComplement
	addl	$16, %esp
.Lab382:
.LN500:
	.stabn  68,0,171,.LN500-INT64_FromLongInt		# line 171, column 0
.LBE42:
	leave
	ret
	.Lab379 = 8
	.stabs "ignore:20",128,0,1,-5
	.stabs "res:v21",160,0,8,12
	.stabs "i:p7",160,0,4,8
	.stabn 192,0,0,.LBB42-INT64_FromLongInt
	.stabn 224,0,0,.LBE42-INT64_FromLongInt
	.stabs "INT64_FromInt:F16",36,0,0,INT64_FromInt
	.align 4
INT64_FromInt:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab386, %esp
.LN501:
	.stabn  68,0,132,.LN501-INT64_FromInt		# line 132, column 1
.LBB43:
.LN502:
	.stabn  68,0,133,.LN502-INT64_FromInt		# line 133, column 3
	cmpl	$-2147483648,8(%ebp)
	jne	.Lab387
.Lab388:
.LN503:
	.stabn  68,0,134,.LN503-INT64_FromInt		# line 134, column 18
	movl	12(%ebp),%eax
	movl	$-1,(%eax) 
.LN504:
	.stabn  68,0,136,.LN504-INT64_FromInt		# line 136, column 17
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN505:
	.stabn  68,0,137,.LN505-INT64_FromInt		# line 137, column 5
	leave
	ret
.Lab387:
.LN506:
	.stabn  68,0,140,.LN506-INT64_FromInt		# line 140, column 16
	movl	12(%ebp),%eax
	movl	$0,(%eax) 
.LN507:
	.stabn  68,0,141,.LN507-INT64_FromInt		# line 141, column 3
	cmpl	$0,8(%ebp)
	jl	.Lab391
.Lab390:
.LN508:
	.stabn  68,0,142,.LN508-INT64_FromInt		# line 142, column 17
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	%eax,4(%ebx) 
	jmp	.Lab389
.Lab391:
.LN509:
	.stabn  68,0,144,.LN509-INT64_FromInt		# line 144, column 17
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	cmpl	$0,%eax
	jg	.Lab392
	negl	%eax
.Lab392:
	movl	%eax,4(%ebx) 
.LN510:
	.stabn  68,0,145,.LN510-INT64_FromInt		# line 145, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	12(%ebp)
	movl	12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_TwosComplement
	addl	$16, %esp
.Lab389:
.LN511:
	.stabn  68,0,146,.LN511-INT64_FromInt		# line 146, column 0
.LBE43:
	leave
	ret
	.Lab386 = 8
	.stabs "ignore:20",128,0,1,-5
	.stabs "res:v21",160,0,8,12
	.stabs "i:p7",160,0,4,8
	.stabn 192,0,0,.LBB43-INT64_FromInt
	.stabn 224,0,0,.LBE43-INT64_FromInt
	.stabs "INT64_FromCard64:F16",36,0,0,INT64_FromCard64
	.align 4
INT64_FromCard64:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab393, %esp
.LN512:
	.stabn  68,0,109,.LN512-INT64_FromCard64		# line 109, column 1
.LBB44:
.LN513:
	.stabn  68,0,111,.LN513-INT64_FromCard64		# line 111, column 3
	cmpl	$2147483647,8(%ebp)
	jbe	.Lab396
.Lab395:
.LN514:
	.stabn  68,0,112,.LN514-INT64_FromCard64		# line 112, column 10
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN515:
	.stabn  68,0,113,.LN515-INT64_FromCard64		# line 113, column 18
	movl	16(%ebp),%eax
	movl	$0,(%eax) 
.LN516:
	.stabn  68,0,114,.LN516-INT64_FromCard64		# line 114, column 17
	movl	16(%ebp),%eax
	movl	$0,4(%eax) 
.LN517:
	.stabn  68,0,115,.LN517-INT64_FromCard64		# line 115, column 5
	leave
	ret
	jmp	.Lab394
.Lab396:
.LN518:
	.stabn  68,0,117,.LN518-INT64_FromCard64		# line 117, column 18
	movl	16(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	%eax,(%ebx) 
.LN519:
	.stabn  68,0,118,.LN519-INT64_FromCard64		# line 118, column 17
	movl	16(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN520:
	.stabn  68,0,119,.LN520-INT64_FromCard64		# line 119, column 10
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.Lab394:
.LN521:
	.stabn  68,0,120,.LN521-INT64_FromCard64		# line 120, column 0
.LBE44:
	leave
	ret
	.Lab393 = 4
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v21",160,0,8,16
	.stabs "n:p22",160,0,8,8
	.stabn 192,0,0,.LBB44-INT64_FromCard64
	.stabn 224,0,0,.LBE44-INT64_FromCard64
	.stabs "INT64_FromLongCard:F16",36,0,0,INT64_FromLongCard
	.align 4
INT64_FromLongCard:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab397, %esp
.LN522:
	.stabn  68,0,97,.LN522-INT64_FromLongCard		# line 97, column 1
.LBB45:
.LN523:
	.stabn  68,0,98,.LN523-INT64_FromLongCard		# line 98, column 16
	movl	12(%ebp),%eax
	movl	$0,(%eax) 
.LN524:
	.stabn  68,0,99,.LN524-INT64_FromLongCard		# line 99, column 15
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN525:
	.stabn  68,0,100,.LN525-INT64_FromLongCard		# line 100, column 0
.LBE45:
	leave
	ret
	.Lab397 = 4
	.stabs "res:v21",160,0,8,12
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB45-INT64_FromLongCard
	.stabn 224,0,0,.LBE45-INT64_FromLongCard
	.stabs "INT64_FromCard:F16",36,0,0,INT64_FromCard
	.align 4
INT64_FromCard:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab398, %esp
.LN526:
	.stabn  68,0,84,.LN526-INT64_FromCard		# line 84, column 1
.LBB46:
.LN527:
	.stabn  68,0,85,.LN527-INT64_FromCard		# line 85, column 16
	movl	12(%ebp),%eax
	movl	$0,(%eax) 
.LN528:
	.stabn  68,0,86,.LN528-INT64_FromCard		# line 86, column 15
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN529:
	.stabn  68,0,87,.LN529-INT64_FromCard		# line 87, column 0
.LBE46:
	leave
	ret
	.Lab398 = 4
	.stabs "res:v21",160,0,8,12
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB46-INT64_FromCard
	.stabn 224,0,0,.LBE46-INT64_FromCard
	.stabs "INT64_SetMax:F16",36,0,0,INT64_SetMax
	.align 4
INT64_SetMax:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab399, %esp
.LN530:
	.stabn  68,0,71,.LN530-INT64_SetMax		# line 71, column 1
.LBB47:
.LN531:
	.stabn  68,0,72,.LN531-INT64_SetMax		# line 72, column 16
	movl	8(%ebp),%eax
	movl	$2147483647,(%eax) 
.LN532:
	.stabn  68,0,73,.LN532-INT64_SetMax		# line 73, column 15
	movl	8(%ebp),%eax
	movl	$-1,4(%eax) 
.LN533:
	.stabn  68,0,74,.LN533-INT64_SetMax		# line 74, column 0
.LBE47:
	leave
	ret
	.Lab399 = 4
	.stabs "res:v21",160,0,8,8
	.stabn 192,0,0,.LBB47-INT64_SetMax
	.stabn 224,0,0,.LBE47-INT64_SetMax
	.stabs "INT64_SetMin:F16",36,0,0,INT64_SetMin
	.align 4
INT64_SetMin:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab400, %esp
.LN534:
	.stabn  68,0,58,.LN534-INT64_SetMin		# line 58, column 1
.LBB48:
.LN535:
	.stabn  68,0,59,.LN535-INT64_SetMin		# line 59, column 16
	movl	8(%ebp),%eax
	movl	$-2147483648,(%eax) 
.LN536:
	.stabn  68,0,60,.LN536-INT64_SetMin		# line 60, column 15
	movl	8(%ebp),%eax
	movl	$0,4(%eax) 
.LN537:
	.stabn  68,0,61,.LN537-INT64_SetMin		# line 61, column 0
.LBE48:
	leave
	ret
	.Lab400 = 4
	.stabs "res:v21",160,0,8,8
	.stabn 192,0,0,.LBB48-INT64_SetMin
	.stabn 224,0,0,.LBE48-INT64_SetMin
	.stabs "INT64_SetOne:F16",36,0,0,INT64_SetOne
	.align 4
INT64_SetOne:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab401, %esp
.LN538:
	.stabn  68,0,45,.LN538-INT64_SetOne		# line 45, column 1
.LBB49:
.LN539:
	.stabn  68,0,46,.LN539-INT64_SetOne		# line 46, column 16
	movl	8(%ebp),%eax
	movl	$0,(%eax) 
.LN540:
	.stabn  68,0,47,.LN540-INT64_SetOne		# line 47, column 15
	movl	8(%ebp),%eax
	movl	$1,4(%eax) 
.LN541:
	.stabn  68,0,48,.LN541-INT64_SetOne		# line 48, column 0
.LBE49:
	leave
	ret
	.Lab401 = 4
	.stabs "res:v21",160,0,8,8
	.stabn 192,0,0,.LBB49-INT64_SetOne
	.stabn 224,0,0,.LBE49-INT64_SetOne
	.stabs "INT64_SetZero:F16",36,0,0,INT64_SetZero
	.align 4
INT64_SetZero:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab402, %esp
.LN542:
	.stabn  68,0,32,.LN542-INT64_SetZero		# line 32, column 1
.LBB50:
.LN543:
	.stabn  68,0,33,.LN543-INT64_SetZero		# line 33, column 16
	movl	8(%ebp),%eax
	movl	$0,(%eax) 
.LN544:
	.stabn  68,0,34,.LN544-INT64_SetZero		# line 34, column 15
	movl	8(%ebp),%eax
	movl	$0,4(%eax) 
.LN545:
	.stabn  68,0,35,.LN545-INT64_SetZero		# line 35, column 0
.LBE50:
	leave
	ret
	.Lab402 = 4
	.stabs "res:v21",160,0,8,8
	.stabn 192,0,0,.LBB50-INT64_SetZero
	.stabn 224,0,0,.LBE50-INT64_SetZero
	.stabs "INT64:F16",36,0,0,INT64
	.align 4
INT64:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab403, %esp
.LN546:
	.stabn  68,0,1300,.LN546-INT64		# line 1300, column 1
.LBB51:
.LN547:
	.stabn  68,0,1301,.LN547-INT64		# line 1301, column 13
	.data
.Lab404:
 	.ascii	"-9223372036854775808\000"
	.text
	leal	.Lab404,%esi
	leal	INT64_s,%edi
	movl	$5,%ecx
	cld
	repz
	movsl
	movsb
.LN548:
	.stabn  68,0,1302,.LN548-INT64		# line 1302, column 3
	call	INT64_InitPow2Table
.LN549:
	.stabn  68,0,1303,.LN549-INT64		# line 1303, column 0
.LBE51:
	leave
	ret
	.Lab403 = 4
	.stabs "Bitwidth:c=i64",128,0,0,0
	.stabn 192,0,0,.LBB51-INT64
	.stabn 224,0,0,.LBE51-INT64
	.stabs "INT64_s:Gs536powerOf2:24=ar4;0;63;21,192,4096;minIntStr:25=ar4;0;22;2,0,184;;",32,0,0,0
