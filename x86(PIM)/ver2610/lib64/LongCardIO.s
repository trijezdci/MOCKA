	.comm LongCardIO_s, 52
	.text
	.stabs "/mnt/mocka32/ver2610/lib64/",100,0,0,.LBB0
	.stabs "LongCardIO.mod",100,0,0,.LBB0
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
	.globl	InOut_EOF
	.globl	InOut_Done
	.globl	InOut_WriteBf
	.globl	InOut_WriteLn
	.globl	InOut_WriteLongReal
	.globl	InOut_WriteReal
	.globl	InOut_WriteInt
	.globl	InOut_WriteHex
	.globl	InOut_WriteOct
	.globl	InOut_WriteCard
	.globl	InOut_WriteString
	.globl	InOut_Write
	.globl	InOut_ReadLongReal
	.globl	InOut_ReadReal
	.globl	InOut_ReadInt
	.globl	InOut_ReadCard
	.globl	InOut_ReadString
	.globl	InOut_Read
	.globl	LongCardMath_log10
	.globl	LongCardMath_pow10
	.globl	LongCardMath_log2
	.globl	LongCardMath_pow2
	.globl	LongCardIO
	.globl	LongCardIO_InitShiftFactorTable
	.globl	LongCardIO_WriteFmtHex
	.globl	LongCardIO_WriteFmtDec
	.globl	LongCardIO_GetDigitSeq
	.globl	LongCardIO_WriteF
	.globl	LongCardIO_WriteHex
	.globl	LongCardIO_Write
	.globl	LongCardIO_Read
	.stabs "LongCardIO_InitShiftFactorTable:F16",36,0,0,LongCardIO_InitShiftFactorTable
	.align 4
LongCardIO_InitShiftFactorTable:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,210,.LN1-LongCardIO_InitShiftFactorTable		# line 210, column 1
.LBB1:
.LN2:
	.stabn  68,0,211,.LN2-LongCardIO_InitShiftFactorTable		# line 211, column 18
	movl	$268435456,LongCardIO_s + 20 
.LN3:
	.stabn  68,0,212,.LN3-LongCardIO_InitShiftFactorTable		# line 212, column 3
	movl	$1,-8(%ebp) 
.Lab2:
.LN4:
	.stabn  68,0,213,.LN4-LongCardIO_InitShiftFactorTable		# line 213, column 24
	movl	-8(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	LongCardIO_s + 16(,%eax,4),%eax
	shrl	$4, %eax 
	movl	%eax,LongCardIO_s + 20(,%ebx,4) 
.LN5:
	.stabn  68,0,212,.LN5-LongCardIO_InitShiftFactorTable		# line 212, column 3
	cmpl	$7,-8(%ebp)
	jae	.Lab3
	incl	-8(%ebp) 
	jmp	.Lab2
.Lab3:
.LN6:
	.stabn  68,0,213,.LN6-LongCardIO_InitShiftFactorTable		# line 213, column 0
.LBE1:
	leave
	ret
	.Lab1 = 8
	.stabs "index:4",128,0,4,-8
	.stabn 192,0,0,.LBB1-LongCardIO_InitShiftFactorTable
	.stabn 224,0,0,.LBE1-LongCardIO_InitShiftFactorTable
	.stabs "LongCardIO_WriteFmtHex:F16",36,0,0,LongCardIO_WriteFmtHex
	.align 4
LongCardIO_WriteFmtHex:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab4, %esp
.LN7:
	.stabn  68,0,192,.LN7-LongCardIO_WriteFmtHex		# line 192, column 1
.LBB2:
.LN8:
	.stabn  68,0,193,.LN8-LongCardIO_WriteFmtHex		# line 193, column 3
	pushl	$48
	call	InOut_Write
	addl	$4, %esp
.LN9:
	.stabn  68,0,194,.LN9-LongCardIO_WriteFmtHex		# line 194, column 3
	pushl	$120
	call	InOut_Write
	addl	$4, %esp
.LN10:
	.stabn  68,0,195,.LN10-LongCardIO_WriteFmtHex		# line 195, column 3
	pushl	8(%ebp)
	call	LongCardIO_WriteHex
	addl	$4, %esp
.LN11:
	.stabn  68,0,196,.LN11-LongCardIO_WriteFmtHex		# line 196, column 0
.LBE2:
	leave
	ret
	.Lab4 = 4
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB2-LongCardIO_WriteFmtHex
	.stabn 224,0,0,.LBE2-LongCardIO_WriteFmtHex
	.stabs "LongCardIO_WriteFmtDec:F16",36,0,0,LongCardIO_WriteFmtDec
	.align 4
LongCardIO_WriteFmtDec:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab5, %esp
.LN12:
	.stabn  68,0,171,.LN12-LongCardIO_WriteFmtDec		# line 171, column 1
.LBB3:
.LN13:
	.stabn  68,0,172,.LN13-LongCardIO_WriteFmtDec		# line 172, column 9
	movl	$0,-8(%ebp) 
.LN14:
	.stabn  68,0,173,.LN14-LongCardIO_WriteFmtDec		# line 173, column 3
	leal	-12(%ebp),%eax
	pushl	%eax
	pushl	$10
	leal	-23(%ebp),%eax
	pushl	%eax
	pushl	12(%ebp)
	call	LongCardIO_GetDigitSeq
	addl	$16, %esp
	jmp	.Lab6
.Lab7:
.LN15:
	.stabn  68,0,175,.LN15-LongCardIO_WriteFmtDec		# line 175, column 5
	movl	-8(%ebp),%eax
	movzbl	-23(%ebp,%eax,1),%eax
	pushl	%eax
	call	InOut_Write
	addl	$4, %esp
.LN16:
	.stabn  68,0,176,.LN16-LongCardIO_WriteFmtDec		# line 176, column 5
	decl	-12(%ebp) 
.LN17:
	.stabn  68,0,177,.LN17-LongCardIO_WriteFmtDec		# line 177, column 5
	movl	-12(%ebp),%eax
	movl	$3,%ebx
	xorl	%edx,%edx
	divl	%ebx
	cmpl	$0,%edx
	jne	.Lab9
.Lab11:
	cmpl	$0,-12(%ebp)
	jbe	.Lab9
.Lab10:
.LN18:
	.stabn  68,0,178,.LN18-LongCardIO_WriteFmtDec		# line 178, column 7
	movzbl	8(%ebp),%eax
	pushl	%eax
	call	InOut_Write
	addl	$4, %esp
.Lab9:
.LN19:
	.stabn  68,0,180,.LN19-LongCardIO_WriteFmtDec		# line 180, column 5
	incl	-8(%ebp) 
.Lab6:
.LN20:
	.stabn  68,0,174,.LN20-LongCardIO_WriteFmtDec		# line 174, column 23
	movl	-8(%ebp),%eax
	cmpb	$0,-23(%ebp,%eax,1)
	jne	.Lab7
.Lab8:
.LN21:
	.stabn  68,0,175,.LN21-LongCardIO_WriteFmtDec		# line 175, column 0
.LBE3:
	leave
	ret
	.Lab5 = 24
	.stabs "digits:19=ar4;0;10;2",128,0,11,-23
	.stabs "weight:4",128,0,4,-12
	.stabs "index:4",128,0,4,-8
	.stabs "n:p4",160,0,4,12
	.stabs "fmt:p2",160,0,1,8
	.stabn 192,0,0,.LBB3-LongCardIO_WriteFmtDec
	.stabn 224,0,0,.LBE3-LongCardIO_WriteFmtDec
	.stabs "LongCardIO_GetDigitSeq:F16",36,0,0,LongCardIO_GetDigitSeq
	.align 4
LongCardIO_GetDigitSeq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab12, %esp
.LN22:
	.stabn  68,0,138,.LN22-LongCardIO_GetDigitSeq		# line 138, column 1
.LBB4:
.LN23:
	.stabn  68,0,139,.LN23-LongCardIO_GetDigitSeq		# line 139, column 3
	cmpl	$0,8(%ebp)
	je	.Lab14
.Lab15:
	cmpl	$1,8(%ebp)
	jne	.Lab13
.Lab14:
.LN24:
	.stabn  68,0,140,.LN24-LongCardIO_GetDigitSeq		# line 140, column 15
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	movb	LongCardIO_s(%eax),%al
	movb	%al,(%ebx) 
.LN25:
	.stabn  68,0,141,.LN25-LongCardIO_GetDigitSeq		# line 141, column 15
	movl	12(%ebp),%eax
	movb	$0,1(%eax) 
.LN26:
	.stabn  68,0,142,.LN26-LongCardIO_GetDigitSeq		# line 142, column 11
	movl	20(%ebp),%eax
	movl	$1,(%eax) 
.LN27:
	.stabn  68,0,143,.LN27-LongCardIO_GetDigitSeq		# line 143, column 5
	leave
	ret
.Lab13:
.LN28:
	.stabn  68,0,146,.LN28-LongCardIO_GetDigitSeq		# line 146, column 7
	movl	8(%ebp),%eax
	movl	%eax,-12(%ebp) 
.LN29:
	.stabn  68,0,148,.LN29-LongCardIO_GetDigitSeq		# line 148, column 9
	pushl	-12(%ebp)
	call	LongCardMath_log10
	addl	$4, %esp
 	addl	$1,%eax 
	movl	%eax,-8(%ebp) 
.LN30:
	.stabn  68,0,149,.LN30-LongCardIO_GetDigitSeq		# line 149, column 17
	movl	-8(%ebp),%eax
 	addl	12(%ebp),%eax 
	movb	$0,(%eax) 
.LN31:
	.stabn  68,0,150,.LN31-LongCardIO_GetDigitSeq		# line 150, column 9
	movl	20(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	%eax,(%ebx) 
	jmp	.Lab16
.Lab17:
.LN32:
	.stabn  68,0,153,.LN32-LongCardIO_GetDigitSeq		# line 153, column 5
	decl	-8(%ebp) 
.LN33:
	.stabn  68,0,154,.LN33-LongCardIO_GetDigitSeq		# line 154, column 14
	movl	-12(%ebp),%eax
	movl	$10,%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%edx,-16(%ebp) 
.LN34:
	.stabn  68,0,155,.LN34-LongCardIO_GetDigitSeq		# line 155, column 9
	movl	-12(%ebp),%eax
	movl	$10,%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,-12(%ebp) 
.LN35:
	.stabn  68,0,156,.LN35-LongCardIO_GetDigitSeq		# line 156, column 19
	movl	-8(%ebp),%ebx
 	addl	12(%ebp),%ebx 
	movl	-16(%ebp),%eax
 	addl	$48,%eax 
	movb	%al,(%ebx) 
.Lab16:
.LN36:
	.stabn  68,0,152,.LN36-LongCardIO_GetDigitSeq		# line 152, column 15
	cmpl	$0,-8(%ebp)
	ja	.Lab17
.Lab18:
.LN37:
	.stabn  68,0,153,.LN37-LongCardIO_GetDigitSeq		# line 153, column 0
.LBE4:
	leave
	ret
	.Lab12 = 16
	.stabs "digitVal:4",128,0,4,-16
	.stabs "rem:4",128,0,4,-12
	.stabs "index:4",128,0,4,-8
	.stabs "count:v4",160,0,4,20
	.stabs "digits:p20=s8start:*2,0,32;high:5,32,32;;",160,0,8,12
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB4-LongCardIO_GetDigitSeq
	.stabn 224,0,0,.LBE4-LongCardIO_GetDigitSeq
	.stabs "LongCardIO_WriteF:F16",36,0,0,LongCardIO_WriteF
	.align 4
LongCardIO_WriteF:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab19, %esp
.LN38:
	.stabn  68,0,112,.LN38-LongCardIO_WriteF		# line 112, column 1
.LBB5:
.LN39:
	.stabn  68,0,113,.LN39-LongCardIO_WriteF		# line 113, column 3
	cmpb	$46,8(%ebp)
	je	.Lab21
.Lab23:
	cmpb	$44,8(%ebp)
	jne	.Lab22
.Lab21:
.LN40:
	.stabn  68,0,114,.LN40-LongCardIO_WriteF		# line 114, column 5
	pushl	12(%ebp)
	movzbl	8(%ebp),%eax
	pushl	%eax
	call	LongCardIO_WriteFmtDec
	addl	$8, %esp
	jmp	.Lab20
.Lab22:
.LN41:
	.stabn  68,0,115,.LN41-LongCardIO_WriteF		# line 115, column 3
	cmpb	$120,8(%ebp)
	jne	.Lab26
.Lab25:
.LN42:
	.stabn  68,0,116,.LN42-LongCardIO_WriteF		# line 116, column 5
	pushl	12(%ebp)
	call	LongCardIO_WriteFmtHex
	addl	$4, %esp
	jmp	.Lab24
.Lab26:
.LN43:
	.stabn  68,0,118,.LN43-LongCardIO_WriteF		# line 118, column 5
	pushl	12(%ebp)
	call	LongCardIO_Write
	addl	$4, %esp
.Lab24:
.Lab20:
.LN44:
	.stabn  68,0,119,.LN44-LongCardIO_WriteF		# line 119, column 0
.LBE5:
	leave
	ret
	.Lab19 = 4
	.stabs "n:p4",160,0,4,12
	.stabs "fmt:p2",160,0,1,8
	.stabn 192,0,0,.LBB5-LongCardIO_WriteF
	.stabn 224,0,0,.LBE5-LongCardIO_WriteF
	.stabs "LongCardIO_WriteHex:F16",36,0,0,LongCardIO_WriteHex
	.align 4
LongCardIO_WriteHex:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab27, %esp
.LN45:
	.stabn  68,0,92,.LN45-LongCardIO_WriteHex		# line 92, column 1
.LBB6:
.LN46:
	.stabn  68,0,93,.LN46-LongCardIO_WriteHex		# line 93, column 3
	movl	$0,-8(%ebp) 
.Lab28:
.LN47:
	.stabn  68,0,94,.LN47-LongCardIO_WriteHex		# line 94, column 5
	movl	8(%ebp),%ecx
	movl	-8(%ebp),%eax
	movl	LongCardIO_s + 20(,%eax,4),%ebx
 	movl	%ecx, %eax
	xorl	%edx,%edx
	divl	%ebx
	andl	$15, %eax 
	movzbl	LongCardIO_s(%eax),%eax
	pushl	%eax
	call	InOut_Write
	addl	$4, %esp
.LN48:
	.stabn  68,0,93,.LN48-LongCardIO_WriteHex		# line 93, column 3
	cmpl	$7,-8(%ebp)
	jae	.Lab29
	incl	-8(%ebp) 
	jmp	.Lab28
.Lab29:
.LN49:
	.stabn  68,0,94,.LN49-LongCardIO_WriteHex		# line 94, column 0
.LBE6:
	leave
	ret
	.Lab27 = 8
	.stabs "index:4",128,0,4,-8
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB6-LongCardIO_WriteHex
	.stabn 224,0,0,.LBE6-LongCardIO_WriteHex
	.stabs "LongCardIO_Write:F16",36,0,0,LongCardIO_Write
	.align 4
LongCardIO_Write:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab30, %esp
.LN50:
	.stabn  68,0,71,.LN50-LongCardIO_Write		# line 71, column 1
.LBB7:
.LN51:
	.stabn  68,0,72,.LN51-LongCardIO_Write		# line 72, column 9
	movl	$0,-8(%ebp) 
.LN52:
	.stabn  68,0,73,.LN52-LongCardIO_Write		# line 73, column 3
	leal	-12(%ebp),%eax
	pushl	%eax
	pushl	$10
	leal	-23(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	LongCardIO_GetDigitSeq
	addl	$16, %esp
	jmp	.Lab31
.Lab32:
.LN53:
	.stabn  68,0,75,.LN53-LongCardIO_Write		# line 75, column 5
	movl	-8(%ebp),%eax
	movzbl	-23(%ebp,%eax,1),%eax
	pushl	%eax
	call	InOut_Write
	addl	$4, %esp
.LN54:
	.stabn  68,0,76,.LN54-LongCardIO_Write		# line 76, column 5
	incl	-8(%ebp) 
.Lab31:
.LN55:
	.stabn  68,0,74,.LN55-LongCardIO_Write		# line 74, column 23
	movl	-8(%ebp),%eax
	cmpb	$0,-23(%ebp,%eax,1)
	jne	.Lab32
.Lab33:
.LN56:
	.stabn  68,0,75,.LN56-LongCardIO_Write		# line 75, column 0
.LBE7:
	leave
	ret
	.Lab30 = 24
	.stabs "digits:21=ar4;0;10;2",128,0,11,-23
	.stabs "count:4",128,0,4,-12
	.stabs "index:4",128,0,4,-8
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB7-LongCardIO_Write
	.stabn 224,0,0,.LBE7-LongCardIO_Write
	.stabs "LongCardIO_Read:F16",36,0,0,LongCardIO_Read
	.align 4
LongCardIO_Read:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab34, %esp
.LN57:
	.stabn  68,0,26,.LN57-LongCardIO_Read		# line 26, column 1
.LBB8:
.LN58:
	.stabn  68,0,27,.LN58-LongCardIO_Read		# line 27, column 7
	movl	$0,-12(%ebp) 
.LN59:
	.stabn  68,0,29,.LN59-LongCardIO_Read		# line 29, column 3
	leal	-5(%ebp),%eax
	pushl	%eax
	call	InOut_Read
	addl	$4, %esp
.LN60:
	.stabn  68,0,30,.LN60-LongCardIO_Read		# line 30, column 3
	call	InOut_Done
	cmpb	$1,%al
	je	.Lab35
.Lab36:
.LN61:
	.stabn  68,0,31,.LN61-LongCardIO_Read		# line 31, column 10
	movl	12(%ebp),%eax
	movb	$5,(%eax) 
.LN62:
	.stabn  68,0,32,.LN62-LongCardIO_Read		# line 32, column 5
	leave
	ret
.Lab35:
.LN63:
	.stabn  68,0,35,.LN63-LongCardIO_Read		# line 35, column 3
	cmpb	$43,-5(%ebp)
	jne	.Lab37
.Lab38:
.LN64:
	.stabn  68,0,36,.LN64-LongCardIO_Read		# line 36, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	call	InOut_Read
	addl	$4, %esp
.Lab37:
.LN65:
	.stabn  68,0,39,.LN65-LongCardIO_Read		# line 39, column 3
	cmpb	$48,-5(%ebp)
	jb	.Lab40
.Lab41:
	cmpb	$57,-5(%ebp)
	jbe	.Lab39
.Lab40:
.LN66:
	.stabn  68,0,40,.LN66-LongCardIO_Read		# line 40, column 10
	movl	12(%ebp),%eax
	movb	$6,(%eax) 
.LN67:
	.stabn  68,0,41,.LN67-LongCardIO_Read		# line 41, column 5
	leave
	ret
.Lab39:
	jmp	.Lab42
.Lab43:
.LN68:
	.stabn  68,0,45,.LN68-LongCardIO_Read		# line 45, column 14
	movzbl	-5(%ebp),%eax
 	subl	$48,%eax 
	movl	%eax,-16(%ebp) 
.LN69:
	.stabn  68,0,47,.LN69-LongCardIO_Read		# line 47, column 5
	cmpl	$429496729,-12(%ebp)
	ja	.Lab46
.Lab47:
	cmpl	$429496729,-12(%ebp)
	jne	.Lab45
.Lab48:
	cmpl	$5,-16(%ebp)
	jbe	.Lab45
.Lab46:
.LN70:
	.stabn  68,0,48,.LN70-LongCardIO_Read		# line 48, column 12
	movl	12(%ebp),%eax
	movb	$2,(%eax) 
.LN71:
	.stabn  68,0,49,.LN71-LongCardIO_Read		# line 49, column 7
	leave
	ret
.Lab45:
.LN72:
	.stabn  68,0,52,.LN72-LongCardIO_Read		# line 52, column 9
	movl	-12(%ebp),%eax
	shll	$1, %eax
	leal	(%eax,%eax,4),%eax
 	addl	-16(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.LN73:
	.stabn  68,0,53,.LN73-LongCardIO_Read		# line 53, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	call	InOut_Read
	addl	$4, %esp
.Lab42:
.LN74:
	.stabn  68,0,44,.LN74-LongCardIO_Read		# line 44, column 38
	call	InOut_Done
	cmpb	$0,%al
	je	.Lab44
.Lab50:
	cmpb	$48,-5(%ebp)
	jb	.Lab44
.Lab49:
	cmpb	$57,-5(%ebp)
	jbe	.Lab43
.Lab44:
.LN75:
	.stabn  68,0,56,.LN75-LongCardIO_Read		# line 56, column 5
	movl	8(%ebp),%ebx
	movl	-12(%ebp),%eax
	movl	%eax,(%ebx) 
.LN76:
	.stabn  68,0,57,.LN76-LongCardIO_Read		# line 57, column 8
	movl	12(%ebp),%eax
	movb	$0,(%eax) 
.LN77:
	.stabn  68,0,58,.LN77-LongCardIO_Read		# line 58, column 0
.LBE8:
	leave
	ret
	.Lab34 = 16
	.stabs "digitVal:4",128,0,4,-16
	.stabs "val:4",128,0,4,-12
	.stabs "ch:2",128,0,1,-5
	.stabs "MaxMod10:c=i5",128,0,0,0
	.stabs "MaxDiv10:c=i429496729",128,0,0,0
	.stabs "Status:t22=eInvalidInput:6,NoInput:5,StrLenTooShort:4,DivByZero:3,Overflow:2,Underflow:1,Success:0,;",128,0,0,0
	.stabs "stat:v22",160,0,1,12
	.stabs "n:v4",160,0,4,8
	.stabn 192,0,0,.LBB8-LongCardIO_Read
	.stabn 224,0,0,.LBE8-LongCardIO_Read
	.stabs "LongCardIO:F16",36,0,0,LongCardIO
	.align 4
LongCardIO:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab51, %esp
.LN78:
	.stabn  68,0,220,.LN78-LongCardIO		# line 220, column 1
.LBB9:
.LN79:
	.stabn  68,0,221,.LN79-LongCardIO		# line 221, column 12
	.data
.Lab52:
 	.ascii	"0123456789ABCDEF\000"
	.text
	leal	.Lab52,%esi
	leal	LongCardIO_s,%edi
	movl	$4,%ecx
	cld
	repz
	movsl
	movsb
.LN80:
	.stabn  68,0,222,.LN80-LongCardIO		# line 222, column 3
	call	LongCardIO_InitShiftFactorTable
.LN81:
	.stabn  68,0,223,.LN81-LongCardIO		# line 223, column 0
.LBE9:
	leave
	ret
	.Lab51 = 4
	.stabn 192,0,0,.LBB9-LongCardIO
	.stabn 224,0,0,.LBE9-LongCardIO
	.stabs "LongCardIO_s:Gs52shiftFactor:23=ar4;0;7;4,160,256;hexDigit:24=ar4;0;16;2,0,136;;",32,0,0,0
