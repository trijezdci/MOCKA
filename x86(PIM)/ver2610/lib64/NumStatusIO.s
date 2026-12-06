	.text
	.stabs "/mnt/mocka32/ver2610/lib64/",100,0,0,.LBB0
	.stabs "NumStatusIO.mod",100,0,0,.LBB0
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
	.globl	NumStatusIO
	.globl	NumStatusIO_Write
	.stabs "NumStatusIO_Write:F16",36,0,0,NumStatusIO_Write
	.align 4
NumStatusIO_Write:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,23,.LN1-NumStatusIO_Write		# line 23, column 1
.LBB1:
.LN2:
	.stabn  68,0,24,.LN2-NumStatusIO_Write		# line 24, column 12
	movzbl	8(%ebp),%eax
	pushl	%eax
	call	NumStatus_identString
	addl	$4, %esp
	movl	%eax,-16(%ebp) 
.LN3:
	.stabn  68,0,25,.LN3-NumStatusIO_Write		# line 25, column 3
	movl	$0,-12(%ebp) 
.Lab2:
.LN4:
	.stabn  68,0,26,.LN4-NumStatusIO_Write		# line 26, column 8
	movl	-12(%ebp),%eax
 	addl	-16(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,-5(%ebp) 
.LN5:
	.stabn  68,0,27,.LN5-NumStatusIO_Write		# line 27, column 5
	movzbl	-5(%ebp),%eax
	pushl	%eax
	call	InOut_Write
	addl	$4, %esp
.LN6:
	.stabn  68,0,28,.LN6-NumStatusIO_Write		# line 28, column 5
	cmpb	$0,-5(%ebp)
	jne	.Lab4
.Lab5:
.LN7:
	.stabn  68,0,29,.LN7-NumStatusIO_Write		# line 29, column 7
	leave
	ret
.Lab4:
.LN8:
	.stabn  68,0,25,.LN8-NumStatusIO_Write		# line 25, column 3
	cmpl	$14,-12(%ebp)
	jae	.Lab3
	incl	-12(%ebp) 
	jmp	.Lab2
.Lab3:
.LN9:
	.stabn  68,0,26,.LN9-NumStatusIO_Write		# line 26, column 0
.LBE1:
	leave
	ret
	.Lab1 = 16
	.stabs "IdentString:t19=*20=ar4;0;14;2",128,0,0,0
	.stabs "identStr:19",128,0,4,-16
	.stabs "index:4",128,0,4,-12
	.stabs "ch:2",128,0,1,-5
	.stabs "Status:t21=eInvalidInput:6,NoInput:5,StrLenTooShort:4,DivByZero:3,Overflow:2,Underflow:1,Success:0,;",128,0,0,0
	.stabs "stat:p21",160,0,1,8
	.stabn 192,0,0,.LBB1-NumStatusIO_Write
	.stabn 224,0,0,.LBE1-NumStatusIO_Write
	.stabs "NumStatusIO:F16",36,0,0,NumStatusIO
	.align 4
NumStatusIO:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab6, %esp
.LN10:
	.stabn  68,0,35,.LN10-NumStatusIO		# line 35, column 1
.LBB2:
.LN11:
	.stabn  68,0,36,.LN11-NumStatusIO		# line 36, column 0
.LBE2:
	leave
	ret
	.Lab6 = 4
	.stabn 192,0,0,.LBB2-NumStatusIO
	.stabn 224,0,0,.LBE2-NumStatusIO
