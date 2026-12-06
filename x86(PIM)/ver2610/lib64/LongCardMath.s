	.comm LongCardMath_s, 172
	.text
	.stabs "/mnt/mocka32/ver2610/lib64/",100,0,0,.LBB0
	.stabs "LongCardMath.mod",100,0,0,.LBB0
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
	.globl	LongCardMath
	.globl	LongCardMath_InitPow10Table
	.globl	LongCardMath_InitPow2Table
	.globl	LongCardMath_log10
	.globl	LongCardMath_pow10
	.globl	LongCardMath_log2
	.globl	LongCardMath_pow2
	.stabs "LongCardMath_InitPow10Table:F16",36,0,0,LongCardMath_InitPow10Table
	.align 4
LongCardMath_InitPow10Table:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,134,.LN1-LongCardMath_InitPow10Table		# line 134, column 1
.LBB1:
.LN2:
	.stabn  68,0,135,.LN2-LongCardMath_InitPow10Table		# line 135, column 16
	movl	$1,LongCardMath_s + 128 
.LN3:
	.stabn  68,0,136,.LN3-LongCardMath_InitPow10Table		# line 136, column 3
	movl	$1,-8(%ebp) 
.Lab2:
.LN4:
	.stabn  68,0,137,.LN4-LongCardMath_InitPow10Table		# line 137, column 22
	movl	-8(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	LongCardMath_s + 124(,%eax,4),%eax
	shll	$1, %eax
	leal	(%eax,%eax,4),%eax
	movl	%eax,LongCardMath_s + 128(,%ebx,4) 
.LN5:
	.stabn  68,0,136,.LN5-LongCardMath_InitPow10Table		# line 136, column 3
	cmpl	$9,-8(%ebp)
	jae	.Lab3
	incl	-8(%ebp) 
	jmp	.Lab2
.Lab3:
.LN6:
	.stabn  68,0,137,.LN6-LongCardMath_InitPow10Table		# line 137, column 0
.LBE1:
	leave
	ret
	.Lab1 = 8
	.stabs "DigitRange:t19=4",128,0,0,0
	.stabs "index:19",128,0,4,-8
	.stabn 192,0,0,.LBB1-LongCardMath_InitPow10Table
	.stabn 224,0,0,.LBE1-LongCardMath_InitPow10Table
	.stabs "LongCardMath_InitPow2Table:F16",36,0,0,LongCardMath_InitPow2Table
	.align 4
LongCardMath_InitPow2Table:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab4, %esp
.LN7:
	.stabn  68,0,109,.LN7-LongCardMath_InitPow2Table		# line 109, column 1
.LBB2:
.LN8:
	.stabn  68,0,110,.LN8-LongCardMath_InitPow2Table		# line 110, column 15
	movl	$1,LongCardMath_s 
.LN9:
	.stabn  68,0,111,.LN9-LongCardMath_InitPow2Table		# line 111, column 3
	movl	$1,-8(%ebp) 
.Lab5:
.LN10:
	.stabn  68,0,112,.LN10-LongCardMath_InitPow2Table		# line 112, column 21
	movl	-8(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	LongCardMath_s - 4(,%eax,4),%eax
	addl	%eax, %eax 
	movl	%eax,LongCardMath_s(,%ebx,4) 
.LN11:
	.stabn  68,0,111,.LN11-LongCardMath_InitPow2Table		# line 111, column 3
	cmpl	$31,-8(%ebp)
	jae	.Lab6
	incl	-8(%ebp) 
	jmp	.Lab5
.Lab6:
.LN12:
	.stabn  68,0,112,.LN12-LongCardMath_InitPow2Table		# line 112, column 0
.LBE2:
	leave
	ret
	.Lab4 = 8
	.stabs "BitIndex:t20=4",128,0,0,0
	.stabs "index:20",128,0,4,-8
	.stabn 192,0,0,.LBB2-LongCardMath_InitPow2Table
	.stabn 224,0,0,.LBE2-LongCardMath_InitPow2Table
	.stabs "LongCardMath_log10:F4",36,0,0,LongCardMath_log10
	.align 4
LongCardMath_log10:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab7, %esp
.LN13:
	.stabn  68,0,81,.LN13-LongCardMath_log10		# line 81, column 1
.LBB3:
.LN14:
	.stabn  68,0,83,.LN14-LongCardMath_log10		# line 83, column 10
	pushl	8(%ebp)
	call	LongCardMath_log2
	addl	$4, %esp
	imull	$77,%eax 
	shrl	$8, %eax 
	movl	%eax,-8(%ebp) 
.LN15:
	.stabn  68,0,84,.LN15-LongCardMath_log10		# line 84, column 3
	movl	8(%ebp),%ebx
	movl	-8(%ebp),%eax
	cmpl	LongCardMath_s + 132(,%eax,4),%ebx
	jb	.Lab10
.Lab9:
.LN16:
	.stabn  68,0,85,.LN16-LongCardMath_log10		# line 85, column 5
	movl	$1,%eax
 	addl	-8(%ebp),%eax 
	leave
	ret
	jmp	.Lab8
.Lab10:
.LN17:
	.stabn  68,0,87,.LN17-LongCardMath_log10		# line 87, column 5
	movl	-8(%ebp),%eax
	leave
	ret
.Lab8:
.LN18:
	.stabn  68,0,88,.LN18-LongCardMath_log10		# line 88, column 0
	call	ReturnErr_
.LBE3:
	leave
	ret
	.Lab7 = 8
	.stabs "approx:4",128,0,4,-8
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB3-LongCardMath_log10
	.stabn 224,0,0,.LBE3-LongCardMath_log10
	.stabs "LongCardMath_pow10:F4",36,0,0,LongCardMath_pow10
	.align 4
LongCardMath_pow10:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab11, %esp
.LN19:
	.stabn  68,0,67,.LN19-LongCardMath_pow10		# line 67, column 1
.LBB4:
.LN20:
	.stabn  68,0,68,.LN20-LongCardMath_pow10		# line 68, column 3
	movl	8(%ebp),%eax
	movl	LongCardMath_s + 128(,%eax,4),%eax
	leave
	ret
.LN21:
	.stabn  68,0,69,.LN21-LongCardMath_pow10		# line 69, column 0
	call	ReturnErr_
.LBE4:
	leave
	ret
	.Lab11 = 4
	.stabs "n:p19",160,0,4,8
	.stabn 192,0,0,.LBB4-LongCardMath_pow10
	.stabn 224,0,0,.LBE4-LongCardMath_pow10
	.stabs "LongCardMath_log2:F4",36,0,0,LongCardMath_log2
	.align 4
LongCardMath_log2:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab12, %esp
.LN22:
	.stabn  68,0,29,.LN22-LongCardMath_log2		# line 29, column 1
.LBB5:
.LN23:
	.stabn  68,0,30,.LN23-LongCardMath_log2		# line 30, column 7
	movl	$0,-8(%ebp) 
.LN24:
	.stabn  68,0,32,.LN24-LongCardMath_log2		# line 32, column 3
	cmpl	$65536,8(%ebp)
	jb	.Lab13
.Lab14:
.LN25:
	.stabn  68,0,33,.LN25-LongCardMath_log2		# line 33, column 7
	shrl	$16, 8(%ebp)
.LN26:
	.stabn  68,0,34,.LN26-LongCardMath_log2		# line 34, column 9
	addl	$16,-8(%ebp)
.Lab13:
.LN27:
	.stabn  68,0,37,.LN27-LongCardMath_log2		# line 37, column 3
	cmpl	$256,8(%ebp)
	jb	.Lab15
.Lab16:
.LN28:
	.stabn  68,0,38,.LN28-LongCardMath_log2		# line 38, column 7
	shrl	$8, 8(%ebp)
.LN29:
	.stabn  68,0,39,.LN29-LongCardMath_log2		# line 39, column 9
	addl	$8,-8(%ebp)
.Lab15:
.LN30:
	.stabn  68,0,42,.LN30-LongCardMath_log2		# line 42, column 3
	cmpl	$16,8(%ebp)
	jb	.Lab17
.Lab18:
.LN31:
	.stabn  68,0,43,.LN31-LongCardMath_log2		# line 43, column 7
	shrl	$4, 8(%ebp)
.LN32:
	.stabn  68,0,44,.LN32-LongCardMath_log2		# line 44, column 9
	addl	$4,-8(%ebp)
.Lab17:
.LN33:
	.stabn  68,0,47,.LN33-LongCardMath_log2		# line 47, column 3
	cmpl	$4,8(%ebp)
	jb	.Lab19
.Lab20:
.LN34:
	.stabn  68,0,48,.LN34-LongCardMath_log2		# line 48, column 7
	shrl	$2, 8(%ebp)
.LN35:
	.stabn  68,0,49,.LN35-LongCardMath_log2		# line 49, column 9
	addl	$2,-8(%ebp)
.Lab19:
.LN36:
	.stabn  68,0,52,.LN36-LongCardMath_log2		# line 52, column 3
	cmpl	$2,8(%ebp)
	jb	.Lab21
.Lab22:
.LN37:
	.stabn  68,0,53,.LN37-LongCardMath_log2		# line 53, column 9
	incl	-8(%ebp)
.Lab21:
.LN38:
	.stabn  68,0,56,.LN38-LongCardMath_log2		# line 56, column 3
	movl	-8(%ebp),%eax
	leave
	ret
.LN39:
	.stabn  68,0,57,.LN39-LongCardMath_log2		# line 57, column 0
	call	ReturnErr_
.LBE5:
	leave
	ret
	.Lab12 = 8
	.stabs "res:4",128,0,4,-8
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB5-LongCardMath_log2
	.stabn 224,0,0,.LBE5-LongCardMath_log2
	.stabs "LongCardMath_pow2:F4",36,0,0,LongCardMath_pow2
	.align 4
LongCardMath_pow2:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab23, %esp
.LN40:
	.stabn  68,0,15,.LN40-LongCardMath_pow2		# line 15, column 1
.LBB6:
.LN41:
	.stabn  68,0,16,.LN41-LongCardMath_pow2		# line 16, column 3
	movl	8(%ebp),%eax
	movl	LongCardMath_s(,%eax,4),%eax
	leave
	ret
.LN42:
	.stabn  68,0,17,.LN42-LongCardMath_pow2		# line 17, column 0
	call	ReturnErr_
.LBE6:
	leave
	ret
	.Lab23 = 4
	.stabs "n:p20",160,0,4,8
	.stabn 192,0,0,.LBB6-LongCardMath_pow2
	.stabn 224,0,0,.LBE6-LongCardMath_pow2
	.stabs "LongCardMath:F16",36,0,0,LongCardMath
	.align 4
LongCardMath:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab24, %esp
.LN43:
	.stabn  68,0,144,.LN43-LongCardMath		# line 144, column 1
.LBB7:
.LN44:
	.stabn  68,0,146,.LN44-LongCardMath		# line 146, column 3
	jmp	.Lab25
.Lab26:
.LN45:
	.stabn  68,0,147,.LN45-LongCardMath		# line 147, column 5
	call	exit_
.Lab25:
.LN46:
	.stabn  68,0,151,.LN46-LongCardMath		# line 151, column 3
	call	LongCardMath_InitPow2Table
.LN47:
	.stabn  68,0,152,.LN47-LongCardMath		# line 152, column 3
	call	LongCardMath_InitPow10Table
.LN48:
	.stabn  68,0,153,.LN48-LongCardMath		# line 153, column 0
.LBE7:
	leave
	ret
	.Lab24 = 4
	.stabs "Bitwidth:c=i32",128,0,0,0
	.stabs "MaxDecimalDigits:c=i10",128,0,0,0
	.stabn 192,0,0,.LBB7-LongCardMath
	.stabn 224,0,0,.LBE7-LongCardMath
	.stabs "LongCardMath_s:Gs172powerOf10:21=ar4;0;10;4,1024,352;powerOf2:22=ar4;0;31;4,0,1024;;",32,0,0,0
