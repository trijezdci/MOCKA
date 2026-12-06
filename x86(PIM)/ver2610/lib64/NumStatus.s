	.comm NumStatus_s, 108
	.text
	.stabs "/mnt/mocka32/ver2610/lib64/",100,0,0,.LBB0
	.stabs "NumStatus.mod",100,0,0,.LBB0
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
	.globl	NumStatus
	.globl	NumStatus_identString
	.stabs "IdentString:t19=*20=ar4;0;14;2",128,0,0,0
	.stabs "NumStatus_identString:F19",36,0,0,NumStatus_identString
	.align 4
NumStatus_identString:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,28,.LN1-NumStatus_identString		# line 28, column 1
.LBB1:
.LN2:
	.stabn  68,0,29,.LN2-NumStatus_identString		# line 29, column 3
	movzbl	8(%ebp),%eax
	imull	$15,%eax 
	leal	NumStatus_s(%eax),%eax
	leave
	ret
.LN3:
	.stabn  68,0,30,.LN3-NumStatus_identString		# line 30, column 0
	call	ReturnErr_
.LBE1:
	leave
	ret
	.Lab1 = 4
	.stabs "Status:t21=eInvalidInput:6,NoInput:5,StrLenTooShort:4,DivByZero:3,Overflow:2,Underflow:1,Success:0,;",128,0,0,0
	.stabs "stat:p21",160,0,1,8
	.stabn 192,0,0,.LBB1-NumStatus_identString
	.stabn 224,0,0,.LBE1-NumStatus_identString
	.stabs "NumStatus:F16",36,0,0,NumStatus
	.align 4
NumStatus:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab2, %esp
.LN4:
	.stabn  68,0,35,.LN4-NumStatus		# line 35, column 1
.LBB2:
.LN5:
	.stabn  68,0,36,.LN5-NumStatus		# line 36, column 28
	.data
.Lab3:
 	.ascii	"Success\000"
	.text
	movl	.Lab3,%eax
	movl	%eax,NumStatus_s
	movl	.Lab3 + 4,%eax
	movl	%eax,NumStatus_s + 4
.LN6:
	.stabn  68,0,37,.LN6-NumStatus		# line 37, column 28
	.data
.Lab4:
 	.ascii	"Underflow\000"
	.text
	leal	.Lab4,%esi
	leal	NumStatus_s + 15,%edi
	movl	$2,%ecx
	cld
	movsb
	repz
	movsl
	movsb
.LN7:
	.stabn  68,0,38,.LN7-NumStatus		# line 38, column 28
	.data
.Lab5:
 	.ascii	"Overflow\000"
	.text
	leal	.Lab5,%esi
	leal	NumStatus_s + 30,%edi
	movl	$1,%ecx
	cld
	movsw
	movsl
	movsw
	movsb
.LN8:
	.stabn  68,0,39,.LN8-NumStatus		# line 39, column 28
	.data
.Lab6:
 	.ascii	"DivByZero\000"
	.text
	leal	.Lab6,%esi
	leal	NumStatus_s + 45,%edi
	movl	$1,%ecx
	cld
	movsb
	movsw
	movsl
	movsw
	movsb
.LN9:
	.stabn  68,0,40,.LN9-NumStatus		# line 40, column 28
	.data
.Lab7:
 	.ascii	"StrLenTooShort\000"
	.text
	leal	.Lab7,%esi
	leal	NumStatus_s + 60,%edi
	movl	$3,%ecx
	cld
	repz
	movsl
	movsw
	movsb
.LN10:
	.stabn  68,0,41,.LN10-NumStatus		# line 41, column 28
	.data
.Lab8:
 	.ascii	"NoInput\000"
	.text
	movl	.Lab8,%eax
	movl	%eax,NumStatus_s + 75
	movl	.Lab8 + 4,%eax
	movl	%eax,NumStatus_s + 79
.LN11:
	.stabn  68,0,42,.LN11-NumStatus		# line 42, column 28
	.data
.Lab9:
 	.ascii	"InvalidInput\000"
	.text
	leal	.Lab9,%esi
	leal	NumStatus_s + 90,%edi
	movl	$2,%ecx
	cld
	movsw
	repz
	movsl
	movsw
	movsb
.LN12:
	.stabn  68,0,43,.LN12-NumStatus		# line 43, column 0
.LBE2:
	leave
	ret
	.Lab2 = 4
	.stabs "IdentStr:t23=ar4;0;14;2",128,0,0,0
	.stabs "IdentStrTable:t22=ar21;0;6;23",128,0,0,0
	.stabs "InvalidInput:c=i6",128,0,0,0
	.stabs "NoInput:c=i5",128,0,0,0
	.stabs "StrLenTooShort:c=i4",128,0,0,0
	.stabs "DivByZero:c=i3",128,0,0,0
	.stabs "Overflow:c=i2",128,0,0,0
	.stabs "Underflow:c=i1",128,0,0,0
	.stabs "Success:c=i0",128,0,0,0
	.stabs "MaxIdentLen:c=i14",128,0,0,0
	.stabn 192,0,0,.LBB2-NumStatus
	.stabn 224,0,0,.LBE2-NumStatus
	.stabs "NumStatus_s:Gs105identStr:22,0,840;;",32,0,0,0
