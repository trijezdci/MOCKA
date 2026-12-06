	.comm BasicIO_s, 4
	.text
	.stabs "/mnt/mocka32/ver2610/lib/",100,0,0,.LBB0
	.stabs "BasicIO.mod",100,0,0,.LBB0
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
	.globl	Strings1_CAPS
	.globl	Strings1_compare
	.globl	Strings1_Concat
	.globl	Strings1_Copy
	.globl	Strings1_pos
	.globl	Strings1_Delete
	.globl	Strings1_Insert
	.globl	Strings1_Length
	.globl	Strings1_StrEq
	.globl	Strings1_Append
	.globl	Strings1_Assign
	.globl	Strings1_EmptyString
	.globl	abort
	.globl	exit
	.globl	system
	.globl	times
	.globl	time
	.globl	fstat
	.globl	stat
	.globl	free
	.globl	malloc
	.globl	sbrk
	.globl	write
	.globl	read
	.globl	unlink
	.globl	close
	.globl	open
	.globl	creat
	.globl	access
	.globl	umask
	.globl	BasicIO
	.globl	BasicIO_Erase
	.globl	BasicIO_Accessible
	.globl	BasicIO_Write
	.globl	BasicIO_Read
	.globl	BasicIO_Close
	.globl	BasicIO_OpenOutput
	.globl	BasicIO_OpenInput
	.stabs "BasicIO_Erase:F16",36,0,0,BasicIO_Erase
	.align 4
BasicIO_Erase:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,86,.LN1-BasicIO_Erase		# line 86, column 3
.LBB1:
.LN2:
	.stabn  68,0,87,.LN2-BasicIO_Erase		# line 87, column 6
	pushl	12(%ebp)
	pushl	8(%ebp)
	pushl	$1023
	leal	-1028(%ebp),%eax
	pushl	%eax
	call	Strings1_Assign
	addl	$16, %esp
.LN3:
	.stabn  68,0,88,.LN3-BasicIO_Erase		# line 88, column 9
	movl	16(%ebp),%eax
	pushl	%eax
	leal	-1028(%ebp),%eax
	pushl	%eax
	call	unlink
	addl	$4, %esp
	cmpl	$0,%eax
	sete	%al
	popl	%ebx
	movb	%al,(%ebx) 
.LN4:
	.stabn  68,0,89,.LN4-BasicIO_Erase		# line 89, column 0
.LBE1:
	leave
	ret
	.Lab1 = 1028
	.stabs "tFileName:t19=ar4;0;1023;2",128,0,0,0
	.stabs "s:19",128,0,1024,-1028
	.stabs "ok:v1",160,0,1,16
	.stabs "name:p20=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB1-BasicIO_Erase
	.stabn 224,0,0,.LBE1-BasicIO_Erase
	.stabs "BasicIO_Accessible:F1",36,0,0,BasicIO_Accessible
	.align 4
BasicIO_Accessible:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab2, %esp
.LN5:
	.stabn  68,0,74,.LN5-BasicIO_Accessible		# line 74, column 3
.LBB2:
.LN6:
	.stabn  68,0,75,.LN6-BasicIO_Accessible		# line 75, column 5
	pushl	12(%ebp)
	pushl	8(%ebp)
	pushl	$1023
	leal	-1028(%ebp),%eax
	pushl	%eax
	call	Strings1_Assign
	addl	$16, %esp
.LN7:
	.stabn  68,0,76,.LN7-BasicIO_Accessible		# line 76, column 5
	cmpb	$0,16(%ebp)
	je	.Lab5
.Lab4:
.LN8:
	.stabn  68,0,77,.LN8-BasicIO_Accessible		# line 77, column 13
	movw	$2,-1030(%ebp) 
	jmp	.Lab3
.Lab5:
.LN9:
	.stabn  68,0,79,.LN9-BasicIO_Accessible		# line 79, column 13
	movw	$4,-1030(%ebp) 
.Lab3:
.LN10:
	.stabn  68,0,81,.LN10-BasicIO_Accessible		# line 81, column 5
	movswl	-1030(%ebp),%eax
	pushl	%eax
	leal	-1028(%ebp),%eax
	pushl	%eax
	call	access
	addl	$8, %esp
	cmpl	$0,%eax
	sete	%al
	leave
	ret
.LN11:
	.stabn  68,0,82,.LN11-BasicIO_Accessible		# line 82, column 0
	call	ReturnErr_
.LBE2:
	leave
	ret
	.Lab2 = 1032
	.stabs "amode:6",128,0,2,-1030
	.stabs "s:19",128,0,1024,-1028
	.stabs "ForWriting:p1",160,0,1,16
	.stabs "name:p21=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB2-BasicIO_Accessible
	.stabn 224,0,0,.LBE2-BasicIO_Accessible
	.stabs "BasicIO_Write:F16",36,0,0,BasicIO_Write
	.align 4
BasicIO_Write:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab6, %esp
.LN12:
	.stabn  68,0,65,.LN12-BasicIO_Write		# line 65, column 3
.LBB3:
.LN13:
	.stabn  68,0,66,.LN13-BasicIO_Write		# line 66, column 12
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	write
	addl	$12, %esp
	movl	%eax,-8(%ebp) 
.LN14:
	.stabn  68,0,67,.LN14-BasicIO_Write		# line 67, column 0
.LBE3:
	leave
	ret
	.Lab6 = 8
	.stabs "result:7",128,0,4,-8
	.stabs "n:p7",160,0,4,16
	.stabs "x:p15",160,0,4,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB3-BasicIO_Write
	.stabn 224,0,0,.LBE3-BasicIO_Write
	.stabs "BasicIO_Read:F16",36,0,0,BasicIO_Read
	.align 4
BasicIO_Read:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab7, %esp
.LN15:
	.stabn  68,0,59,.LN15-BasicIO_Read		# line 59, column 3
.LBB4:
.LN16:
	.stabn  68,0,60,.LN16-BasicIO_Read		# line 60, column 15
	movl	20(%ebp),%eax
	pushl	%eax
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	read
	addl	$12, %esp
	popl	%ebx
	movl	%eax,(%ebx) 
.LN17:
	.stabn  68,0,61,.LN17-BasicIO_Read		# line 61, column 0
.LBE4:
	leave
	ret
	.Lab7 = 4
	.stabs "bytesread:v7",160,0,4,20
	.stabs "n:p7",160,0,4,16
	.stabs "x:p15",160,0,4,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB4-BasicIO_Read
	.stabn 224,0,0,.LBE4-BasicIO_Read
	.stabs "BasicIO_Close:F16",36,0,0,BasicIO_Close
	.align 4
BasicIO_Close:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab8, %esp
.LN18:
	.stabn  68,0,52,.LN18-BasicIO_Close		# line 52, column 3
.LBB5:
.LN19:
	.stabn  68,0,53,.LN19-BasicIO_Close		# line 53, column 6
	cmpl	$0,8(%ebp)
	je	.Lab9
.Lab11:
	cmpl	$1,8(%ebp)
	je	.Lab9
.Lab10:
.LN20:
	.stabn  68,0,54,.LN20-BasicIO_Close		# line 54, column 16
	pushl	8(%ebp)
	call	close
	addl	$4, %esp
	movl	%eax,-8(%ebp) 
.Lab9:
.LN21:
	.stabn  68,0,55,.LN21-BasicIO_Close		# line 55, column 0
.LBE5:
	leave
	ret
	.Lab8 = 8
	.stabs "result:7",128,0,4,-8
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB5-BasicIO_Close
	.stabn 224,0,0,.LBE5-BasicIO_Close
	.stabs "BasicIO_OpenOutput:F16",36,0,0,BasicIO_OpenOutput
	.align 4
BasicIO_OpenOutput:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab12, %esp
.LN22:
	.stabn  68,0,40,.LN22-BasicIO_OpenOutput		# line 40, column 3
.LBB6:
.LN23:
	.stabn  68,0,41,.LN23-BasicIO_OpenOutput		# line 41, column 5
	movl	12(%ebp),%eax
	cmpb	$45,(%eax)
	jne	.Lab15
.Lab16:
	cmpl	$0,16(%ebp)
	je	.Lab14
.Lab17:
	movl	12(%ebp),%eax
	cmpb	$0,1(%eax)
	jne	.Lab15
.Lab14:
.LN24:
	.stabn  68,0,42,.LN24-BasicIO_OpenOutput		# line 42, column 14
	movl	8(%ebp),%eax
	movl	$1,(%eax) 
	jmp	.Lab13
.Lab15:
.LN25:
	.stabn  68,0,44,.LN25-BasicIO_OpenOutput		# line 44, column 9
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	$1023
	leal	-1028(%ebp),%eax
	pushl	%eax
	call	Strings1_Assign
	addl	$16, %esp
.LN26:
	.stabn  68,0,45,.LN26-BasicIO_OpenOutput		# line 45, column 14
	movl	8(%ebp),%eax
	pushl	%eax
	pushl	$438
	leal	-1028(%ebp),%eax
	pushl	%eax
	call	creat
	addl	$8, %esp
	popl	%ebx
	movl	%eax,(%ebx) 
.Lab13:
.LN27:
	.stabn  68,0,46,.LN27-BasicIO_OpenOutput		# line 46, column 0
.LBE6:
	leave
	ret
	.Lab12 = 1028
	.stabs "s:19",128,0,1024,-1028
	.stabs "name:p22=s8start:*2,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:v7",160,0,4,8
	.stabn 192,0,0,.LBB6-BasicIO_OpenOutput
	.stabn 224,0,0,.LBE6-BasicIO_OpenOutput
	.stabs "BasicIO_OpenInput:F16",36,0,0,BasicIO_OpenInput
	.align 4
BasicIO_OpenInput:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab18, %esp
.LN28:
	.stabn  68,0,28,.LN28-BasicIO_OpenInput		# line 28, column 3
.LBB7:
.LN29:
	.stabn  68,0,29,.LN29-BasicIO_OpenInput		# line 29, column 5
	movl	12(%ebp),%eax
	cmpb	$45,(%eax)
	jne	.Lab21
.Lab22:
	cmpl	$0,16(%ebp)
	je	.Lab20
.Lab23:
	movl	12(%ebp),%eax
	cmpb	$0,1(%eax)
	jne	.Lab21
.Lab20:
.LN30:
	.stabn  68,0,30,.LN30-BasicIO_OpenInput		# line 30, column 13
	movl	8(%ebp),%eax
	movl	$0,(%eax) 
	jmp	.Lab19
.Lab21:
.LN31:
	.stabn  68,0,32,.LN31-BasicIO_OpenInput		# line 32, column 8
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	$1023
	leal	-1028(%ebp),%eax
	pushl	%eax
	call	Strings1_Assign
	addl	$16, %esp
.LN32:
	.stabn  68,0,33,.LN32-BasicIO_OpenInput		# line 33, column 13
	movl	8(%ebp),%eax
	pushl	%eax
	pushl	$0
	leal	-1028(%ebp),%eax
	pushl	%eax
	call	open
	addl	$8, %esp
	popl	%ebx
	movl	%eax,(%ebx) 
.Lab19:
.LN33:
	.stabn  68,0,34,.LN33-BasicIO_OpenInput		# line 34, column 0
.LBE7:
	leave
	ret
	.Lab18 = 1028
	.stabs "s:19",128,0,1024,-1028
	.stabs "name:p23=s8start:*2,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:v7",160,0,4,8
	.stabn 192,0,0,.LBB7-BasicIO_OpenInput
	.stabn 224,0,0,.LBE7-BasicIO_OpenInput
	.stabs "BasicIO:F16",36,0,0,BasicIO
	.align 4
BasicIO:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab24, %esp
.LN34:
	.stabn  68,0,91,.LN34-BasicIO		# line 91, column 1
.LBB8:
.LN35:
	.stabn  68,0,92,.LN35-BasicIO		# line 92, column 0
.LBE8:
	leave
	ret
	.Lab24 = 4
	.stabn 192,0,0,.LBB8-BasicIO
	.stabn 224,0,0,.LBE8-BasicIO
	.stabs "BasicIO_s:Gs1DONE:1,0,8;;",32,0,0,0
