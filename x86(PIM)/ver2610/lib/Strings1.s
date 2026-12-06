	.text
	.stabs "/mnt/mocka32/ver2610/lib/",100,0,0,.LBB0
	.stabs "Strings1.mod",100,0,0,.LBB0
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
	.globl	Strings1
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
	.stabs "Strings1_CAPS:F16",36,0,0,Strings1_CAPS
	.align 4
Strings1_CAPS:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,218,.LN1-Strings1_CAPS		# line 218, column 3
.LBB1:
.LN2:
	.stabn  68,0,219,.LN2-Strings1_CAPS		# line 219, column 5
	movl	12(%ebp),%eax
	movl	%eax,-12(%ebp) 
	cmpl	$0,-12(%ebp)
	jb	.Lab2
	movl	$0,-8(%ebp) 
	movl	-12(%ebp),%eax
	movl	%eax,-16(%ebp) 
.Lab3:
.LN3:
	.stabn  68,0,220,.LN3-Strings1_CAPS		# line 220, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab4
.Lab5:
.LN4:
	.stabn  68,0,220,.LN4-Strings1_CAPS		# line 220, column 32
	leave
	ret
.Lab4:
.LN5:
	.stabn  68,0,221,.LN5-Strings1_CAPS		# line 221, column 15
	movl	-8(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	cmpb	$97,%al
	jl	.Lab6
	cmpb	$122,%al
	jg	.Lab6
	subb	$32,%al
.Lab6:
	movb	%al,(%ebx) 
.LN6:
	.stabn  68,0,219,.LN6-Strings1_CAPS		# line 219, column 5
	movl	-8(%ebp),%eax
	cmpl	-16(%ebp),%eax
	jae	.Lab2
	incl	-8(%ebp) 
	jmp	.Lab3
.Lab2:
.LN7:
	.stabn  68,0,220,.LN7-Strings1_CAPS		# line 220, column 0
.LBE1:
	leave
	ret
	.Lab1 = 16
	.stabs "ix:4",128,0,4,-8
	.stabs "str:p19=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB1-Strings1_CAPS
	.stabn 224,0,0,.LBE1-Strings1_CAPS
	.stabs "Strings1_compare:F7",36,0,0,Strings1_compare
	.align 4
Strings1_compare:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab7, %esp
	movl	12(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	8(%ebp),%esi
	movl	%edi,8(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
	movl	20(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	16(%ebp),%esi
	movl	%edi,16(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
.LN8:
	.stabn  68,0,194,.LN8-Strings1_compare		# line 194, column 3
.LBB2:
.LN9:
	.stabn  68,0,195,.LN9-Strings1_compare		# line 195, column 8
	movl	$0,-8(%ebp) 
	jmp	.Lab8
.Lab9:
.LN10:
	.stabn  68,0,197,.LN10-Strings1_compare		# line 197, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%bl
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	(%eax),%bl
	jae	.Lab13
.Lab12:
.LN11:
	.stabn  68,0,198,.LN11-Strings1_compare		# line 198, column 9
	movl	$-1,%eax
	leave
	ret
	jmp	.Lab11
.Lab13:
.LN12:
	.stabn  68,0,199,.LN12-Strings1_compare		# line 199, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%bl
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	(%eax),%bl
	jbe	.Lab16
.Lab15:
.LN13:
	.stabn  68,0,200,.LN13-Strings1_compare		# line 200, column 9
	movl	$1,%eax
	leave
	ret
	jmp	.Lab14
.Lab16:
.LN14:
	.stabn  68,0,201,.LN14-Strings1_compare		# line 201, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab17
.Lab18:
.LN15:
	.stabn  68,0,202,.LN15-Strings1_compare		# line 202, column 9
	movl	$0,%eax
	leave
	ret
.Lab17:
.Lab14:
.Lab11:
.LN16:
	.stabn  68,0,204,.LN16-Strings1_compare		# line 204, column 7
	incl	-8(%ebp) 
.Lab8:
.LN17:
	.stabn  68,0,196,.LN17-Strings1_compare		# line 196, column 29
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab10
.Lab19:
	movl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	jbe	.Lab9
.Lab10:
.LN18:
	.stabn  68,0,206,.LN18-Strings1_compare		# line 206, column 5
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab22
.Lab21:
.LN19:
	.stabn  68,0,207,.LN19-Strings1_compare		# line 207, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab25
.Lab24:
.LN20:
	.stabn  68,0,207,.LN20-Strings1_compare		# line 207, column 31
	movl	$0,%eax
	leave
	ret
	jmp	.Lab23
.Lab25:
.LN21:
	.stabn  68,0,207,.LN21-Strings1_compare		# line 207, column 45
	movl	$1,%eax
	leave
	ret
.Lab23:
	jmp	.Lab20
.Lab22:
.LN22:
	.stabn  68,0,208,.LN22-Strings1_compare		# line 208, column 5
	movl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	ja	.Lab28
.Lab27:
.LN23:
	.stabn  68,0,209,.LN23-Strings1_compare		# line 209, column 7
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab31
.Lab30:
.LN24:
	.stabn  68,0,209,.LN24-Strings1_compare		# line 209, column 31
	movl	$0,%eax
	leave
	ret
	jmp	.Lab29
.Lab31:
.LN25:
	.stabn  68,0,209,.LN25-Strings1_compare		# line 209, column 45
	movl	$-1,%eax
	leave
	ret
.Lab29:
	jmp	.Lab26
.Lab28:
.LN26:
	.stabn  68,0,211,.LN26-Strings1_compare		# line 211, column 7
	movl	$0,%eax
	leave
	ret
.Lab26:
.Lab20:
.LN27:
	.stabn  68,0,212,.LN27-Strings1_compare		# line 212, column 0
	call	ReturnErr_
.LBE2:
	leave
	ret
	.Lab7 = 8
	.stabs "ix:4",128,0,4,-8
	.stabs "s2:p20=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "s1:p20",160,0,8,8
	.stabn 192,0,0,.LBB2-Strings1_compare
	.stabn 224,0,0,.LBE2-Strings1_compare
	.stabs "Strings1_Concat:F16",36,0,0,Strings1_Concat
	.align 4
Strings1_Concat:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab32, %esp
	movl	12(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	8(%ebp),%esi
	movl	%edi,8(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
	movl	20(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	16(%ebp),%esi
	movl	%edi,16(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
.LN28:
	.stabn  68,0,172,.LN28-Strings1_Concat		# line 172, column 3
.LBB3:
.LN29:
	.stabn  68,0,174,.LN29-Strings1_Concat		# line 174, column 7
	movl	$0,-8(%ebp) 
.Lab33:
.LN30:
	.stabn  68,0,176,.LN30-Strings1_Concat		# line 176, column 17
	movl	-8(%ebp),%ebx
 	addl	24(%ebp),%ebx 
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN31:
	.stabn  68,0,177,.LN31-Strings1_Concat		# line 177, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab35
.Lab36:
.LN32:
	.stabn  68,0,177,.LN32-Strings1_Concat		# line 177, column 30
	jmp	.Lab34
.Lab35:
.LN33:
	.stabn  68,0,178,.LN33-Strings1_Concat		# line 178, column 7
	movl	-8(%ebp),%eax
	cmpl	28(%ebp),%eax
	jne	.Lab37
.Lab38:
.LN34:
	.stabn  68,0,178,.LN34-Strings1_Concat		# line 178, column 33
	leave
	ret
.Lab37:
.LN35:
	.stabn  68,0,179,.LN35-Strings1_Concat		# line 179, column 7
	incl	-8(%ebp) 
.LN36:
	.stabn  68,0,180,.LN36-Strings1_Concat		# line 180, column 7
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	jbe	.Lab39
.Lab40:
.LN37:
	.stabn  68,0,180,.LN37-Strings1_Concat		# line 180, column 29
	jmp	.Lab34
.Lab39:
	jmp	.Lab33
.Lab34:
.LN38:
	.stabn  68,0,183,.LN38-Strings1_Concat		# line 183, column 5
	movl	20(%ebp),%eax
	movl	%eax,-16(%ebp) 
	cmpl	$0,-16(%ebp)
	jb	.Lab41
	movl	$0,-12(%ebp) 
	movl	-16(%ebp),%eax
	movl	%eax,-20(%ebp) 
.Lab42:
.LN39:
	.stabn  68,0,184,.LN39-Strings1_Concat		# line 184, column 17
	movl	-8(%ebp),%ebx
 	addl	24(%ebp),%ebx 
	movl	-12(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN40:
	.stabn  68,0,185,.LN40-Strings1_Concat		# line 185, column 7
	movl	-12(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab43
.Lab44:
.LN41:
	.stabn  68,0,185,.LN41-Strings1_Concat		# line 185, column 30
	leave
	ret
.Lab43:
.LN42:
	.stabn  68,0,186,.LN42-Strings1_Concat		# line 186, column 7
	incl	-8(%ebp) 
.LN43:
	.stabn  68,0,187,.LN43-Strings1_Concat		# line 187, column 7
	movl	-8(%ebp),%eax
	cmpl	28(%ebp),%eax
	jbe	.Lab45
.Lab46:
.LN44:
	.stabn  68,0,187,.LN44-Strings1_Concat		# line 187, column 33
	leave
	ret
.Lab45:
.LN45:
	.stabn  68,0,183,.LN45-Strings1_Concat		# line 183, column 5
	movl	-12(%ebp),%eax
	cmpl	-20(%ebp),%eax
	jae	.Lab41
	incl	-12(%ebp) 
	jmp	.Lab42
.Lab41:
.LN46:
	.stabn  68,0,189,.LN46-Strings1_Concat		# line 189, column 15
	movl	-8(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$0,(%eax) 
.LN47:
	.stabn  68,0,190,.LN47-Strings1_Concat		# line 190, column 0
.LBE3:
	leave
	ret
	.Lab32 = 20
	.stabs "j:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "result:p21=s8start:*2,0,32;high:5,32,32;;",160,0,8,24
	.stabs "s2:p22=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "s1:p22",160,0,8,8
	.stabn 192,0,0,.LBB3-Strings1_Concat
	.stabn 224,0,0,.LBE3-Strings1_Concat
	.stabs "Strings1_Copy:F16",36,0,0,Strings1_Copy
	.align 4
Strings1_Copy:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab47, %esp
	movl	12(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	8(%ebp),%esi
	movl	%edi,8(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
.LN48:
	.stabn  68,0,152,.LN48-Strings1_Copy		# line 152, column 3
.LBB4:
.LN49:
	.stabn  68,0,152,.LN49-Strings1_Copy		# line 152, column 16
	movl	24(%ebp),%eax
	movb	$0,(%eax) 
.LN50:
	.stabn  68,0,154,.LN50-Strings1_Copy		# line 154, column 5
	cmpl	$0,20(%ebp)
	jne	.Lab48
.Lab49:
.LN51:
	.stabn  68,0,154,.LN51-Strings1_Copy		# line 154, column 21
	leave
	ret
.Lab48:
.LN52:
	.stabn  68,0,155,.LN52-Strings1_Copy		# line 155, column 7
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	Strings1_Length
	addl	$8, %esp
	movl	%eax,-12(%ebp) 
.LN53:
	.stabn  68,0,157,.LN53-Strings1_Copy		# line 157, column 5
	movl	16(%ebp),%eax
	cmpl	-12(%ebp),%eax
	jb	.Lab50
.Lab51:
.LN54:
	.stabn  68,0,157,.LN54-Strings1_Copy		# line 157, column 22
	leave
	ret
.Lab50:
.LN55:
	.stabn  68,0,159,.LN55-Strings1_Copy		# line 159, column 5
	movl	-12(%ebp),%eax
 	subl	16(%ebp),%eax 
	cmpl	%eax,20(%ebp)
	jbe	.Lab52
.Lab53:
.LN56:
	.stabn  68,0,159,.LN56-Strings1_Copy		# line 159, column 31
	movl	-12(%ebp),%eax
 	subl	16(%ebp),%eax 
	movl	%eax,20(%ebp) 
.Lab52:
.LN57:
	.stabn  68,0,161,.LN57-Strings1_Copy		# line 161, column 5
	movl	20(%ebp),%eax
	cmpl	28(%ebp),%eax
	jbe	.Lab56
.Lab55:
.LN58:
	.stabn  68,0,162,.LN58-Strings1_Copy		# line 162, column 11
	movl	$1,%eax
 	addl	28(%ebp),%eax 
	movl	%eax,20(%ebp) 
	jmp	.Lab54
.Lab56:
.LN59:
	.stabn  68,0,164,.LN59-Strings1_Copy		# line 164, column 16
	movl	20(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$0,(%eax) 
.Lab54:
.LN60:
	.stabn  68,0,166,.LN60-Strings1_Copy		# line 166, column 5
	movl	20(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-16(%ebp) 
	cmpl	$0,-16(%ebp)
	jb	.Lab57
	movl	$0,-8(%ebp) 
	movl	-16(%ebp),%eax
	movl	%eax,-20(%ebp) 
.Lab58:
.LN61:
	.stabn  68,0,166,.LN61-Strings1_Copy		# line 166, column 37
	movl	-8(%ebp),%ebx
 	addl	24(%ebp),%ebx 
	movl	16(%ebp),%eax
 	addl	-8(%ebp),%eax 
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN62:
	.stabn  68,0,166,.LN62-Strings1_Copy		# line 166, column 5
	movl	-8(%ebp),%eax
	cmpl	-20(%ebp),%eax
	jae	.Lab57
	incl	-8(%ebp) 
	jmp	.Lab58
.Lab57:
.LN63:
	.stabn  68,0,167,.LN63-Strings1_Copy		# line 167, column 0
.LBE4:
	leave
	ret
	.Lab47 = 20
	.stabs "L:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "res:p23=s8start:*2,0,32;high:5,32,32;;",160,0,8,24
	.stabs "len:p4",160,0,4,20
	.stabs "inx:p4",160,0,4,16
	.stabs "str:p24=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB4-Strings1_Copy
	.stabn 224,0,0,.LBE4-Strings1_Copy
	.stabs "Strings1_pos:F4",36,0,0,Strings1_pos
	.align 4
Strings1_pos:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab59, %esp
	movl	12(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	8(%ebp),%esi
	movl	%edi,8(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
	movl	20(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	16(%ebp),%esi
	movl	%edi,16(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
.LN64:
	.stabn  68,0,123,.LN64-Strings1_pos		# line 123, column 3
.LBB5:
.LN65:
	.stabn  68,0,124,.LN65-Strings1_pos		# line 124, column 11
	movl	$0,-8(%ebp) 
.LN66:
	.stabn  68,0,125,.LN66-Strings1_pos		# line 125, column 14
	movl	$1,%eax
 	addl	20(%ebp),%eax 
	movl	%eax,-20(%ebp) 
.Lab60:
	jmp	.Lab62
.Lab63:
.LN67:
	.stabn  68,0,129,.LN67-Strings1_pos		# line 129, column 9
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	je	.Lab66
.Lab67:
	movl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	jne	.Lab65
.Lab66:
.LN68:
	.stabn  68,0,130,.LN68-Strings1_pos		# line 130, column 11
	movl	-20(%ebp),%eax
	leave
	ret
.Lab65:
.LN69:
	.stabn  68,0,132,.LN69-Strings1_pos		# line 132, column 9
	incl	-8(%ebp) 
.Lab62:
.LN70:
	.stabn  68,0,128,.LN70-Strings1_pos		# line 128, column 24
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%bl
	movl	8(%ebp),%eax
	cmpb	(%eax),%bl
	jne	.Lab63
.Lab64:
.LN71:
	.stabn  68,0,135,.LN71-Strings1_pos		# line 135, column 9
	movl	$1,%eax
 	addl	-8(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.LN72:
	.stabn  68,0,135,.LN72-Strings1_pos		# line 135, column 26
	movl	$1,-16(%ebp) 
.Lab68:
.LN73:
	.stabn  68,0,137,.LN73-Strings1_pos		# line 137, column 9
	movl	-16(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab71
.Lab73:
	movl	-16(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab72
.Lab71:
.LN74:
	.stabn  68,0,138,.LN74-Strings1_pos		# line 138, column 11
	movl	-8(%ebp),%eax
	leave
	ret
	jmp	.Lab70
.Lab72:
.LN75:
	.stabn  68,0,139,.LN75-Strings1_pos		# line 139, column 9
	movl	-12(%ebp),%eax
	cmpl	20(%ebp),%eax
	ja	.Lab75
.Lab76:
	movl	-12(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab74
.Lab75:
.LN76:
	.stabn  68,0,140,.LN76-Strings1_pos		# line 140, column 11
	movl	-20(%ebp),%eax
	leave
	ret
.Lab74:
.Lab70:
.LN77:
	.stabn  68,0,142,.LN77-Strings1_pos		# line 142, column 9
	movl	-12(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%bl
	movl	-16(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	(%eax),%bl
	je	.Lab77
.Lab78:
.LN78:
	.stabn  68,0,142,.LN78-Strings1_pos		# line 142, column 36
	jmp	.Lab69
.Lab77:
.LN79:
	.stabn  68,0,143,.LN79-Strings1_pos		# line 143, column 9
	incl	-12(%ebp) 
.LN80:
	.stabn  68,0,143,.LN80-Strings1_pos		# line 143, column 19
	incl	-16(%ebp) 
	jmp	.Lab68
.Lab69:
.LN81:
	.stabn  68,0,145,.LN81-Strings1_pos		# line 145, column 7
	incl	-8(%ebp) 
	jmp	.Lab60
.Lab61:
.LN82:
	.stabn  68,0,146,.LN82-Strings1_pos		# line 146, column 0
	call	ReturnErr_
.LBE5:
	leave
	ret
	.Lab59 = 20
	.stabs "NotFound:4",128,0,4,-20
	.stabs "j:4",128,0,4,-16
	.stabs "i:4",128,0,4,-12
	.stabs "Found:4",128,0,4,-8
	.stabs "str:p25=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "substr:p25",160,0,8,8
	.stabn 192,0,0,.LBB5-Strings1_pos
	.stabn 224,0,0,.LBE5-Strings1_pos
	.stabs "Strings1_Delete:F16",36,0,0,Strings1_Delete
	.align 4
Strings1_Delete:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab79, %esp
.LN83:
	.stabn  68,0,110,.LN83-Strings1_Delete		# line 110, column 3
.LBB6:
.LN84:
	.stabn  68,0,111,.LN84-Strings1_Delete		# line 111, column 5
	cmpl	$0,20(%ebp)
	jne	.Lab80
.Lab81:
.LN85:
	.stabn  68,0,111,.LN85-Strings1_Delete		# line 111, column 21
	leave
	ret
.Lab80:
.LN86:
	.stabn  68,0,112,.LN86-Strings1_Delete		# line 112, column 7
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	Strings1_Length
	addl	$8, %esp
	movl	%eax,-12(%ebp) 
.LN87:
	.stabn  68,0,113,.LN87-Strings1_Delete		# line 113, column 5
	movl	16(%ebp),%eax
	cmpl	-12(%ebp),%eax
	ja	.Lab83
.Lab84:
	cmpl	$0,-12(%ebp)
	jne	.Lab82
.Lab83:
.LN88:
	.stabn  68,0,113,.LN88-Strings1_Delete		# line 113, column 34
	leave
	ret
.Lab82:
.LN89:
	.stabn  68,0,114,.LN89-Strings1_Delete		# line 114, column 5
	movl	20(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpl	-12(%ebp),%eax
	jb	.Lab85
.Lab86:
.LN90:
	.stabn  68,0,114,.LN90-Strings1_Delete		# line 114, column 37
	movl	16(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	$0,(%eax) 
.LN91:
	.stabn  68,0,114,.LN91-Strings1_Delete		# line 114, column 48
	leave
	ret
.Lab85:
.LN92:
	.stabn  68,0,115,.LN92-Strings1_Delete		# line 115, column 5
	movl	20(%ebp),%eax
 	addl	16(%ebp),%eax 
	movl	%eax,-16(%ebp) 
	movl	-12(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-20(%ebp) 
	movl	-16(%ebp),%eax
	cmpl	-20(%ebp),%eax
	ja	.Lab87
	movl	-16(%ebp),%eax
	movl	%eax,-8(%ebp) 
	movl	-20(%ebp),%eax
	movl	%eax,-24(%ebp) 
.Lab88:
.LN93:
	.stabn  68,0,116,.LN93-Strings1_Delete		# line 116, column 18
	movl	-8(%ebp),%ebx
 	subl	20(%ebp),%ebx 
 	addl	8(%ebp),%ebx 
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN94:
	.stabn  68,0,115,.LN94-Strings1_Delete		# line 115, column 5
	movl	-8(%ebp),%eax
	cmpl	-24(%ebp),%eax
	jae	.Lab87
	incl	-8(%ebp) 
	jmp	.Lab88
.Lab87:
.LN95:
	.stabn  68,0,118,.LN95-Strings1_Delete		# line 118, column 16
	movl	-12(%ebp),%eax
 	subl	20(%ebp),%eax 
 	addl	8(%ebp),%eax 
	movb	$0,(%eax) 
.LN96:
	.stabn  68,0,119,.LN96-Strings1_Delete		# line 119, column 0
.LBE6:
	leave
	ret
	.Lab79 = 24
	.stabs "L:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "len:p4",160,0,4,20
	.stabs "inx:p4",160,0,4,16
	.stabs "str:p26=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB6-Strings1_Delete
	.stabn 224,0,0,.LBE6-Strings1_Delete
	.stabs "Strings1_Insert:F16",36,0,0,Strings1_Insert
	.align 4
Strings1_Insert:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab89, %esp
	movl	12(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	8(%ebp),%esi
	movl	%edi,8(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
.LN97:
	.stabn  68,0,97,.LN97-Strings1_Insert		# line 97, column 3
.LBB7:
.LN98:
	.stabn  68,0,98,.LN98-Strings1_Insert		# line 98, column 9
	movl	24(%ebp),%eax
	movl	%eax,-8(%ebp) 
.LN99:
	.stabn  68,0,99,.LN99-Strings1_Insert		# line 99, column 7
	pushl	20(%ebp)
	pushl	16(%ebp)
	call	Strings1_Length
	addl	$8, %esp
	movl	%eax,-20(%ebp) 
.LN100:
	.stabn  68,0,100,.LN100-Strings1_Insert		# line 100, column 7
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	Strings1_Length
	addl	$8, %esp
	movl	%eax,-16(%ebp) 
.LN101:
	.stabn  68,0,101,.LN101-Strings1_Insert		# line 101, column 5
	movl	-8(%ebp),%eax
	cmpl	-20(%ebp),%eax
	ja	.Lab91
.Lab92:
	cmpl	$0,-16(%ebp)
	jne	.Lab90
.Lab91:
.LN102:
	.stabn  68,0,101,.LN102-Strings1_Insert		# line 101, column 34
	leave
	ret
.Lab90:
.LN103:
	.stabn  68,0,102,.LN103-Strings1_Insert		# line 102, column 5
	movl	20(%ebp),%eax
 	subl	-16(%ebp),%eax 
	cmpl	%eax,-20(%ebp)
	jbe	.Lab93
.Lab94:
.LN104:
	.stabn  68,0,102,.LN104-Strings1_Insert		# line 102, column 34
	movl	20(%ebp),%eax
 	subl	-16(%ebp),%eax 
	movl	%eax,-20(%ebp) 
.Lab93:
.LN105:
	.stabn  68,0,103,.LN105-Strings1_Insert		# line 103, column 5
	movl	-20(%ebp),%eax
	movl	%eax,-24(%ebp) 
	movl	-8(%ebp),%eax
	movl	%eax,-28(%ebp) 
	movl	-24(%ebp),%eax
	cmpl	-28(%ebp),%eax
	jb	.Lab95
	movl	-24(%ebp),%eax
	movl	%eax,-12(%ebp) 
	movl	-28(%ebp),%eax
	movl	%eax,-32(%ebp) 
.Lab96:
.LN106:
	.stabn  68,0,103,.LN106-Strings1_Insert		# line 103, column 41
	movl	-16(%ebp),%ebx
 	addl	-12(%ebp),%ebx 
 	addl	16(%ebp),%ebx 
	movl	-12(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN107:
	.stabn  68,0,103,.LN107-Strings1_Insert		# line 103, column 5
	movl	-12(%ebp),%eax
	cmpl	-32(%ebp),%eax
	jbe	.Lab95
	decl	-12(%ebp) 
	jmp	.Lab96
.Lab95:
.LN108:
	.stabn  68,0,104,.LN108-Strings1_Insert		# line 104, column 5
	movl	20(%ebp),%eax
 	subl	-8(%ebp),%eax 
	cmpl	%eax,-16(%ebp)
	jbe	.Lab97
.Lab98:
.LN109:
	.stabn  68,0,104,.LN109-Strings1_Insert		# line 104, column 36
	movl	20(%ebp),%eax
 	subl	-8(%ebp),%eax 
 	addl	$1,%eax 
	movl	%eax,-16(%ebp) 
.Lab97:
.LN110:
	.stabn  68,0,105,.LN110-Strings1_Insert		# line 105, column 5
	movl	-16(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-36(%ebp) 
	cmpl	$0,-36(%ebp)
	jb	.Lab99
	movl	$0,-12(%ebp) 
	movl	-36(%ebp),%eax
	movl	%eax,-40(%ebp) 
.Lab100:
.LN111:
	.stabn  68,0,105,.LN111-Strings1_Insert		# line 105, column 39
	movl	-12(%ebp),%ebx
 	addl	-8(%ebp),%ebx 
 	addl	16(%ebp),%ebx 
	movl	-12(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN112:
	.stabn  68,0,105,.LN112-Strings1_Insert		# line 105, column 5
	movl	-12(%ebp),%eax
	cmpl	-40(%ebp),%eax
	jae	.Lab99
	incl	-12(%ebp) 
	jmp	.Lab100
.Lab99:
.LN113:
	.stabn  68,0,106,.LN113-Strings1_Insert		# line 106, column 0
.LBE7:
	leave
	ret
	.Lab89 = 40
	.stabs "L:4",128,0,4,-20
	.stabs "l:4",128,0,4,-16
	.stabs "i:4",128,0,4,-12
	.stabs "inx:4",128,0,4,-8
	.stabs "Inx:p4",160,0,4,24
	.stabs "str:p27=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "substr:p28=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB7-Strings1_Insert
	.stabn 224,0,0,.LBE7-Strings1_Insert
	.stabs "Strings1_Length:F4",36,0,0,Strings1_Length
	.align 4
Strings1_Length:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab101, %esp
.LN114:
	.stabn  68,0,80,.LN114-Strings1_Length		# line 80, column 1
.LBB8:
.LN115:
	.stabn  68,0,81,.LN115-Strings1_Length		# line 81, column 5
	movl	$0,-8(%ebp) 
.Lab102:
.LN116:
	.stabn  68,0,83,.LN116-Strings1_Length		# line 83, column 5
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab106
.Lab105:
.LN117:
	.stabn  68,0,84,.LN117-Strings1_Length		# line 84, column 15
	movl	-8(%ebp),%eax
	movl	%eax,-12(%ebp) 
.LN118:
	.stabn  68,0,84,.LN118-Strings1_Length		# line 84, column 21
	jmp	.Lab103
	jmp	.Lab104
.Lab106:
.LN119:
	.stabn  68,0,85,.LN119-Strings1_Length		# line 85, column 5
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	jne	.Lab109
.Lab108:
.LN120:
	.stabn  68,0,86,.LN120-Strings1_Length		# line 86, column 15
	movl	$1,%eax
 	addl	-8(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.LN121:
	.stabn  68,0,86,.LN121-Strings1_Length		# line 86, column 25
	jmp	.Lab103
	jmp	.Lab107
.Lab109:
.LN122:
	.stabn  68,0,88,.LN122-Strings1_Length		# line 88, column 11
	incl	-8(%ebp) 
.Lab107:
.Lab104:
	jmp	.Lab102
.Lab103:
.LN123:
	.stabn  68,0,91,.LN123-Strings1_Length		# line 91, column 3
	movl	-12(%ebp),%eax
	leave
	ret
.LN124:
	.stabn  68,0,92,.LN124-Strings1_Length		# line 92, column 0
	call	ReturnErr_
.LBE8:
	leave
	ret
	.Lab101 = 12
	.stabs "len:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "str:p29=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB8-Strings1_Length
	.stabn 224,0,0,.LBE8-Strings1_Length
	.stabs "Strings1_StrEq:F1",36,0,0,Strings1_StrEq
	.align 4
Strings1_StrEq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab110, %esp
.LN125:
	.stabn  68,0,62,.LN125-Strings1_StrEq		# line 62, column 4
.LBB9:
.LN126:
	.stabn  68,0,63,.LN126-Strings1_StrEq		# line 63, column 13
	movl	12(%ebp),%eax
	movw	%ax,-8(%ebp) 
.LN127:
	.stabn  68,0,63,.LN127-Strings1_StrEq		# line 63, column 32
	movl	20(%ebp),%eax
	movw	%ax,-10(%ebp) 
.LN128:
	.stabn  68,0,64,.LN128-Strings1_StrEq		# line 64, column 9
	movw	$0,-6(%ebp) 
.Lab111:
.LN129:
	.stabn  68,0,66,.LN129-Strings1_StrEq		# line 66, column 10
	movw	-6(%ebp),%ax
	cmpw	-8(%ebp),%ax
	ja	.Lab114
.Lab115:
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab113
.Lab114:
.LN130:
	.stabn  68,0,67,.LN130-Strings1_StrEq		# line 67, column 13
	movw	-6(%ebp),%ax
	cmpw	-10(%ebp),%ax
	ja	.Lab117
.Lab116:
	movzwl	-6(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab118
.Lab117:
	movb	$1,-16(%ebp) 
	jmp	.Lab119
.Lab118:
	movb	$0,-16(%ebp) 
.Lab119:
	movb	-16(%ebp),%al
	leave
	ret
.Lab113:
.LN131:
	.stabn  68,0,69,.LN131-Strings1_StrEq		# line 69, column 10
	movw	-6(%ebp),%ax
	cmpw	-10(%ebp),%ax
	ja	.Lab121
.Lab122:
	movzwl	-6(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab120
.Lab121:
.LN132:
	.stabn  68,0,70,.LN132-Strings1_StrEq		# line 70, column 13
	movw	-6(%ebp),%ax
	cmpw	-8(%ebp),%ax
	ja	.Lab124
.Lab123:
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab125
.Lab124:
	movb	$1,-20(%ebp) 
	jmp	.Lab126
.Lab125:
	movb	$0,-20(%ebp) 
.Lab126:
	movb	-20(%ebp),%al
	leave
	ret
.Lab120:
.LN133:
	.stabn  68,0,72,.LN133-Strings1_StrEq		# line 72, column 10
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%bl
	movzwl	-6(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	(%eax),%bl
	je	.Lab127
.Lab128:
.LN134:
	.stabn  68,0,72,.LN134-Strings1_StrEq		# line 72, column 30
	movb	$0,%al
	leave
	ret
.Lab127:
.LN135:
	.stabn  68,0,73,.LN135-Strings1_StrEq		# line 73, column 10
	incw	-6(%ebp) 
	jmp	.Lab111
.Lab112:
.LN136:
	.stabn  68,0,74,.LN136-Strings1_StrEq		# line 74, column 0
	call	ReturnErr_
.LBE9:
	leave
	ret
	.Lab110 = 20
	.stabs "yhigh:3",128,0,2,-10
	.stabs "xhigh:3",128,0,2,-8
	.stabs "i:3",128,0,2,-6
	.stabs "y:p30=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "x:p30",160,0,8,8
	.stabn 192,0,0,.LBB9-Strings1_StrEq
	.stabn 224,0,0,.LBE9-Strings1_StrEq
	.stabs "Strings1_Append:F16",36,0,0,Strings1_Append
	.align 4
Strings1_Append:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab129, %esp
.LN137:
	.stabn  68,0,47,.LN137-Strings1_Append		# line 47, column 4
.LBB10:
.LN138:
	.stabn  68,0,48,.LN138-Strings1_Append		# line 48, column 9
	movw	$0,-6(%ebp) 
.LN139:
	.stabn  68,0,48,.LN139-Strings1_Append		# line 48, column 26
	movl	20(%ebp),%eax
	movw	%ax,-10(%ebp) 
	jmp	.Lab130
.Lab131:
.LN140:
	.stabn  68,0,49,.LN140-Strings1_Append		# line 49, column 33
	incw	-6(%ebp) 
.Lab130:
.LN141:
	.stabn  68,0,49,.LN141-Strings1_Append		# line 49, column 21
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab131
.Lab132:
.LN142:
	.stabn  68,0,50,.LN142-Strings1_Append		# line 50, column 9
	movw	$0,-8(%ebp) 
.Lab133:
.LN143:
	.stabn  68,0,52,.LN143-Strings1_Append		# line 52, column 10
	movw	-8(%ebp),%ax
	cmpw	-10(%ebp),%ax
	jbe	.Lab135
.Lab136:
.LN144:
	.stabn  68,0,52,.LN144-Strings1_Append		# line 52, column 41
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	$0,(%eax) 
.LN145:
	.stabn  68,0,52,.LN145-Strings1_Append		# line 52, column 52
	jmp	.Lab134
.Lab135:
.LN146:
	.stabn  68,0,53,.LN146-Strings1_Append		# line 53, column 18
	movzwl	-6(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movzwl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN147:
	.stabn  68,0,53,.LN147-Strings1_Append		# line 53, column 32
	incw	-6(%ebp) 
.LN148:
	.stabn  68,0,54,.LN148-Strings1_Append		# line 54, column 10
	movzwl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab137
.Lab138:
.LN149:
	.stabn  68,0,54,.LN149-Strings1_Append		# line 54, column 37
	jmp	.Lab134
.Lab137:
.LN150:
	.stabn  68,0,55,.LN150-Strings1_Append		# line 55, column 10
	incw	-8(%ebp) 
	jmp	.Lab133
.Lab134:
.LN151:
	.stabn  68,0,56,.LN151-Strings1_Append		# line 56, column 0
.LBE10:
	leave
	ret
	.Lab129 = 12
	.stabs "suffixhigh:3",128,0,2,-10
	.stabs "k:3",128,0,2,-8
	.stabs "i:3",128,0,2,-6
	.stabs "suffix:p31=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "dest:p31",160,0,8,8
	.stabn 192,0,0,.LBB10-Strings1_Append
	.stabn 224,0,0,.LBE10-Strings1_Append
	.stabs "Strings1_Assign:F16",36,0,0,Strings1_Assign
	.align 4
Strings1_Assign:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab139, %esp
.LN152:
	.stabn  68,0,27,.LN152-Strings1_Assign		# line 27, column 4
.LBB11:
.LN153:
	.stabn  68,0,29,.LN153-Strings1_Assign		# line 29, column 11
	movl	12(%ebp),%eax
	movw	%ax,-8(%ebp) 
.LN154:
	.stabn  68,0,30,.LN154-Strings1_Assign		# line 30, column 6
	movzwl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	jbe	.Lab140
.Lab141:
.LN155:
	.stabn  68,0,31,.LN155-Strings1_Assign		# line 31, column 13
	movl	20(%ebp),%eax
	movw	%ax,-8(%ebp) 
.Lab140:
.LN156:
	.stabn  68,0,34,.LN156-Strings1_Assign		# line 34, column 8
	movw	$0,-6(%ebp) 
	jmp	.Lab142
.Lab143:
.LN157:
	.stabn  68,0,36,.LN157-Strings1_Assign		# line 36, column 15
	movzwl	-6(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movzwl	-6(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN158:
	.stabn  68,0,37,.LN158-Strings1_Assign		# line 37, column 8
	incw	-6(%ebp) 
.Lab142:
.LN159:
	.stabn  68,0,35,.LN159-Strings1_Assign		# line 35, column 24
	movw	-6(%ebp),%ax
	cmpw	-8(%ebp),%ax
	ja	.Lab144
.Lab145:
	movzwl	-6(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab143
.Lab144:
.LN160:
	.stabn  68,0,39,.LN160-Strings1_Assign		# line 39, column 6
	movzwl	-6(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab146
.Lab147:
.LN161:
	.stabn  68,0,40,.LN161-Strings1_Assign		# line 40, column 15
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	$0,(%eax) 
.Lab146:
.LN162:
	.stabn  68,0,41,.LN162-Strings1_Assign		# line 41, column 0
.LBE11:
	leave
	ret
	.Lab139 = 8
	.stabs "high:3",128,0,2,-8
	.stabs "i:3",128,0,2,-6
	.stabs "src:p32=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "dst:p32",160,0,8,8
	.stabn 192,0,0,.LBB11-Strings1_Assign
	.stabn 224,0,0,.LBE11-Strings1_Assign
	.stabs "Strings1_EmptyString:F16",36,0,0,Strings1_EmptyString
	.align 4
Strings1_EmptyString:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab148, %esp
.LN163:
	.stabn  68,0,18,.LN163-Strings1_EmptyString		# line 18, column 4
.LBB12:
.LN164:
	.stabn  68,0,19,.LN164-Strings1_EmptyString		# line 19, column 14
	movl	8(%ebp),%eax
	movb	$0,(%eax) 
.LN165:
	.stabn  68,0,20,.LN165-Strings1_EmptyString		# line 20, column 0
.LBE12:
	leave
	ret
	.Lab148 = 4
	.stabs "str:p33=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB12-Strings1_EmptyString
	.stabn 224,0,0,.LBE12-Strings1_EmptyString
	.stabs "Strings1:F16",36,0,0,Strings1
	.align 4
Strings1:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab149, %esp
.LN166:
	.stabn  68,0,225,.LN166-Strings1		# line 225, column 1
.LBB13:
.LN167:
	.stabn  68,0,226,.LN167-Strings1		# line 226, column 0
.LBE13:
	leave
	ret
	.Lab149 = 4
	.stabs "String:t34=ar4;0;255;2",128,0,0,0
	.stabn 192,0,0,.LBB13-Strings1
	.stabn 224,0,0,.LBE13-Strings1
