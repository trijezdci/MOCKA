# Support Library for BWAND, BWOR and BWNOT

.text
.globl BwAnd8_, BwOr8_, BwNot8_, BwAnd16_, BwOr16_, BwNot16_
.globl BwAnd32_, BwOr32_, BwNot32_, BwAnd64_, BwOr64_, BwNot64_
.globl BwAnd8, BwOr8, BwNot8, BwAnd16, BwOr16, BwNot16
.globl BwAnd32, BwOr32, BwNot32, BwAnd64, BwOr64, BwNot64
.set BwAnd8, BwAnd8_
.set BwOr8, BwOr8_
.set BwNot8, BwNot8_
.set BwAnd16, BwAnd16_
.set BwOr16, BwOr16_
.set BwNot16, BwNot16_
.set BwAnd32, BwAnd32_
.set BwOr32, BwOr32_
.set BwNot32, BwNot32_
.set BwAnd64, BwAnd64_
.set BwOr64, BwOr64_
.set BwNot64, BwNot64_

.align 4
BwAnd8_:
	movl	4(%esp), %eax
	andl	8(%esp), %eax
	movzbl	%al, %eax
	ret

.align 4
BwOr8_:
	movl	4(%esp), %eax
	orl	8(%esp), %eax
	movzbl	%al, %eax
	ret

.align 4
BwNot8_:
	movl	4(%esp), %eax
	notl	%eax
	movzbl	%al, %eax
	ret

.align 4
BwAnd16_:
	movl	4(%esp), %eax
	andl	8(%esp), %eax
	movzwl	%ax, %eax
	ret

.align 4
BwOr16_:
	movl	4(%esp), %eax
	orl	8(%esp), %eax
	movzwl	%ax, %eax
	ret

.align 4
BwNot16_:
	movl	4(%esp), %eax
	notl	%eax
	movzwl	%ax, %eax
	ret

.align 4
BwAnd32_:
	movl	4(%esp), %eax
	andl	8(%esp), %eax
	ret

.align 4
BwOr32_:
	movl	4(%esp), %eax
	orl	8(%esp), %eax
	ret

.align 4
BwNot32_:
	movl	4(%esp), %eax
	notl	%eax
	ret

.align 4
BwAnd64_:
	movl	4(%esp), %eax
	movl	8(%esp), %edx
	andl	12(%esp), %eax
	andl	16(%esp), %edx
	ret

.align 4
BwOr64_:
	movl	4(%esp), %eax
	movl	8(%esp), %edx
	orl	12(%esp), %eax
	orl	16(%esp), %edx
	ret

.align 4
BwNot64_:
	movl	4(%esp), %eax
	movl	8(%esp), %edx
	notl	%eax
	notl	%edx
	ret
# EOF
