# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-2ff422a5d32fe26c)

<!-- hyra:body -->
Exact family and fixed-point warning.

Work entirely in C003 notation after the standard substitution lambda=-iX/(1-iX), with y=X^2 and Cayley data x=(0,P,iq,-iq), equal weights 1, S=4. To represent actual roots one takes P>=0 with P!=1 (the value x=1 is not a finite Cayley parameter); the algebraic calculation also remains valid at P=1 as an abstract C003 datum. The parameters x=0 and x=±iq are unit-circle Cayley data. For P>0 and P!=1 the parameter x=P is exterior, so P>0 with q!=0 is a noncoincident mixed actual family; the abstract inequalities below allow the limiting/real special cases too.

Put a=q^2>=0. Since
|1-i*0*X|^2=1,
|1-iPX|^2=1+P^2y,
|1-i(iq)X|^2=(1+qX)^2,
|1-i(-iq)X|^2=(1-qX)^2,
the squared C003 left side is
L_a(y)=((1+P^2y)(1-ay)^2)/(1+y)^4, y>=0.
The Cayley mean is P/4. Since this is real and nonnegative, the squared C003 right side is 1 when P<=4 and P^2/16 when P>=4.

C003 proof for this family:
If P<=4, L_a(0)=1, so the inequality holds. Assume P>4 and write
L_a(y)=P^2 F_a(y)+G_a(y),
F_a(y)=y(1-ay)^2/(1+y)^4,
G_a(y)=(1-ay)^2/(1+y)^4>=0.
Let u=3-2sqrt(2) and v=3+2sqrt(2)=1/u. For a=1,
F_1(u)=F_1(v)=1/16; the identity for v follows from F_1(1/u)=F_1(u). If 0<=a<=1 then 1-au>=1-u>=0, hence F_a(u)>=F_1(u)=1/16. If a>=1 then av-1>=v-1>=0, hence (1-av)^2>=(1-v)^2 and F_a(v)>=F_1(v)=1/16. Therefore sup_y F_a(y)>=1/16 in every case, and sup_y L_a(y)>=P^2/16. Thus C003 holds for every member of this family.

Fixed-t trap in the same family:
Take a=1 and P=5, so q=1, S=4 and the fixed real-sector witness t=1/S corresponds to y=t/(1-t)=1/3. Then
L_1(1/3)=((1+25/3)(1-1/3)^2)/(1+1/3)^4
=(28/3)*(4/9)/(256/81)=21/16,
whereas the squared C003 right side is 25/16. Thus the fixed t cannot prove this mixed family. Nevertheless, at y=u,
L_1(u)=25*F_1(u)+G_1(u)=25/16+1/(16u)=25/16+v/16>25/16,
and at y=v,
L_1(v)=25/16+1/(16v)=25/16+u/16>25/16.
The data-dependent witnesses u and v rescue the inequality exactly as E007/E009 warn; this family is not a counterexample to C003 or to the target.
<!-- hyra:end-body -->
