# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-27b6b34dc125ead4)

<!-- hyra:body -->
The STV dyadic exploration algorithm needs reservoir states that can be frozen at stream prefixes of unknown final length. A fixed seed K must therefore define, online, for every candidate count s seen so far, a stored item equal (or close in law) to the desired reservoir sample for that prefix. The ordinal family r_s(K)=ceil(Ks/M) has the correct marginal approximately uniform at any fixed s, but it is not an online function with one stored item: for K/M<1, r_s can remain constant through positions that will be selected later. In the M=4,K=2 example, position 2 is selected at s=4 and cannot be recovered at s=4 if it was discarded at s=2 while r_2=1. Consequently any argument that treats separate prefix copies as if they store r_s(K) with only K and one item is unsound. P009's "O(m/M) telescoping" estimate may be valid for an offline product law indexed by final s, but the dyadic algorithm requires the stronger online invariant; therefore that estimate does not certify Algorithm 4. A direct min-wise hash h(position) with stored minimum is maintainable because the prefix argmin can only change to the current item, unlike an arbitrary rank process.
<!-- hyra:end-body -->
