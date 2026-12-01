# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-f9214b9f2ecb9488)

<!-- hyra:body -->
For unary constraints the basic LP separates by variable. A random exploration first samples a variable with probability proportional to its degree and then draws iid unary constraints from that variable. The empirical best label for R iid draws has uniformly small upward bias by a variance/union bound; averaging over the degree-biased root gives BLP.
<!-- hyra:end-body -->
