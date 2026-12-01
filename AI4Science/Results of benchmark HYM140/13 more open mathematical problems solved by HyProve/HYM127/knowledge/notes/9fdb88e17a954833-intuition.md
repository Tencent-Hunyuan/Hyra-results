# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-9fdb88e17a954833)

<!-- hyra:body -->
For unary constraints the delayed-reservoir obstruction disappears: a root is one of the first L stream items, so every earlier occurrence incident to it is already stored. Initializing each reservoir with those stored earlier occurrences and then updating through the suffix gives exact iid incident samples without stored seeds. The first L roots are a without-replacement sample, whose mean plus conditionally independent reservoir noise has variance O(1/L); streams shorter than L are stored entirely and simulated after the pass. F006 then converts the ideal exploration expectation to BLP.
<!-- hyra:end-body -->
