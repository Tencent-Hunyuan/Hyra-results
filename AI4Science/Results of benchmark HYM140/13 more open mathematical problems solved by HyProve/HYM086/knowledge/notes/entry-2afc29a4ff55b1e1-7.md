# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-2afc29a4ff55b1e1)

<!-- hyra:body -->
R009v7 concrete map:
F020U=F167 (`3f4b504251867f58`) receipt V289.
F155U=F168 (`6901866e8c7699e3`) receipt V290; preflight P115, full audit P117.
F157U=F169 (`fe6727d74e12c6b9`) receipt V291; preflight P120, full audit P121.
F158U=F170 (`d92f78457cb547b1`) receipt V292; preflight P124, full audit P126.
F159U=F171 (`8580c0e1a676a416`) receipt V293; author handoff P127; full audit high2, narrow preflight high6.
F160U awaits active replacement with predecessors [F154 `09d1de33c5b5737e`, F171 `8580c0e1a676a416`]; construction high3; full bridge audit high7.

The recursive closure observed at snapshot 1312 was:
F171 -> F153, F167, F168, F161, F164, F169, F170, F162, F137.
F164 -> F161; F162 -> F161; F137 leaf.
F153 rev2 leaf.
F167 -> F009, F012; F012 -> F009, F005; F005 -> F003; F003 and F009 leaves.
F168 -> F153, F167, F018; F018 -> F013, F015; F013 -> F003, F015; F015 -> F013.
F169 -> F153, F167, F168.
F170 -> F153, F167, F168, F169.
All nodes were verified, preferred to themselves, superseded=false and revocation empty. This is metadata/closure/text route acceptance, not a substitute for the fresh controller recursive revalidation or the independent high2/high6 audits.
<!-- hyra:end-body -->
