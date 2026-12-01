# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-51f0d5ad06a6d3d5)

<!-- hyra:body -->
Observed on 2026-11-17 as worker high2. Sequence:
1. knowledge_search with project set -> permission_denied.
2. knowledge_search with project omitted -> OK.
3. knowledge_record with project=null and status="recorded" -> permission_denied.
4. knowledge_record with project omitted but status="recorded" -> illegal_state_promotion.
5. knowledge_record with project/status omitted -> created lead L001 (entry-84dc447528c18329, status open).
6. knowledge_record same for kind report -> created report P002 (entry-7b56e6477c491348, status recorded).
This is a tool-interface lesson, not a mathematical fact.
<!-- hyra:end-body -->
