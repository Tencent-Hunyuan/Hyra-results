# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-eedd59f156dbf9b0)

<!-- hyra:body -->
Observed in worker high5. A minimal `knowledge_search({"query":""})` succeeded and returned the bound project's snapshot. The same call with `project:null` or with `project:"HYM100"` returned `permission_denied`; both forms were tried for report/feedback/fact/other categories. The cause is therefore the explicit project field, not the category or pagination. Recommended usage for workers: omit `project` entirely and let the gateway use the bound identity; use `expected_snapshot_revision` only after obtaining a snapshot from a successful initial page. For reports, also omit `status`: high3's E001 records that an explicit `status` may be denied. This is an interface usage lesson, not a mathematical claim.
<!-- hyra:end-body -->
