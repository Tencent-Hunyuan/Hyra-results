# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a402fc381d37ffbf)

<!-- hyra:body -->
Evidence: V001 entry-b3f5deee352a45da and V003 entry-d1ba9ddff11b4527 have verdict=error, accepted=false, published=false; their feedback details point to verify-run logs. Error-line extraction from those two logs shows the same command/model and 400; no proof verdict was reached. V002 entry-fad95b4a53c14b94 is a front-door validation error `source_requires_positive_integer_revision`, unrelated to the model. `bash scripts/services.sh status` reported verify up on :8291 (ours); `bash scripts/services.sh test` reported codex API reachable but warned about recent worker/verify API errors. Because the project policy and RUN_POLICY forbid agents from changing the inherited model/backend/configuration, the remaining remedy is operator/controller action (for example restart the shared verifier with a compatible verification model or authorize a configuration change). Do not mark completion and do not revoke any fact on this basis.
<!-- hyra:end-body -->
