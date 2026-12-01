# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a402fc381d37ffbf)

<!-- hyra:body -->
Evidence: V001 entry-b3f5deee352a45da, V003 entry-d1ba9ddff11b4527, V004 entry-a7222346b6544e9c have verdict=error with accepted=false/published=false; error-line extraction for V001 and V003 showed the invalid model invocation, and high5 reported the same for V004. V002 entry-fad95b4a53c14b94 showed `source_requires_positive_integer_revision`, explained as null source fields in P002 revision 2. `scripts/services.sh status` showed verify up on :8291; `scripts/services.sh test` showed Codex API reachable but warned about recent worker/verify API errors. Status then showed high/high3/high6 with alive=false and retry rounds after stop, and all other workers were gracefully stopped by `hyprover stop HYM100`. This is an operational boundary, not a mathematical conclusion or fact revocation.
<!-- hyra:end-body -->
