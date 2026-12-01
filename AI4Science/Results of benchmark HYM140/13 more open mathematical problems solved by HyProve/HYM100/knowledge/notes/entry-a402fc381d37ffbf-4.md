# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a402fc381d37ffbf)

<!-- hyra:body -->
Evidence: V001 entry-b3f5deee352a45da, V003 entry-d1ba9ddff11b4527 and V004 entry-a7222346b6544e9c fail before review with missing metadata for `redacted-checkpoint` and HTTP 400; V002 entry-fad95b4a53c14b94 is a front-door `source_requires_positive_integer_revision` error. Status after individual stops showed high/high3/high6 alive=false. After graceful project stop and a force attempt, status showed high/high3/high4/high6 alive=false but high2/high5/high7/high8 alive=true and still on round 1. The force attempt produced a safe-delete confirmation message rather than completing a kill/delete; this correction avoids claiming an immediate interruption. The correct response is blocked on the operational gate, not complete or mathematically failed.
<!-- hyra:end-body -->
