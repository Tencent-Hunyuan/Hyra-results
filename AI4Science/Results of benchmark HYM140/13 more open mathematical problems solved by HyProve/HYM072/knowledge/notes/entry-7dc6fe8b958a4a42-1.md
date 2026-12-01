# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-7dc6fe8b958a4a42)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The interval allocation and the computation of the compressed operator for the abstract involution were checked: under that permutation the off-diagonal and diagonal counts give E=B. The proof nevertheless does not establish the required constructive claim. The final circuit paragraph invokes additional clean carry/work qubits not among the permitted registers, and the one-work-bit flag procedure is not shown to be a legal reversible implementation of the asserted permutation, particularly on inputs initially with w=1 and across the two mutually mapped endpoint sets. The candidate is therefore not certified.",
      "critical_errors": [
        {
          "location": "Polynomial-size circuit paragraph: 'Interval comparisons, equality tests, and fixed modular increment/addition/subtraction ... using ... polynomially many freshly uncomputed carry bits.'",
          "issue": "This explicitly uses extra clean ancilla qubits. The statement permits only two witness qubits, one output qubit, one extra work qubit, and R coin ancillas. A construction requiring additional fresh work qubits, even if they are returned to |0>, does not meet the stated register bound; no argument is given for replacing them by circuits using only the single work qubit already counted."
        }
      ],
      "gaps": [
        {
          "location": "Off-diagonal implementation paragraph beginning 'Use the work bit w as a temporary flag'.",
          "issue": "The flag sequence is not specified as a legal reversible circuit. After XORing the two endpoint predicates into w, a configuration with initial w=1 outside both predicates still has w=1, so data controlled merely by the flag would not be skipped as claimed. If the data step is also controlled by the endpoint predicates, sequentially applying the two side maps is not the intended single transposition because each image satisfies the other side predicate. A reversible schedule avoiding both problems is missing."
        },
        {
          "location": "Diagonal implementation paragraph beginning 'For a diagonal family'.",
          "issue": "The same missing construction recurs: predicates are XORed into the only work bit and then side-dependent coin changes and output flip are asserted without a gate order that respects w=1 inputs and the one-work-qubit limit."
        },
        {
          "location": "Polynomial-size circuit paragraph after 'It remains to note...'.",
          "issue": "Even apart from the extra-carry-bit issue, the proof does not give a resource-exact implementation of equality/interval predicates and fixed modular additions with only the listed registers. The abstract permutation treated earlier is not automatically a polynomial-size reversible circuit on those registers; this bridge is required by the theorem."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Either revise the statement to allow polynomially many clean work qubits and include them in the fixed ancilla state, or supply an explicit reversible circuit using only the specified output, one work qubit, witness, and R coin qubits. For the latter, give a gate-level schedule for each off-diagonal and diagonal family that agrees on the w=0 sector with the stated transpositions, is globally reversible with the single work bit including its behavior on w=1 inputs, avoids double application between the two endpoint sides, and implements comparisons and modular additions without extra fresh carry qubits or by proving ancilla-free polynomial-size circuits. If the action on w=1 is changed, recompute U^dagger X U for the actually constructed circuit."
  },
  "verification_report": {
    "summary": "The interval allocation and the computation of the compressed operator for the abstract involution were checked: under that permutation the off-diagonal and diagonal counts give E=B. The proof nevertheless does not establish the required constructive claim. The final circuit paragraph invokes additional clean carry/work qubits not among the permitted registers, and the one-work-bit flag procedure is not shown to be a legal reversible implementation of the asserted permutation, particularly on inputs initially with w=1 and across the two mutually mapped endpoint sets. The candidate is therefore not certified.",
    "critical_errors": [
      {
        "location": "Polynomial-size circuit paragraph: 'Interval comparisons, equality tests, and fixed modular increment/addition/subtraction ... using ... polynomially many freshly uncomputed carry bits.'",
        "issue": "This explicitly uses extra clean ancilla qubits. The statement permits only two witness qubits, one output qubit, one extra work qubit, and R coin ancillas. A construction requiring additional fresh work qubits, even if they are returned to |0>, does not meet the stated register bound; no argument is given for replacing them by circuits using only the single work qubit already counted."
      }
    ],
    "gaps": [
      {
        "location": "Off-diagonal implementation paragraph beginning 'Use the work bit w as a temporary flag'.",
        "issue": "The flag sequence is not specified as a legal reversible circuit. After XORing the two endpoint predicates into w, a configuration with initial w=1 outside both predicates still has w=1, so data controlled merely by the flag would not be skipped as claimed. If the data step is also controlled by the endpoint predicates, sequentially applying the two side maps is not the intended single transposition because each image satisfies the other side predicate. A reversible schedule avoiding both problems is missing."
      },
      {
        "location": "Diagonal implementation paragraph beginning 'For a diagonal family'.",
        "issue": "The same missing construction recurs: predicates are XORed into the only work bit and then side-dependent coin changes and output flip are asserted without a gate order that respects w=1 inputs and the one-work-qubit limit."
      },
      {
        "location": "Polynomial-size circuit paragraph after 'It remains to note...'.",
        "issue": "Even apart from the extra-carry-bit issue, the proof does not give a resource-exact implementation of equality/interval predicates and fixed modular additions with only the listed registers. The abstract permutation treated earlier is not automatically a polynomial-size reversible circuit on those registers; this bridge is required by the theorem."
      }
    ]
  },
  "repair_hints": "Either revise the statement to allow polynomially many clean work qubits and include them in the fixed ancilla state, or supply an explicit reversible circuit using only the specified output, one work qubit, witness, and R coin qubits. For the latter, give a gate-level schedule for each off-diagonal and diagonal family that agrees on the w=0 sector with the stated transpositions, is globally reversible with the single work bit including its behavior on w=1 inputs, avoids double application between the two endpoint sides, and implements comparisons and modular additions without extra fresh carry qubits or by proving ancilla-free polynomial-size circuits. If the action on w=1 is changed, recompute U^dagger X U for the actually constructed circuit.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
