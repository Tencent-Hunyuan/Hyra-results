import Lake
open Lake DSL

package FFDistProofs

require FFDistCheckers from "../lean"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.32.1"

@[default_target]
lean_lib CDCertProofs where
  roots := #[
    `CDCert.Basic,
    `CDCert.Spec,
    `CDCert.Impl,
    `CDCert.Nodes,
    `CDCert.Cover,
    `CDCert.CheckSound,
    `CDCert.ImplSound,
    `CDCert.AllSound,
    `CDCert.Transfer,
    `CDCert.TransferSound,
    `CDCert.Template,
    `CDCert.Toy,
    `CDCert.FastSpec,
    `CDCert.FastRep,
    `CDCert.FastTouch,
    `CDCert.FastPack,
    `CDCert.FastLemmas,
    `CDCert.FastMain,
    `CDCert.StreamSpec,
    `CDCert.StreamProof,
    `CDCert.PunctSpec,
    `CDCert.PunctProof,
    `CDCertAll,
    `Axioms
  ]

@[default_target]
lean_lib TwoLevelProofs where
  roots := #[
    `TwoLevel.Spec,
    `TwoLevel.Proj,
    `TwoLevel.StrongMin,
    `TwoLevel.S0Step,
    `TwoLevel.S0,
    `TwoLevel.L1Sound,
    `TwoLevel.L1Cover,
    `TwoLevel.L2Sound,
    `TwoLevel.Compose,
    `TwoLevel.Toy,
    `TwoLevel.Axioms,
    `TwoLevel.ExecSpec,
    `TwoLevel.ExecBasic,
    `TwoLevel.ExecEval,
    `TwoLevel.ExecS0,
    `TwoLevel.ExecL1lem,
    `TwoLevel.ExecL1,
    `TwoLevel.ExecL2,
    `TwoLevel.ExecPlan,
    `TwoLevel.ExecCompose,
    `TwoLevel.ExecToy,
    `TwoLevel.QuotSpec,
    `TwoLevel.QuotSound,
    `TwoLevel.QuotExec,
    `TwoLevel.QuotExecF,
    `TwoLevel.QuotToy,
    `TwoLevel.QuotAxioms,
    `TwoLevel.ExecFastSpec,
    `TwoLevel.FastDec,
    `TwoLevel.FastPackF,
    `TwoLevel.FastWipe,
    `TwoLevel.FastMainF,
    `TwoLevel.FastAxioms,
    `TwoLevel.ExecFastP2,
    `TwoLevel.FastP2Loc,
    `TwoLevel.FastP2LocExt,
    `TwoLevel.FastP2Dec,
    `TwoLevel.FastP2Leaf,
    `TwoLevel.FastP2Main,
    `TwoLevel.FastP2Axioms,
    `TwoLevel.FastP6State,
    `TwoLevel.FastP6Unroll,
    `TwoLevel.FastP6Leaf,
    `TwoLevel.FastP6Main,
    `TwoLevel.FastP6Axioms
  ]

@[default_target]
lean_lib CodeProofs where
  roots := #[
    `Code.Spec,
    `Code.Stab,
    `Code.L1QSound,
    `Code.L1QCover,
    `Code.Reduce,
    `Code.Axioms,
    `Code.ExecSpec,
    `Code.ExecBits,
    `Code.ExecMat,
    `Code.ExecStab,
    `Code.ExecGroupQ,
    `Code.ExecL1Q,
    `Code.ExecComposeQ,
    `Code.SpecQ,
    `Code.L1QSoundQ,
    `Code.L1QCoverQ,
    `Code.ReduceQ,
    `Code.AxiomsQ,
    `Code.ExecSpecQ,
    `Code.ExecL1QQ,
    `Code.ExecComposeQQ,
    `Code.ExecQSSpec,
    `Code.ExecQS0,
    `Code.QS0Axioms,
    `Code.ExecQSProof,
    `Code.QS1Axioms,
    `Code.ExecQFastSpec,
    `Code.FastQSetup,
    `Code.FastQMain,
    `Code.FastQAxioms,
    `Code.FastQSetupV2,
    `Code.FastQSetupV3,
    `Code.FastQSetupV3Axioms,
    `Code.FastQP6State,
    `Code.FastQP6Unroll,
    `Code.FastQP6Leaf,
    `Code.FastQP6Main,
    `Code.FastQP6Axioms
  ]

@[default_target]
lean_lib GroupProofs where
  roots := #[
    `Group.GenCore,
    `Group.GenSpec,
    `Group.GenSem,
    `Group.GenExec,
    `Group.GenCompose,
    `Group.GenAxioms,
    `Group.GenFastCore,
    `Group.GenFastSpec,
    `Group.GenFast,
    `Group.GenFastCompSpec,
    `Group.GenFastComp,
    `Group.GenFastAxioms
  ]

@[default_target]
lean_lib CircProofs where
  roots := #[
    `Circ.CircSpecQ,
    `Circ.CircQ1,
    `Circ.CircAxioms1,
    `Circ.CircQ2,
    `Circ.CircAxioms
  ]

@[default_target]
lean_lib V3Proofs where
  roots := #[
    `V3Dual,
    `V3RowPack,
    `V3NativeRowSum,
    `V3NativeSetupProof,
    `V3NativeStateProof,
    `V3NativePackProof,
    `V3NativeSeparatorProof,
    `V3NativeSlackProof,
    `V3NativeNodeProof,
    `V3NativeDualProof,
    `V3NativeDualBytesProof,
    `V3NativeLeafProof,
    `V3NativeCompose,
    `V3Fast32SetupProof,
    `V3Fast32StateProof,
    `V3Fast32KernelProof,
    `V3Fast32ChoiceProof,
    `V3Fast32NodeProof,
    `V3Fast32PackUnrollProof,
    `V3Fast32SlackProof,
    `V3Fast32SlackUnrollProof,
    `V3Fast32SlackDispatchProof,
    `V3Fast32SeparatorUnrollProof,
    `V3Fast32LeafProof,
    `V3Fast32ByteCursorProof,
    `V3Fast32PackCursorProof,
    `V3Fast32SlackCursorProof,
    `V3Fast32SeparatorCursorProof,
    `V3Fast32SlackSixProof,
    `V3Fast32SeparatorSixProof,
    `V3Fast32LeafCursorProof,
    `V3Fast32DirectProof,
    `V3NativeEntryProof
  ]

@[default_target]
lean_lib FFDistProofs where
  roots := #[
    `FFDistProofs.V3FullCompose,
    `FFDistProofs.WitnessAndParser,
    `FFDistProofs.ChannelClosureAndDoubling,
    `FFDistProofs.EndpointHook,
    `FFDistProofs.RingReduction,
    `FFDistProofs.ColorCodeFamily,
    `FFDistProofs.ColorCode876,
    `FFDistProofs
  ]
