import Lake
open Lake DSL

package FFDistCheckers

lean_lib CDCert where
  roots := #[
    `CDCert.Core,
    `CDCert.CoreAll,
    `CDCert.FastCore,
    `CDCert.StreamCore,
    `CDCert.PunctCore
  ]

lean_lib TwoLevel where
  roots := #[
    `TwoLevel.ExecCore,
    `TwoLevel.ExecFastCore,
    `TwoLevel.ExecFastP6,
    `TwoLevel.QuotCore
  ]

lean_lib Code where
  roots := #[
    `Code.ExecQ,
    `Code.ExecQFast,
    `Code.ExecQP6,
    `Code.ExecQSetupV2Core,
    `Code.ExecQSetupV3Core,
    `Code.ExecQQ,
    `Code.ExecQS
  ]

lean_lib V3Core where
  roots := #[
    `V3NativeSetup,
    `V3NativeState,
    `V3NativeBytes,
    `V3NativeNode,
    `V3NativePack,
    `V3NativeSlack,
    `V3NativeDual,
    `V3NativeDualBytes,
    `V3NativeLeaf,
    `V3Fast32Setup,
    `V3Fast32State,
    `V3Fast32Node,
    `V3Fast32Kernel,
    `V3Fast32PackUnroll,
    `V3Fast32Slack,
    `V3Fast32SlackUnroll,
    `V3Fast32SlackCursor,
    `V3Fast32SlackSix,
    `V3Fast32SeparatorUnroll,
    `V3Fast32SeparatorCursor,
    `V3Fast32SeparatorSix,
    `V3Fast32Leaf,
    `V3Fast32ByteCursor,
    `V3Fast32PackCursor,
    `V3Fast32LeafCursor,
    `V3Fast32Direct,
    `V3NativeEntry
  ]

lean_lib native_runtime where
  roots := #[`native_runtime.VerifiedCore, `native_runtime.Parse]

@[default_target]
lean_exe «ffdist-direct» where
  root := `DirectMain
  moreLeancArgs := #["-O3"]

@[default_target]
lean_exe «ffdist-direct-q» where
  root := `DirectQMain
  moreLeancArgs := #["-O3"]

@[default_target]
lean_exe «ffdist-code-fast» where
  root := `CodeFastMain
  moreLeancArgs := #["-O3"]

@[default_target]
lean_exe «ffdist-code-q» where
  root := `CodeQMain
  moreLeancArgs := #["-O3"]

@[default_target]
lean_exe «ffdist-pl-fast» where
  root := `PLFastMain
  moreLeancArgs := #["-O3"]

@[default_target]
lean_exe «ffdist-pl-q» where
  root := `PLQMain
  moreLeancArgs := #["-O3"]

@[default_target]
lean_exe «ffdist-pl-compact» where
  root := `native_runtime.Main
  moreLeancArgs := #["-O3", "-DNDEBUG"]
