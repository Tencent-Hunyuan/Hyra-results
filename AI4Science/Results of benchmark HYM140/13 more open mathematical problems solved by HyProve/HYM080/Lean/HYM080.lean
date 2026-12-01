import HYM080.Main
import HYM080.SupremumTheorems

/-! Public entry point. Both closed results must use only the standard
foundations of Lean and mathlib. -/

example : HYM080.Remark41Statement := HYM080.remark41
example : HYM080.OriginalStatement := HYM080.original

/-- info: 'HYM080.remark41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HYM080.remark41

/-- info: 'HYM080.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HYM080.original
