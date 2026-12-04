import Formal.PinSettings
namespace HYM072.PinRows
open WeightSummary

def finished (z : WeightedWire) (L : ℕ) := pinProgress z.1 (weightAt z L) (limitsBase z L) (numActive z)
end HYM072.PinRows
