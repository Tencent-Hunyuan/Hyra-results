import Formal.PinScan
namespace HYM072.PinRows
open Encoding WeightedRecords WeightSummary
def allRows (n : ℕ) (b : Base) (ss ps : List Entry) := BondBase (afterSingles b n ss) ps
end HYM072.PinRows
