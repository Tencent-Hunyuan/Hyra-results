import Formal.RegisterProgram

namespace HYM072
namespace StackProgram

def foldStack (k : K) (pack : Option Bool → V) (present : V → Bool) (p : Program K V) : Program K V :=
  let read := Program.op (Op.pop k (fun _ v => pack v))
  .seq read (.loop present (.seq p read))

end StackProgram
end HYM072
