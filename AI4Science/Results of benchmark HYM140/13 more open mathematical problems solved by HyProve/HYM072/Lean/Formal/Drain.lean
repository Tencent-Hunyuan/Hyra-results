import Formal.CountedLoop

namespace HYM072
namespace StackProgram

def takeFlag (k : K) : Op K Flag := .pop k (fun _ x => x)

def consume (k : K) (body : Program K Flag) : Program K Flag :=
  .seq (.op (takeFlag k)) (.loop Option.isSome (.seq body (.op (takeFlag k))))

end StackProgram
end HYM072
