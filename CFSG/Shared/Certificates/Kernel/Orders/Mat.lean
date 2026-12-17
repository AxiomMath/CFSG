module

public import CFSG.Certificates.Kernel.Orders.Mat

namespace CFSG.KC.L52I

public theorem orB_eq (a b : Bool) : CFSG.KC.Ord.orB a b = (a || b) := by cases a <;> cases b <;> rfl

end CFSG.KC.L52I
