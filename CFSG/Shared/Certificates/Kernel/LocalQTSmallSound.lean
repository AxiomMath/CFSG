module

public import Certificates.Data.Kernel.LocalQT.Tab2
import CFSG.Certificates.Kernel.LocalQTSmallSound

namespace CFSG.KC.LQT.T2

public theorem letL_eq (y : ℕ) (k : ℕ → List ℕ) : letL y k = k y := by
  cases y <;> rfl

end CFSG.KC.LQT.T2
