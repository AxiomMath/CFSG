module

public import Certificates.Data.Kernel.FrameE78K
public import Certificates.Kernel.FrameE78.Data
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

namespace Certificates
open CFSG.KC.FrameE78
open CFSG.KD.FrameE78

public theorem cm7 : ∀ p q : Fin 7,
    ((cij C7 p q : ℕ) : ZMod 3) = ((CartanMatrix.E 7 p q : ℤ) : ZMod 3) := by
  decide +kernel

end Certificates

namespace Certificates
open CFSG.KC.FrameE78
open CFSG.KD.FrameE78

public theorem cm8 : ∀ p q : Fin 8,
    ((cij C8 p q : ℕ) : ZMod 3) = ((CartanMatrix.E 8 p q : ℤ) : ZMod 3) := by
  decide +kernel

end Certificates
