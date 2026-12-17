module

public import CFSG.Assembly.LowTwoRankDefs
public import Certificates.Data.CFSGNative.He.Fp
public import Certificates.Data.E27Table
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.HardMathSupport.Foote.E27.Q2

open CFSG.Sporadic.He.Native CFSG.HardMathSupport.Foote.E27 CFSG.Assembly.LowTwoRank Matrix

abbrev IM (n : ℕ) : Type := Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2

theorem quadMinus_comp {F : Type} [Field F] (n : ℕ) (σ : F ≃+* ZMod 2) {b c : F}
    (h : ∀ s : F, s ^ 2 + b * s + c ≠ 0) (v : IM n → F) :
    StatedQuadMinus n (ZMod 2) 1 1 (fun i => σ (v i)) = σ (StatedQuadMinus n F b c v) := by
  obtain ⟨hb, hc⟩ := bc_of_irred σ h
  simp [StatedQuadMinus, map_sum, map_mul, map_add, map_pow, hb, hc]

end CFSG.HardMathSupport.Foote.E27.Q2

end
