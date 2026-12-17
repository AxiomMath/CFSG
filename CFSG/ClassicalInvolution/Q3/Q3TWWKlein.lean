module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.ClassicalInvolution.Models.UnitaryPairs.RootSU2
public import CFSG.ClassicalInvolution.WeakCT.SU4SpinMinusData
public import CFSG.LieType.Universal.Spin.Twisted.RankOne

public section

namespace CFSG.ClassicalInvolution.Q3.Q3TW

open CFSG.ClassicalInvolution.WeakCT.SU4
open CFSG.LieType.Universal CFSG.LieType.Universal.Spin CFSG.LieType.Universal.Spin.Twisted
  CFSG.LieType.BorelTits CFSG.ClassicalInvolution.Models

theorem disc_eq_neg_one {F : Type} [Field F] (e : ZMod 3 ≃+* F) {b c : F}
    (hirr : ∀ s : F, s ^ 2 + b * s + c ≠ 0) : b ^ 2 - 4 * c = -1 := by
  have key : ∀ b' c' : ZMod 3, (∀ s : ZMod 3, s ^ 2 + b' * s + c' ≠ 0) → b' ^ 2 - 4 * c' = -1 := by
    decide
  have h' : ∀ s : ZMod 3, s ^ 2 + e.symm b * s + e.symm c ≠ 0 := by
    intro s hs
    apply hirr (e s)
    have := congrArg e hs
    simpa using this
  have h := key _ _ h'
  apply e.symm.injective
  rw [map_sub, map_pow, map_mul, map_ofNat e.symm 4, map_neg, map_one]
  exact h

section Eps

variable {F K : Type} [Field F] [Field K] [Algebra F K] {σ₀ : K ≃+* K} {b c : F}

theorem kleinEps_sq (D : KleinData F K σ₀ b c) (h : b ^ 2 - 4 * c = -1) : D.ε ^ 2 = -1 := by
  have h1 := D.δ_mul_ε
  have h2 := D.δ_mul_δ
  rw [h, map_neg, map_one] at h2
  linear_combination D.ε ^ 2 * h2 - (D.δ * D.ε + 1) * h1

theorem kleinDelta_eq_neg_eps (D : KleinData F K σ₀ b c) (h : b ^ 2 - 4 * c = -1) :
    D.δ = -D.ε := by
  have h1 := D.δ_mul_ε
  have h2 := kleinEps_sq D h
  linear_combination D.δ * h2 - D.ε * h1

end Eps

end CFSG.ClassicalInvolution.Q3.Q3TW
