module

public import CFSG.Quasithin.Background.A3StructureDefs
public import CFSG.Quasithin.Background.F918Z4c2Sl
public import CFSG.Assembly.GL83LieDefs
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Shared.Adapters.ProjectiveSpecialLinear_4

public section

namespace CFSG.Quasithin.Z4c2

open CFSG.Assembly.LowTwoRank CFSG.Quasithin

theorem exists_equiv_sl {L : Type} [Group L] {n : ℕ} (hL : IsPSL 2 2 n L) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K 2),
      Nat.card K = 2 ^ n ∧ 2 ≤ n ∧ Nonempty (L ≃* Matrix.SpecialLinearGroup (Fin 2) K) := by
  obtain ⟨⟨-, hn1, -, h22, -⟩, K, _, _, hK, ⟨e⟩⟩ := hL
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have h1 : n = 1 := by omega
    subst h1
    exact h22 rfl
  have : CharP K 2 := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
  obtain ⟨φ⟩ := SqModel.nonempty_statedProj_mulEquiv_sl (K := K)
  exact ⟨K, inferInstance, inferInstance, this, hK, hn2, ⟨e.trans φ⟩⟩

theorem card_of_isPSL_two_two {L : Type} [Group L] {n : ℕ} (hL : IsPSL 2 2 n L) :
    Nat.card L = 2 ^ n * ((2 ^ n) ^ 2 - 1) := by
  obtain ⟨K, _, _, _, hK, -, ⟨e⟩⟩ := exists_equiv_sl hL
  rw [Nat.card_congr e.toEquiv, card_specialLinearGroup_two, hK]

theorem exists_inverting {L : Type} [Group L] [Finite L] {n : ℕ} (hL : IsPSL 2 2 n L) (x : L) :
    ∃ w : L, w * x * w⁻¹ = x⁻¹ := by
  obtain ⟨K, _, _, _, -, -, ⟨e⟩⟩ := exists_equiv_sl hL
  obtain ⟨w, hw⟩ := exists_inverting_sl2 (e x)
  refine ⟨e.symm w, e.injective ?_⟩
  simpa [map_mul, map_inv] using hw

end CFSG.Quasithin.Z4c2
