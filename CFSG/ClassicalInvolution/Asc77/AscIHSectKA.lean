module

public import CFSG.ClassicalInvolution.Phan.TorusAgree
public import CFSG.ClassicalInvolution.Phan.StandardPair
public import CFSG.ClassicalInvolution.WeakCT.Torus
public import CFSG.ClassicalInvolution.WeakCT.StandardPair
public import CFSG.LinearAlgebra.SL2MinimalFaithfulMatrix
public import CFSG.ClassicalInvolution.Generic.SL2Anticommute
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
import CFSG.Mathlib.Data.Nat.Factorization.Defs

public section

namespace CFSG.ClassicalInvolution.Asc77

open CFSG.Open CFSG.ClassicalInvolution.Generic CFSG.LieType.Steinberg CFSG.LieType.BorelTits
open scoped MatrixGroups

section TwoPart

theorem two_pow_sl2_of_one_mod_four (F : Type) [Field F] [Finite F] (hq : Nat.card F % 4 = 1) :
    2 ^ (Nat.card SL(2, F)).factorization 2 = 2 * 2 ^ (Nat.card F - 1).factorization 2 := by
  have hpos : 1 < Nat.card F := Finite.one_lt_card
  have hq1 : Nat.card F - 1 ≠ 0 := by omega
  have hodd : ¬ 2 ∣ Nat.card F := by omega
  rw [MuTab.card_sl2_mul, Nat.factorization_mul (by omega) (Nat.mul_ne_zero hq1 (by omega)),
    Nat.factorization_mul hq1 (by omega), add_apply, add_apply,
    Nat.factorization_eq_zero_of_not_dvd hodd, factorization_two_succ _ hq]
  rw [zero_add, pow_add, pow_one, mul_comm]

theorem two_pow_sl2_of_three_mod_four (F : Type) [Field F] [Finite F] (hq : Nat.card F % 4 = 3) :
    2 ^ (Nat.card SL(2, F)).factorization 2 = 2 * 2 ^ (Nat.card F + 1).factorization 2 := by
  have hpos : 1 < Nat.card F := Finite.one_lt_card
  have hq1 : Nat.card F - 1 ≠ 0 := by omega
  have hodd : ¬ 2 ∣ Nat.card F := by omega
  rw [MuTab.card_sl2_mul, Nat.factorization_mul (by omega) (Nat.mul_ne_zero hq1 (by omega)),
    Nat.factorization_mul hq1 (by omega), add_apply, add_apply,
    Nat.factorization_eq_zero_of_not_dvd hodd, factorization_two_pred _ hq]
  rw [zero_add, pow_add, pow_one]

end TwoPart

section Linear

variable {F : Type} [Field F] {X : Type} [Group X]

theorem LinearBlockStandardPair.exists_torus_elt {W U V : Subgroup X}
    (h : WeakCT.LinearBlockStandardPair F W U V) (x : Fˣ) :
    ∃ v ∈ V, v ∈ Subgroup.normalizer (U : Set X) ∧ orderOf v = orderOf x := by
  obtain ⟨θ, -, hker, hU, hV⟩ := WeakCT.pair_normalize h
  set c : SL(3, F) := WeakCT.blockSL F 3 2 1 (by omega) (WeakCT.torusHom F x) with hc
  have hcD : c ∈ WeakCT.D23 F := WeakCT.mem_D23_iff.mpr ⟨x, rfl⟩
  have key : ∀ d ∈ WeakCT.D23 F, ∀ u ∈ U, θ d * u * (θ d)⁻¹ ∈ U := by
    intro d hd u hu
    rw [← hU] at hu
    obtain ⟨m, hm, rfl⟩ := hu
    rw [← hU]
    refine ⟨d * m * d⁻¹, WeakCT.D23_conj_mem_B12 hd hm, ?_⟩
    simp [map_mul, map_inv]
  refine ⟨θ c, ?_, ?_, ?_⟩
  · rw [← hV]
    exact ⟨c, WeakCT.D23_le_B23 hcD, rfl⟩
  · rw [Subgroup.mem_normalizer_iff]
    intro u
    refine ⟨fun hu => key c hcD u hu, fun hu => ?_⟩
    have := key c⁻¹ (inv_mem hcD) _ hu
    simpa [map_inv, mul_assoc] using this
  · have hinj : Function.Injective (θ.comp (WeakCT.blockSL F 3 2 1 (by omega))) :=
      WeakCT.comp_blockSL_injective hker (by omega) (by omega)
    calc orderOf (θ c) = orderOf ((θ.comp (WeakCT.blockSL F 3 2 1 (by omega)))
          (WeakCT.torusHom F x)) := rfl
      _ = orderOf (WeakCT.torusHom F x) := orderOf_injective _ hinj _
      _ = orderOf x := orderOf_injective _ (WeakCT.torusHom_injective (K := F)) x

end Linear

section Unitary

variable {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p] {X : Type} [Group X]

end Unitary

end CFSG.ClassicalInvolution.Asc77
