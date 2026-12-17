module

public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1S74ADefs
public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1Spin410RS
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.ComponentClassification.HarrisLit.T1.S74

open CFSG Subgroup CFSG.LieType.Universal.Spin
open scoped MatrixGroups

theorem a4_holds : A4 := by
  intro K _ _ hodd
  have h2 : (2 : K) ≠ 0 := Semidihedral.OddFieldSL2.two_ne_zero_of_odd_card K hodd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set ρ := (oddFrame 3 K).toHypFrame.longSL2 fin3_zero_ne_one true true with hρ
  have hinj : Function.Injective ρ := longSL2_injective _ fin3_zero_ne_one true true
  refine ⟨fun x hx hxx => ?_, fun P hPle hP2 hPidx => ?_⟩
  · obtain ⟨M, rfl⟩ := hx
    have hMM : M * M = 1 := hinj (by rw [map_mul, hxx, map_one])
    rcases sl2_eq_one_or_neg_one_of_mul_self h2 hMM with rfl | rfl
    · exact Or.inl (map_one ρ)
    · exact Or.inr rfl
  · have hP'2 : IsPGroup 2 (P.comap ρ) := hP2.comap_of_injective ρ hinj
    have hidx : ¬ 2 ∣ (P.comap ρ).index := by
      rw [index_comap]
      exact hPidx
    have hSP : ((hP'2.toSylow hidx : Sylow 2 SL(2, K)) : Subgroup SL(2, K)) = P.comap ρ :=
      IsPGroup.toSylow_coe hP'2 hidx
    obtain ⟨-, x, hx, y, hy, hxx, hyy, hxy⟩ := sylow_sl2_facts hodd (hP'2.toSylow hidx)
    rw [hSP] at hx hy
    refine ⟨⟨ρ x, hx, ρ y, hy, ?_, ?_, fun h => hxy (hinj (by rw [map_mul, map_mul]; exact h))⟩,
      fun w hw hwP => ?_⟩
    · rw [← map_mul, hxx]
    · rw [← map_mul, hyy]
    · obtain ⟨M, rfl⟩ := hw
      obtain ⟨c, hc⟩ := eq_smul_one_of_commute_sylow_sl2 hodd (hP'2.toSylow hidx)
        (M := (M : Matrix (Fin 2) (Fin 2) K)) (by
          intro g hg
          rw [hSP] at hg
          have hMg : M * g = g * M := hinj (by rw [map_mul, map_mul]; exact hwP (ρ g) hg)
          exact congrArg (fun N : SL(2, K) => (N : Matrix (Fin 2) (Fin 2) K)) hMg)
      have hc2 : c * c = 1 := by
        have h := M.det_coe
        rw [hc, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, pow_two] at h
        exact h
      have hMM : M * M = 1 := by
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, hc, Matrix.SpecialLinearGroup.coe_one,
          smul_mul_smul_comm, one_mul, hc2, one_smul]
      rcases sl2_eq_one_or_neg_one_of_mul_self h2 hMM with rfl | rfl
      · exact Or.inl (map_one ρ)
      · exact Or.inr rfl

end CFSG.ComponentClassification.HarrisLit.T1.S74
