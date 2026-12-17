module

public import CFSG.RankThree.SteinbergR3ECALinearSplitBlocks
public import CFSG.LinearAlgebra.SL2MinimalFaithfulMatrix
public import CFSG.LieType.CurtisTits.Conclusion
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.RankThreeEvenDefs

public section

namespace CFSG.RankThree.PartOne.TCX.Ree

open Matrix CFSG.Blueprint CFSG.Assembly.LowTwoRank

section Facts

theorem sl2_lieModel {p f' : ℕ} (hp5 : 5 ≤ p) (hf' : 1 ≤ f') {K' : Type} [Field K'] [Finite K']
    (hK' : Nat.card K' = 2 ^ (p * f')) {G : Type} [Group G]
    (e : SpecialLinearGroup (Fin 2) K' ≃* G) :
    LieModel (G ⧸ Subgroup.center G) .PSL 2 2 (p * f') := by
  let e' : ProjectiveSpecialLinearGroup (Fin 2) K' ≃* G ⧸ Subgroup.center G :=
    QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)
  have hpf : 5 ≤ p * f' := by nlinarith
  have hbig : 8 ≤ 2 ^ (p * f') := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (p * f') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hadm : StatedLieAdmissible .PSL 2 2 (p * f') := by
    refine ⟨Nat.prime_two, by omega, by omega, ?_, ?_⟩
    · intro h
      simp only [Prod.mk.injEq] at h
      omega
    · intro h
      simp only [Prod.mk.injEq] at h
      omega
  refine Or.inl ⟨by decide, ?_⟩
  refine Open.StatedAPI.statedClassicalModel_of_mulEquiv e' ?_
  exact ⟨hadm, K', inferInstance, inferInstance, hK',
    ⟨projectiveSpecialLinearGroupEquivStatedProj 2 K'⟩⟩

theorem sl2_card_lt {K₀ K : Type} [Field K₀] [Finite K₀] [Field K] [Finite K]
    (h2 : 2 ≤ Nat.card K₀) (h : Nat.card K₀ < Nat.card K) :
    Nat.card (SpecialLinearGroup (Fin 2) K₀) < Nat.card (SpecialLinearGroup (Fin 2) K) := by
  rw [CFSG.SL2MinimalFaithful.card_specialLinearGroup_fin_two,
    CFSG.SL2MinimalFaithful.card_specialLinearGroup_fin_two]
  set x := Nat.card K₀
  set y := Nat.card K
  have hx2 : 4 ≤ x ^ 2 := by nlinarith
  have hxy : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left h.le 2
  calc x * (x ^ 2 - 1) < y * (x ^ 2 - 1) := Nat.mul_lt_mul_of_pos_right h (by omega)
    _ ≤ y * (y ^ 2 - 1) := Nat.mul_le_mul_left _ (by omega)

end Facts

end CFSG.RankThree.PartOne.TCX.Ree
