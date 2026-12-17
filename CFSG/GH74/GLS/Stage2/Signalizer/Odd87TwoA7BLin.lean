module

public import CFSG.GH74.GLS.Stage2.Signalizer.Odd87TwoA7BDefs
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBLinearHigherBFixed

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87

open CFSG CFSG.ComponentClassification

theorem exists_mulEquiv_psl_of_lieModel {X : Type} [Group X] {n p f : ℕ}
    (hadm : CFSG.Assembly.LowTwoRank.StatedLieAdmissible .PSL n p f)
    (hm : CFSG.Blueprint.LieModel X .PSL n p f) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
      Nonempty (X ≃* Matrix.ProjectiveSpecialLinearGroup (Fin n) K) := by
  have hn : 2 ≤ n := hadm.2.2.1
  rcases hm with ⟨-, h⟩ | ⟨hn0, -⟩ | ⟨hn0, -⟩ | ⟨hn0, -⟩
  · obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := h
    exact ⟨K, inferInstance, inferInstance, hK,
      ⟨e.trans (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj n K).symm⟩⟩
  all_goals omega

theorem bTwo_psl {X : Type} [Group X] [Finite X] {n p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hadm : CFSG.Assembly.LowTwoRank.StatedLieAdmissible .PSL n p f)
    (hm : CFSG.Blueprint.LieModel X .PSL n p f) (hZ : Subgroup.center X = ⊥) {z : X}
    (hz : orderOf z = 2) : BTwo X z := by
  obtain ⟨K, _, _, hK, ⟨e⟩⟩ := exists_mulEquiv_psl_of_lieModel hadm hm
  have hpodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  have hodd : Odd (Nat.card K) := hK ▸ hpodd.pow
  have hchar : ringChar K ≠ 2 :=
    ClassicalInvolution.QuaternionStructure.ringChar_ne_two_of_odd_natCard K hodd
  have hord : orderOf (MulAut.conj z : MulAut X) = 2 := orderOf_conj_eq_two hZ hz
  have hne : (MulAut.conj z : MulAut X) ≠ 1 := fun h => by
    rw [h, orderOf_one] at hord
    omega
  have hsq : (MulAut.conj z : MulAut X) ^ 2 = 1 := hord ▸ pow_orderOf_eq_one _
  have hn : 2 ≤ n := hadm.2.2.1
  intro S hS
  rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
  · have h5 : 5 ≤ Nat.card K := by
      rw [hK]
      by_contra hlt
      have h3 : 3 ≤ p ^ f := le_trans (by have := hp.two_le; omega)
        (Nat.le_self_pow (by have := hadm.2.1; omega) p)
      obtain ⟨k, hk⟩ := hpodd.pow (n := f)
      exact hadm.2.2.2.2 (by simp only [Prod.mk.injEq, true_and]; omega)
    obtain ⟨A, σ, hAσ⟩ :=
      CatLeafProof.psl_two_normal_form (MulAut.congr e (MulAut.conj z))
    obtain ⟨hne', hsq'⟩ := CatalogueBLinearHigherB.congr_involution e hne hsq
    rw [hAσ] at hne' hsq'
    exact CatalogueBLinearHigherB.fixed_pComponent_quasisimple_of_congr e hAσ 2
      (CatalogueBLinearSemilinear.semilinear_involution_fixed_pComponent_quasisimple 2 K le_rfl
        hodd (Or.inr h5) A σ hne' hsq' 2 Nat.prime_two) S hS
  · let e' := e.trans (CatalogueBLinearHigherB.nativeEquiv n K).symm
    obtain ⟨hne', hsq'⟩ := CatalogueBLinearHigherB.congr_involution e' hne hsq
    exact CatalogueBLinearHigherB.fixed_pComponent_quasisimple_of_congr e' rfl 2
      (CatalogueBLinearHigherB.odd_higher_linear_involution_fixed_p_components n K hchar hn3 _
        hne' hsq' 2 Nat.prime_two) S hS

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87
