module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBGeneralLinearNative
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoGeneralLinear

public section

namespace CFSG.ComponentClassification.CatalogueBGeneralLinear

noncomputable section

universe u

theorem generalLinear_one_solvable (K : Type u) [Field K] :
    Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 1) K) := by
  let : Subsingleton (specialLinearRange 1 K) :=
    (rangeEquivSpecialLinear 1 K).toEquiv.subsingleton
  let : Group.IsSolvable
      (Matrix.GeneralLinearGroup (Fin 1) K ⧸ specialLinearRange 1 K) :=
    determinantQuotient_solvable 1 K
  exact Group.isSolvable_of_subgroup_quotient (specialLinearRange 1 K)

theorem projectiveGeneralLinear_two_small_solvable (K : Type u) [Field K] [Finite K]
    (hcard : Nat.card K = 2 ∨ Nat.card K = 3) :
    Group.IsSolvable (Matrix.ProjGenLinGroup (Fin 2) K) := by
  let : Group.IsSolvable (Equiv.Perm (CatalogueSchreierLinearTwo.Omega K)) :=
    Equiv.Perm.isSolvable (by
      change Nat.card (Option K) ≤ 4
      rw [Finite.card_option]
      omega)
  exact Group.isSolvable_of_isSolvable_injective
    (CatalogueSchreierLinearTwo.coordinatePGLAction_injective K)

theorem generalLinear_two_small_solvable (K : Type u) [Field K] [Finite K]
    (hcard : Nat.card K = 2 ∨ Nat.card K = 3) :
    Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) K) := by
  let : Group.IsSolvable (Matrix.ProjGenLinGroup (Fin 2) K) :=
    projectiveGeneralLinear_two_small_solvable K hcard
  exact Group.isSolvable_of_ker_le_range
    (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) K)).subtype
    Matrix.ProjGenLinGroup.mk (by
      rw [Matrix.ProjGenLinGroup.ker_mk, Subgroup.range_subtype])

theorem generalLinear_small_solvable (n : ℕ) (K : Type u) [Field K] [Finite K]
    (hsmall : n = 1 ∨ n = 2 ∧ (Nat.card K = 2 ∨ Nat.card K = 3)) :
    Group.IsSolvable (Matrix.GeneralLinearGroup (Fin n) K) := by
  rcases hsmall with rfl | ⟨rfl, hcard⟩
  · exact generalLinear_one_solvable K
  · exact generalLinear_two_small_solvable K hcard

theorem generalLinear_small_no_pComponent (n : ℕ) (K : Type u) [Field K] [Finite K]
    (hsmall : n = 1 ∨ n = 2 ∧ (Nat.card K = 2 ∨ Nat.card K = 3))
    (p : ℕ) (L : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    ¬ CFSG.IsPComponent p L := by
  let : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin n) K) :=
    generalLinear_small_solvable n K hsmall
  exact no_pComponent_of_solvable p L

end

end CFSG.ComponentClassification.CatalogueBGeneralLinear

end

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

public theorem isSolvable_sl_two_of_card_lt_four {E : Type} [Field E] [Fintype E]
    (h : Fintype.card E < 4) : Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) E) := by
  have hcard : Nat.card E = 2 ∨ Nat.card E = 3 := by
    have h2 : 1 < Fintype.card E := Fintype.one_lt_card
    rw [Nat.card_eq_fintype_card]
    omega
  have : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) E) :=
    CFSG.ComponentClassification.CatalogueBGeneralLinear.generalLinear_two_small_solvable E hcard
  exact Group.isSolvable_of_isSolvable_injective
    (f := (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) E →* _))
    Matrix.SpecialLinearGroup.toGL_injective

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

public theorem four_le_card_of_surjective_sl_two {E : Type} [Field E] [Fintype E] {K : Type*}
    [Group K] (hK : CFSG.Open.IsQuasisimple K)
    (f : Matrix.SpecialLinearGroup (Fin 2) E →* K) (hf : Function.Surjective f) :
    4 ≤ Fintype.card E := by
  by_contra hlt
  have := isSolvable_sl_two_of_card_lt_four (not_le.1 hlt)
  have : Group.IsSolvable K := Group.isSolvable_of_surjective hf
  have : Group.IsPerfect K := ⟨hK.1⟩
  have : Nontrivial K := by
    have := hK.2.toNontrivial
    obtain ⟨a, b, hab⟩ := exists_pair_ne (K ⧸ Subgroup.center K)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨a, b, fun h => hab (congrArg _ h)⟩
  exact Group.IsPerfect.not_isSolvable K inferInstance

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
