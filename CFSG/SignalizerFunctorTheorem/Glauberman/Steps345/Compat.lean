module

public import CFSG.SignalizerFunctorTheorem.Glauberman.Steps345.PrimeCore
public import CFSG.LocalAnalysis.SignalizerFunctor.CompatibleFixedIntersections

public section

open CFSG.Open CFSG.SignalizerFunctor.Helpers

namespace CFSG.SignalizerFunctorTheorem.Glauberman

variable {G : Type*} [Group G] [Finite G] {p : ℕ} {A : Subgroup G} {θ : Subgroup G → Subgroup G}

@[expose] def NormalizerFactors (p q : ℕ) (A : Subgroup G) (θ : Subgroup G → Subgroup G)
    (M Q : Subgroup G) : Prop :=
  signalizerNormalizerCompletion p 1 A θ Q =
    primeCoreIn ({q}ᶜ : Set ℕ) (signalizerNormalizerCompletion p 1 A θ Q) ⊔
      (signalizerNormalizerCompletion p 1 A θ Q ⊓ M)

omit [Finite G] in
theorem Setting.isPGroup (h : Setting p A θ) : IsPGroup p A :=
  RankThreeCoreUniqueness.Helpers.elementary_isPGroup p A h.elementary

omit [Finite G] in
theorem inf_centralizer_le_commonFixed {X : Subgroup G}
    (hX : signalizerCompatible p 1 A θ X) :
    X ⊓ Subgroup.centralizer (A : Set G) ≤ signalizerCommonFixed p 1 A θ := by
  refine le_inf inf_le_right ?_
  refine le_iInf fun S => le_iInf fun hS => ?_
  exact (inf_le_inf_left X (Subgroup.centralizer_le hS.1)).trans (hX.2 S hS)

omit [Finite G] in
theorem compatible_commonFixed :
    signalizerCompatible p 1 A θ (signalizerCommonFixed p 1 A θ) := by
  refine ⟨?_, fun S hS => inf_le_left.trans (Steps678.commonFixed_le_value hS)⟩
  exact (Subgroup.le_centralizer_iff.mp Steps678.commonFixed_le_centralizer).trans
    (Subgroup.centralizer_le_normalizer _)

theorem Setting.isSolvable_commonFixed (h : Setting p A θ) :
    Group.IsSolvable (signalizerCommonFixed p 1 A θ) := by
  obtain ⟨S, hS⟩ := signalizerFunctorEk_nonempty p 1 h.prime A h.elementary h.large_one
  have := h.conditions.solvable S hS
  exact Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective (Steps678.commonFixed_le_value (θ := θ) hS))

omit [Finite G] in
theorem Setting.normalizerCompletion_conj (h : Setting p A θ) (X : Subgroup G) {c : G}
    (hc : c ∈ signalizerCommonFixed p 1 A θ) :
    conjugateSubgroup c (signalizerNormalizerCompletion p 1 A θ X) =
      signalizerNormalizerCompletion p 1 A θ (conjugateSubgroup c X) :=
  signalizer_normalizer_completion_conjugate p 1 A X θ h.conditions.balanced ⟨c, hc⟩

omit [Finite G] in
private theorem conjugateSubgroup_sup_inf (c : G) (K T M : Subgroup G) :
    conjugateSubgroup c (K ⊔ (T ⊓ M)) =
      conjugateSubgroup c K ⊔ (conjugateSubgroup c T ⊓ conjugateSubgroup c M) := by
  have hinj : Function.Injective (MulAut.conj c).toMonoidHom := (MulAut.conj c).injective
  change (K ⊔ (T ⊓ M)).map (MulAut.conj c).toMonoidHom = _
  rw [Subgroup.map_sup, Subgroup.map_inf _ _ _ hinj]

theorem Setting.normalizerFactors_conj (h : Setting p A θ) (q : ℕ) (M Q : Subgroup G) {c : G}
    (hc : c ∈ signalizerCommonFixed p 1 A θ) :
    NormalizerFactors p q A θ (conjugateSubgroup c M) (conjugateSubgroup c Q) ↔
      NormalizerFactors p q A θ M Q := by
  have hinj : Function.Injective (MulAut.conj c).toMonoidHom := (MulAut.conj c).injective
  unfold NormalizerFactors
  rw [← h.normalizerCompletion_conj Q hc, ← primeCoreIn_conj, ← conjugateSubgroup_sup_inf]
  exact (Subgroup.map_injective hinj).eq_iff

omit [Finite G] in
theorem normalizerFactors_of_le {p q : ℕ} {A : Subgroup G} {θ : Subgroup G → Subgroup G}
    {M Q : Subgroup G} (h : signalizerNormalizerCompletion p 1 A θ Q ≤ M) :
    NormalizerFactors p q A θ M Q := by
  unfold NormalizerFactors
  rw [inf_eq_left.mpr h]
  exact (sup_eq_right.mpr (Steps678.primeCoreIn_le _ _)).symm

end CFSG.SignalizerFunctorTheorem.Glauberman
