module

public import CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.Sec8.T85
public import CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.Sec8.TB.Pair
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

open CFSG.Open

universe u

namespace CFSG.SignalizerFunctorTheorem.McBride.Nonsolv

namespace TB

variable {p : ℕ} {G : Type u} [Group G] {A : Subgroup G} {θ : G → Subgroup G}

@[expose] def wKFam (θ : G → Subgroup G) (E F : Subgroup G) : Set (Subgroup G) :=
  {Y | ∃ K' ∈ Ind (thetaOf θ F), Y = wK θ E K'}

theorem wK_map_conj (hA : IsMulCommutative A) {E : Subgroup G} (hEA : E ≤ A)
    (hAH : A ≤ Subgroup.normalizer (thetaOf θ E : Set G)) {a : G} (ha : a ∈ A) (K' : Subgroup G) :
    (wK θ E K').map (MulAut.conj a).toMonoidHom = wK θ E (K'.map (MulAut.conj a).toMonoidHom) := by
  have := hA
  have hcomm : ∀ b ∈ E, b * a = a * b := fun b hb => setLike_mul_comm (hEA hb) ha
  unfold wK
  rw [Subgroup.map_sup, T85.map_conj_lHat (hAH ha),
    Subgroup.map_inf_eq _ _ _ (MulAut.conj a).injective,
    Near.Lemma212.map_conj_centralizer_of_commute E hcomm]

variable [Finite G]

theorem isRegFam_wKFam
    (h : Counterexample p A θ) {E K : Subgroup G} (hB : TypeB p A θ E K)
    {F : Subgroup G} (hF : F ∈ signalizerFunctorEk p 1 A) (hFE : F ≠ E) :
    IsRegFam A (sSup (Msig p A θ)) (wKFam θ E F) (E ⊔ F) := by
  obtain ⟨hdp, htrans, hstab⟩ := h.theorem_8_5 hB hF hFE
  have hΩ := h.isRegFam_line_of_typeB hB.toTypeBCore hF hFE
  have hInd := h.ind_eq_lcal_line_of_typeB hB.toTypeBCore hF hFE
  have hAH := h.isFunctor.normalizes_thetaOf hB.mem.1
  refine ⟨hdp, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨K', hK'⟩ := hΩ.nonempty
    exact ⟨wK θ E K', K', hInd ▸ hK', rfl⟩
  · rintro _ ⟨K', hK', rfl⟩ hbot
    exact hΩ.ne_bot K' (hInd ▸ hK') (le_bot_iff.mp (hbot ▸ le_sup_left))
  · rintro a ha _ ⟨K', hK', rfl⟩
    refine ⟨K'.map (MulAut.conj a).toMonoidHom, ?_,
      wK_map_conj h.elemAbelian.1 hB.mem.1 hAH ha K'⟩
    rw [hInd]
    exact hΩ.map_conj_mem a ha K' (hInd ▸ hK')
  · rintro _ ⟨K', hK', rfl⟩ _ ⟨K'', hK'', rfl⟩
    exact htrans K' hK' K'' hK''
  · rintro _ ⟨K', hK', rfl⟩
    exact hstab K' hK'

end TB

end CFSG.SignalizerFunctorTheorem.McBride.Nonsolv
