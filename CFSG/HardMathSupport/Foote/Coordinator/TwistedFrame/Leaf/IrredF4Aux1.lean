module

public import CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.Step3
public import CFSG.LieType.Chevalley.CoordinateFieldBaseChange
import CFSG.Shared.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.Heis.Coordinates

public noncomputable section

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredF4Aux

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.SeitzReduction
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis

set_option linter.unusedSectionVars false


variable {τ : Tag} {K L : Type} [Field K] [Field L]

theorem coord_frob (Fr : L →+* L) {q : ModGL τ L} (hq : q ∈ Qθ τ L) :
    Units.map (entrywiseHom Fr) q ∈ Qθ τ L ∧
      heisCoord τ L (Units.map (entrywiseHom Fr) q) = fun β => Fr (heisCoord τ L q β) := by
  have e : Units.map (entrywiseHom Fr) q = baseChangeGL Fr q := Units.ext rfl
  rw [e]
  exact IrredE6Aux.coord_baseChange Fr hq

theorem scalarTorus_conj_Qθ (c : Kˣ) {q : ModGL τ K} (hq : q ∈ Qθ τ K) :
    rootTorusSL2 τ K (highRoot τ) c * q * (rootTorusSL2 τ K (highRoot τ) c)⁻¹ ∈ Qθ τ K ∧
      heisCoord τ K (rootTorusSL2 τ K (highRoot τ) c * q * (rootTorusSL2 τ K (highRoot τ) c)⁻¹) =
        (c : K) • heisCoord τ K q := by
  set h := rootTorusSL2 τ K (highRoot τ) c
  refine Aux5.Qθ_ind (P := fun x => h * x * h⁻¹ ∈ Qθ τ K ∧
      heisCoord τ K (h * x * h⁻¹) = (c : K) • heisCoord τ K x) ?_ ?_ ?_ ?_ ?_ q hq
  · rw [mul_one, mul_inv_cancel, heisCoord_one, smul_zero]
    exact ⟨one_mem _, rfl⟩
  · rintro x y hx hy ⟨hxQ, hxc⟩ ⟨hyQ, hyc⟩
    have e : h * (x * y) * h⁻¹ = (h * x * h⁻¹) * (h * y * h⁻¹) := by group
    refine ⟨by rw [e]; exact mul_mem hxQ hyQ, ?_⟩
    rw [e, (heisCoord_spec τ K).mul _ hxQ _ hyQ, (heisCoord_spec τ K).mul _ hx _ hy, hxc, hyc,
      smul_add]
  · rintro x hx ⟨hxQ, hxc⟩
    have e : h * x⁻¹ * h⁻¹ = (h * x * h⁻¹)⁻¹ := by group
    refine ⟨by rw [e]; exact inv_mem hxQ, ?_⟩
    rw [e, heisCoord_inv hxQ, heisCoord_inv hx, hxc, smul_neg]
  · intro β hβ t
    have hconj := ScalarTorusAux.torus_conj_pinnedX (isRoot_highRoot τ) (CoordAux.mem_Deg1.1 hβ).1
      c t
    rw [ScalarTorusAux.exponent_of_Deg1 hβ, zpow_one] at hconj
    rw [hconj]
    refine ⟨IrredE6Aux.pinnedX_mem_Qθ_of_Deg1 hβ _, ?_⟩
    rw [(heisCoord_spec τ K).pinnedX_deg1 β hβ, (heisCoord_spec τ K).pinnedX_deg1 β hβ]
    ext γ
    by_cases hγ : γ = β
    · subst hγ
      simp
    · simp [hγ]
  · intro t
    rw [ScalarTorusAux.torus_conj_pinnedX (isRoot_highRoot τ) (isRoot_highRoot τ) c t]
    refine ⟨Aux5.Xθ_mem _, ?_⟩
    rw [(heisCoord_spec τ K).pinnedX_highRoot, (heisCoord_spec τ K).pinnedX_highRoot, smul_zero]

theorem levi_conj_pinnedX_Deg1 {l : ModGL τ L} (hl : l ∈ Lθ τ L) {β : Fin τ.rank → ℤ}
    (hβ : β ∈ Deg1 τ) (z : L) :
    l * pinnedX τ L β z * l⁻¹ ∈ Qθ τ L ∧
      heisCoord τ L (l * pinnedX τ L β z * l⁻¹) =
        z • heisCoord τ L (l * pinnedX τ L β 1 * l⁻¹) := by
  have hQ1 : l * pinnedX τ L β 1 * l⁻¹ ∈ Qθ τ L :=
    Lθ_conj_mem_Qθ hl (IrredE6Aux.pinnedX_mem_Qθ_of_Deg1 hβ 1)
  by_cases hz : z = 0
  · subst hz
    rw [pinnedX_zero, mul_one, mul_inv_cancel, heisCoord_one, zero_smul]
    exact ⟨one_mem _, rfl⟩
  · set h := rootTorusSL2 τ L (highRoot τ) (Units.mk0 z hz)
    have hconj := ScalarTorusAux.torus_conj_pinnedX (isRoot_highRoot τ)
      (CoordAux.mem_Deg1.1 hβ).1 (Units.mk0 z hz) 1
    rw [ScalarTorusAux.exponent_of_Deg1 hβ, zpow_one, Units.val_mk0, mul_one] at hconj
    have hc : l * h = h * l := IrE8.HeisActAux.comm_torus hl _
    have e : l * pinnedX τ L β z * l⁻¹ = h * (l * pinnedX τ L β 1 * l⁻¹) * h⁻¹ := by
      rw [← hconj]
      calc l * (h * pinnedX τ L β 1 * h⁻¹) * l⁻¹
          = (l * h) * pinnedX τ L β 1 * (l * h)⁻¹ := by group
        _ = (h * l) * pinnedX τ L β 1 * (h * l)⁻¹ := by rw [hc]
        _ = h * (l * pinnedX τ L β 1 * l⁻¹) * h⁻¹ := by group
    obtain ⟨hs1, hs2⟩ := scalarTorus_conj_Qθ (Units.mk0 z hz) hQ1
    rw [e]
    exact ⟨hs1, by rw [hs2, Units.val_mk0]⟩

theorem levi_action {l : ModGL τ L} (hl : l ∈ Lθ τ L) :
    ∃ f : ((Fin τ.rank → ℤ) → L) →ₗ[L] ((Fin τ.rank → ℤ) → L), ∀ q ∈ Qθ τ L,
      l * q * l⁻¹ ∈ Qθ τ L ∧ heisCoord τ L (l * q * l⁻¹) = f (heisCoord τ L q) := by
  classical
  let F : ((Fin τ.rank → ℤ) → L) →ₗ[L] ((Fin τ.rank → ℤ) → L) :=
    ∑ β ∈ rootFinset τ, (LinearMap.proj β : ((Fin τ.rank → ℤ) → L) →ₗ[L] L).smulRight
      (heisCoord τ L (l * pinnedX τ L β 1 * l⁻¹))
  have hF : ∀ v : (Fin τ.rank → ℤ) → L, F v =
      ∑ β ∈ rootFinset τ, v β • heisCoord τ L (l * pinnedX τ L β 1 * l⁻¹) := by
    intro v
    simp [F, LinearMap.sum_apply]
  have hFsingle : ∀ β ∈ Deg1 τ, ∀ z : L, F (Pi.single β z) =
      z • heisCoord τ L (l * pinnedX τ L β 1 * l⁻¹) := by
    intro β hβ z
    rw [hF, Finset.sum_eq_single β]
    · rw [Pi.single_eq_same]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, zero_smul]
    · intro h
      exact absurd (mem_rootFinset.2 (CoordAux.mem_Deg1.1 hβ).1) h
  refine ⟨F, Aux5.Qθ_ind (P := fun q => l * q * l⁻¹ ∈ Qθ τ L ∧
      heisCoord τ L (l * q * l⁻¹) = F (heisCoord τ L q)) ?_ ?_ ?_ ?_ ?_⟩
  · refine ⟨by rw [mul_one, mul_inv_cancel]; exact one_mem _, ?_⟩
    rw [mul_one, mul_inv_cancel, heisCoord_one, map_zero]
  · rintro x y hx hy ⟨hxQ, hxc⟩ ⟨hyQ, hyc⟩
    have e : l * (x * y) * l⁻¹ = (l * x * l⁻¹) * (l * y * l⁻¹) := by group
    refine ⟨by rw [e]; exact mul_mem hxQ hyQ, ?_⟩
    rw [e, (heisCoord_spec τ L).mul _ hxQ _ hyQ, (heisCoord_spec τ L).mul _ hx _ hy, hxc, hyc,
      map_add]
  · rintro x hx ⟨hxQ, hxc⟩
    have e : l * x⁻¹ * l⁻¹ = (l * x * l⁻¹)⁻¹ := by group
    refine ⟨by rw [e]; exact inv_mem hxQ, ?_⟩
    rw [e, heisCoord_inv hxQ, heisCoord_inv hx, hxc, map_neg]
  · intro β hβ t
    obtain ⟨h1, h2⟩ := levi_conj_pinnedX_Deg1 hl hβ t
    refine ⟨h1, ?_⟩
    rw [h2, (heisCoord_spec τ L).pinnedX_deg1 β hβ, hFsingle β hβ t]
  · intro t
    have hU : l * pinnedX τ L (highRoot τ) t * l⁻¹ ∈ Uθ τ L :=
      Lθ_conj_mem_Uθ hl (mem_rootSubgroup.2 ⟨t, rfl⟩)
    obtain ⟨t', ht'⟩ := mem_rootSubgroup.1 hU
    rw [← ht']
    refine ⟨Aux5.Xθ_mem _, ?_⟩
    rw [(heisCoord_spec τ L).pinnedX_highRoot, (heisCoord_spec τ L).pinnedX_highRoot, map_zero]

open Classical in
theorem coord_conj_n {w : WeylGroup τ} (hw : w • highRoot τ = highRoot τ) :
    ∃ ε : (Fin τ.rank → ℤ) → L, (∀ α, IsRoot τ α → ε α * ε α = 1) ∧
      ∀ q ∈ Qθ τ L,
        (canonicalRep (coxeterSystem τ) L w)⁻¹ * q * canonicalRep (coxeterSystem τ) L w ∈ Qθ τ L ∧
        ∀ α, heisCoord τ L
            ((canonicalRep (coxeterSystem τ) L w)⁻¹ * q * canonicalRep (coxeterSystem τ) L w) α =
          if α ∈ Deg1 τ then ε α * heisCoord τ L q (w • α) else 0 := by
  have hex : ∀ β : Fin τ.rank → ℤ, ∃ e : L, IsRoot τ β → e * e = 1 ∧ ∀ c : L,
      canonicalRep (coxeterSystem τ) L w * pinnedX τ L β c *
        (canonicalRep (coxeterSystem τ) L w)⁻¹ = pinnedX τ L (w • β) (e * c) := by
    intro β
    by_cases hβ : IsRoot τ β
    · obtain ⟨e, he, hc⟩ := exists_canonicalRep_mul_pinnedX_mul_inv L w hβ
      exact ⟨e, fun _ => ⟨he, hc⟩⟩
    · exact ⟨1, fun h => absurd h hβ⟩
  choose ε hε using hex
  refine ⟨ε, fun β hβ => (hε β hβ).1, ?_⟩
  generalize canonicalRep (coxeterSystem τ) L w = n at hε ⊢
  have hw' : w⁻¹ • highRoot τ = highRoot τ := inv_smul_eq_iff.2 hw.symm
  have hconj : ∀ μ : Fin τ.rank → ℤ, IsRoot τ μ → ∀ c : L,
      n⁻¹ * pinnedX τ L μ c * n = pinnedX τ L (w⁻¹ • μ) (ε (w⁻¹ • μ) * c) := by
    intro μ hμ c
    have hα : IsRoot τ (w⁻¹ • μ) := IsRoot.smul hμ w⁻¹
    obtain ⟨hεε, hεc⟩ := hε _ hα
    have h1 := hεc (ε (w⁻¹ • μ) * c)
    rw [smul_inv_smul, ← mul_assoc, hεε, one_mul] at h1
    rw [← h1]
    group
  refine Aux5.Qθ_ind ?_ ?_ ?_ ?_ ?_
  · refine ⟨by rw [mul_one, inv_mul_cancel]; exact one_mem _, fun α => ?_⟩
    rw [mul_one, inv_mul_cancel, heisCoord_one, Pi.zero_apply, Pi.zero_apply, mul_zero, ite_self]
  · rintro x y hx hy ⟨hxQ, hxc⟩ ⟨hyQ, hyc⟩
    have e : n⁻¹ * (x * y) * n = (n⁻¹ * x * n) * (n⁻¹ * y * n) := by group
    refine ⟨by rw [e]; exact mul_mem hxQ hyQ, fun α => ?_⟩
    rw [e, (heisCoord_spec τ L).mul _ hxQ _ hyQ, (heisCoord_spec τ L).mul _ hx _ hy, Pi.add_apply,
      Pi.add_apply, hxc α, hyc α]
    by_cases hα : α ∈ Deg1 τ
    · rw [ite_eq_left hα, ite_eq_left hα, ite_eq_left hα, mul_add]
    · rw [ite_eq_right hα, ite_eq_right hα, ite_eq_right hα, add_zero]
  · rintro x hx ⟨hxQ, hxc⟩
    have e : n⁻¹ * x⁻¹ * n = (n⁻¹ * x * n)⁻¹ := by group
    refine ⟨by rw [e]; exact inv_mem hxQ, fun α => ?_⟩
    rw [e, heisCoord_inv hxQ, heisCoord_inv hx, Pi.neg_apply, Pi.neg_apply, hxc α]
    by_cases hα : α ∈ Deg1 τ
    · rw [ite_eq_left hα, ite_eq_left hα, mul_neg]
    · rw [ite_eq_right hα, ite_eq_right hα, neg_zero]
  · intro μ hμ t
    have hμr : IsRoot τ μ := (CoordAux.mem_Deg1.1 hμ).1
    have hαD : w⁻¹ • μ ∈ Deg1 τ :=
      CoordAux.mem_Deg1.2 ⟨IsRoot.smul hμr w⁻¹, by
        rw [CoordsAux.degθ_smul_of_fix hw' μ]; exact (CoordAux.mem_Deg1.1 hμ).2⟩
    rw [hconj μ hμr t]
    refine ⟨IrredE6Aux.pinnedX_mem_Qθ_of_Deg1 hαD _, fun γ => ?_⟩
    rw [(heisCoord_spec τ L).pinnedX_deg1 _ hαD, (heisCoord_spec τ L).pinnedX_deg1 μ hμ]
    by_cases hγ : γ = w⁻¹ • μ
    · subst hγ
      rw [ite_eq_left hαD, Pi.single_eq_same, smul_inv_smul, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hγ]
      by_cases hγD : γ ∈ Deg1 τ
      · have hne : w • γ ≠ μ := fun h => hγ (by rw [← h, inv_smul_smul])
        rw [ite_eq_left hγD, Pi.single_eq_of_ne hne, mul_zero]
      · rw [ite_eq_right hγD]
  · intro t
    have hθ := isRoot_highRoot τ
    rw [hconj _ hθ t, hw']
    refine ⟨Aux5.Xθ_mem _, fun γ => ?_⟩
    rw [(heisCoord_spec τ L).pinnedX_highRoot, (heisCoord_spec τ L).pinnedX_highRoot,
      Pi.zero_apply, Pi.zero_apply, mul_zero, ite_self]

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredF4Aux
