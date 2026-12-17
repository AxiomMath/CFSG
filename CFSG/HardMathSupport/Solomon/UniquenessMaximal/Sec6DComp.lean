module

public import CFSG.LocalAnalysis.GLTheoremB.PCompBasics
public import CFSG.HardMathSupport.Solomon.LocalBalance.Prop21

public section

set_option linter.unusedSectionVars false

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.LocalBalance

variable {G : Type*} [Group G]

theorem mem_barX_iff {p : ℕ} {X K : Subgroup G} {z : ↥X ⧸ GLAPPrimeCore p ↥X} :
    z ∈ barX p X K ↔ ∃ x : ↥X, (x : G) ∈ K ∧ QuotientGroup.mk' (GLAPPrimeCore p ↥X) x = z := by
  unfold barX
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (Subgroup.mem_subgroupOf).1 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (Subgroup.mem_subgroupOf).2 hx, rfl⟩

variable [Finite G]

theorem gLBConj_X_of_mem {X : Subgroup G} {g : G} (hg : g ∈ X) : GLBConj g X = X :=
  mem_normalizer_iff_gLBConj_eq.1 (Subgroup.le_normalizer hg)

theorem comp_conj {p : ℕ} {X K : Subgroup G} (hK : GLAPComponent p X K) {g : G} (hg : g ∈ X) :
    GLAPComponent p X (GLBConj g K) := by
  have := glaPComponent_gLBConj hK g
  rwa [gLBConj_X_of_mem hg] at this

theorem le_normalizer_of_ne {p : ℕ} {X K K' : Subgroup G} (hK : GLAPComponent p X K)
    (hK' : GLAPComponent p X K') (hne : K ≠ K') : K ≤ Subgroup.normalizer (K' : Set G) := by
  intro g hg
  have hgX : g ∈ X := hK.1 hg
  have hbar : barX p X K ≠ barX p X K' := fun h => hne (glaPComponent_unique hK hK' h)
  have hcomm : ⁅barX p X K, barX p X K'⁆ = ⊥ :=
    CFSG.ComponentClassification.LocalComponents.commute_of_ne _ _ hK.2.2.1 hK'.2.2.1 hbar
  have hcen := Subgroup.commutator_eq_bot_iff_le_centralizer.1 hcomm
  have hg' : QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨g, hgX⟩ ∈ barX p X K :=
    mem_barX_iff.2 ⟨⟨g, hgX⟩, hg, rfl⟩
  have hc := Subgroup.mem_centralizer_iff.1 (hcen hg')
  have hconj : GLBConj (QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨g, hgX⟩) (barX p X K') =
      barX p X K' := by
    set gb := QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨g, hgX⟩ with hgb
    ext z
    rw [mem_gLBConj]
    constructor
    · intro hw
      generalize hw' : gb * z * gb⁻¹ = w at hw
      have h1 : w * gb = gb * w := hc w hw
      have hz : z = gb⁻¹ * (w * gb) := by rw [← hw']; group
      rw [h1] at hz
      have : z = w := by rw [hz]; group
      rw [this]; exact hw
    · intro hz
      have h1 : z * gb = gb * z := hc z hz
      have e : gb * z * gb⁻¹ = z := by rw [← h1]; group
      rw [e]; exact hz
  have hK'g : GLAPComponent p X (GLBConj g K') := comp_conj hK' hgX
  have hbar' : barX p X (GLBConj g K') = barX p X K' := by
    rw [Timmesfeld.ComponentBalance.i113g_barX_gLBConj_eq p hgX K', hconj]
  exact mem_normalizer_iff_gLBConj_eq.2 (glaPComponent_unique hK'g hK' hbar')

end CFSG.HardMathSupport.Solomon.UniquenessMaximal
