module

public import CFSG.LocalAnalysis.GLTheoremB.GammaStarConj
public import CFSG.Yardstones.Md0ec50421ce4.Definitions
import CFSG.HardMathSupport.Solomon.LocalBalance.Prop21
import CFSG.LocalAnalysis.GLTheoremB.Lemma99Setup

namespace CFSG.LocalAnalysis.GLTheoremA.H301
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem centMod_of_mk_mem_centralizer {p : ℕ} (hp : p.Prime) {X L : Subgroup G}
    (hL : GLAPComponent p X L) {a : G} (ha : a ∈ X)
    (hc : QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨a, ha⟩ ∈
      Subgroup.centralizer (barX p X L : Set (↥X ⧸ GLAPPrimeCore p ↥X))) :
    CentMod p L a := by
  have hN : a ∈ Subgroup.normalizer (L : Set G) :=
    GLTheoremB.mem_normalizer_of_barX_normalizes hp le_rfl hL ha (Subgroup.le_normalizer ha)
      (Subgroup.centralizer_le_normalizer _ hc)
  refine ⟨hN, Subgroup.commutator_le.mpr fun l hl b hb => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hlX : l ∈ X := hL.1 hl
  have hcL : ⁅l, a ^ k⁆ ∈ L := by
    have h1 : a ^ k * l⁻¹ * (a ^ k)⁻¹ ∈ L :=
      (Subgroup.mem_normalizer_iff.mp (Subgroup.zpow_mem _ hN k) _).mp (L.inv_mem hl)
    rw [commutatorElement_def]
    simpa only [mul_assoc] using L.mul_mem hl h1
  have hcO : ⁅l, a ^ k⁆ ∈ GLAPPrimeCoreOf p X := by
    refine ⟨⁅(⟨l, hlX⟩ : ↥X), ⟨a, ha⟩ ^ k⁆, (QuotientGroup.eq_one_iff _).mp ?_, ?_⟩
    · have hcomm' : Commute (QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨l, hlX⟩)
          (QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨a, ha⟩) :=
        Subgroup.mem_centralizer_iff.mp hc _ ⟨⟨l, hlX⟩, hl, rfl⟩
      show QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⁅(⟨l, hlX⟩ : ↥X), ⟨a, ha⟩ ^ k⁆ = 1
      rw [map_commutatorElement, map_zpow, commutatorElement_eq_one_iff_mul_comm]
      exact hcomm'.zpow_right k
    · simp [commutatorElement_def]
  have h2 := HardMathSupport.Solomon.LocalBalance.gLAPPrimeCoreOf_inf_le hp X L ⟨hcO, hcL⟩
  rwa [inf_eq_right.mpr hL.1] at h2

end CFSG.LocalAnalysis.GLTheoremA.H301
