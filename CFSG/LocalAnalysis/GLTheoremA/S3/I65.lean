module

public import CFSG.LocalAnalysis.GLTheoremA.S3.KData
public import CFSG.LocalAnalysis.GLTheoremA.PartI.I2611
public import CFSG.HardMathSupport.Solomon.LocalBalance.BarAut
public import CFSG.LocalAnalysis.GLTheoremA.S3.Inputs
import CFSG.Shared.HardMathSupport.Solomon.LocalBalance.BarAut

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup)
open CFSG.ComponentClassification.OuterAutomorphisms (inner)
open CFSG.ComponentClassification.PerfectAutomorphisms (centerQuotientHom centerQuotientHom_injective)
open CFSG.HardMathSupport.Solomon.LocalBalance (barAut barAut_mk)

theorem i65At_of {G : Type} [Group G] [Finite G] {p : ℕ} (h : KD65 p) : I65At G p := by
  unfold I65At
  intro hp _hp2 X K _hX hK hchev hex
  obtain ⟨a, ha, hap, _, hni⟩ := hex
  have hq : CFSG.Open.IsQuasisimple (PQuot p K) := isQuasisimple_pQuot_of_glaPComponent hp hK
  have : Group.IsPerfect (PQuot p K) := ⟨hq.1⟩
  have hsimple : IsSimpleGroup (PSimple p K) := hq.2
  have hnonab : ∃ x y : PSimple p K, x * y ≠ y * x :=
    CFSG.ComponentClassification.Helpers.quasisimple_central_quotient_nonabelian _ hq
  have hcenter : IsPGroup p (Subgroup.center (PQuot p K)) := l227_isPGroup_center_pQuot hp K
  set γ : ↥(Subgroup.normalizer (K : Set G)) := ⟨a⁻¹, Subgroup.inv_mem _ ha⟩ with hγ
  have hγp : γ ^ p = 1 := Subtype.ext (by simp [hγ, inv_pow, hap])
  refine h (PSimple p K) hsimple hnonab hchev
    ⟨centerQuotientHom (PQuot p K) (barAut p K γ), ?_,
      fun hmem => hni (inducesInnerMod_of_inner ha hmem)⟩
    (PQuot p K) hq hcenter ⟨MulEquiv.refl _⟩
  rw [← map_pow, ← map_pow, hγp, map_one, map_one]

end CFSG.LocalAnalysis.GLTheoremA
