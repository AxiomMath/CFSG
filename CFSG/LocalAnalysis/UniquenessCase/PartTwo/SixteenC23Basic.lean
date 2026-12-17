module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenSetupB
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenUniqueMax
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.ElevenFourteenSylow
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenResultsB
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenTwentyThree
public import CFSG.LocalAnalysis.UniquenessCase.UC6S846d
public import CFSG.LocalAnalysis.UniquenessCase.UCR638
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
  CFSG.LocalAnalysis.WeakClosure81
open scoped commutatorElement Pointwise

variable {G : Type} [Group G] [Finite G]

theorem c23_inf_conjSubgroup_eq_bot (D : Data G) (h22 : R1622 D) {V₀ V : Subgroup G}
    (h : Hyp16 D V₀ V) {U : Subgroup G} (hUV : U ≤ V)
    (hU : ∀ w ∈ U, w ≠ 1 → UniqueMax D.M (D.M ⊓ centralizer ({w} : Set G))) {g : G}
    (hg : g ∉ D.M) : V ⊓ conjSubgroup U g = ⊥ := by
  have hV : IsElemAbelian 2 V := h.hyp125.isElemAbelian
  rw [Subgroup.eq_bot_iff_forall]
  intro a ha
  by_contra ha1
  obtain ⟨haV, haU⟩ := Subgroup.mem_inf.mp ha
  have huU : g * a * g⁻¹ ∈ U := mem_conjSubgroup_iff.mp haU
  have hu1 : g * a * g⁻¹ ≠ 1 := by
    intro hc
    apply ha1
    have hconj : a = g⁻¹ * (g * a * g⁻¹) * g := by group
    rw [hconj, hc]
    simp
  have huV : g * a * g⁻¹ ∈ V := hUV huU
  have hu2 : (g * a * g⁻¹) ^ 2 = 1 := by simpa using hV.2 (g * a * g⁻¹) huV
  have hC : centralizer ({g * a * g⁻¹} : Set G) ≤ D.M :=
    (centralizer_le_of_uniqueMax D.maxLocal hu1 ⟨1, by simpa using hu2⟩
      (hU (g * a * g⁻¹) huU hu1)).1
  have hΓ : rankThreeGamma 1 2 (Subgroup.zpowers (g * a * g⁻¹)) ≤ D.M :=
    s16b_gamma_le_of_centralizer_le hu2 hC
  have h22' := h22 V₀ V h g hg (Subgroup.zpowers (g * a * g⁻¹))
    (Subgroup.zpowers_le.2 huV) hΓ
  have hv : a ∈ conjSubgroup (Subgroup.zpowers (g * a * g⁻¹)) g ⊓ V :=
    Subgroup.mem_inf.2 ⟨mem_conjSubgroup_iff.2 (Subgroup.mem_zpowers _), haV⟩
  rw [h22', Subgroup.mem_bot] at hv
  exact ha1 hv

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
