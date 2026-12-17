module

public import CFSG.LocalAnalysis.StandardType.GGQTwoFinishGen
public import CFSG.LocalAnalysis.StandardType.GGQTwoSwapAB

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly Module

theorem ggQ2_weyl_le_G0 {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {B Bs : Subgroup G}
    {x y : G} {L D J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K)
    (hnb : GGNbr p B x D J y K) :
    M.parabL Set.univ ≤ (ggAutomizer (ggG0 p B x L D J) Bs).map (ggLin (p := p) M.model) := by
  rw [ggQ2fd_parabL_eq]
  refine Subgroup.map_mono ?_
  rw [Subgroup.closure_le]
  rintro _ ⟨k, -, rfl⟩
  by_cases hk : k = M.a
  · have hkK : M.simple k ∈ ggAutomizer K Bs := by
      rw [M.automizer_K]
      refine Subgroup.subset_closure ⟨k, ?_, rfl⟩
      intro hkb
      exact M.a_ne_b (hk.symm.trans hkb)
    exact ggAutomizer_mono Bs (le_ggG0_of_ggNbr hnb) hkK
  · have hkL : M.simple k ∈ ggAutomizer L Bs := by
      rw [M.automizer_L]
      exact Subgroup.subset_closure ⟨k, hk, rfl⟩
    exact ggAutomizer_mono Bs (le_ggG0_left p B x L D J) hkL

theorem ggQ2_finish_of_weyl {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hLB : GGLBalanceInput) (hP : GGStdSubPrimeInput) {B Bs : Subgroup G} {x y : G}
    {L D J K : Subgroup G} (hS : GGQTwoSetting p B Bs x L D J) (hAJ : ggAutomizer J Bs ≠ ⊥)
    (hK1 : GGQTwoK1 p B Bs x D J) (hnb : GGNbr p B x D J y K)
    (M : GGQTwoModel p Bs x y D L J K) {φ : MulAut ↥Bs} (hφ : φ ∈ ggAutomizer ⊤ Bs)
    (h : ∃ w' ∈ M.toLin.weyl, ∀ v ∈ Submodule.span (ZMod p) {M.xV, M.yV},
      w' (ggLin (p := p) M.model φ v) ∈ Submodule.span (ZMod p) {M.xV, M.yV}) :
    φ ∈ ggAutomizer (Subgroup.normalizer (ggG0 p B x L D J : Set G)) Bs := by
  obtain ⟨w', hw'weyl, hw'⟩ := h
  have hw'parabL : w' ∈ M.parabL Set.univ := hw'weyl
  obtain ⟨ψ, hψ, hψw⟩ := Subgroup.mem_map.mp (ggQ2_weyl_le_G0 M hnb hw'parabL)
  refine ggQ2_finish_of_le hLB hP hS hAJ hK1 hnb (le_refl _) hφ hψ (fun b hbD => ?_)
  have hbspan : M.model (Additive.ofMul b) ∈ Submodule.span (ZMod p) {M.xV, M.yV} :=
    (ggQ2x_mem_closure_iff M b).mp (by rw [← hnb.2.1]; exact hbD)
  have hspan' : M.model (Additive.ofMul ((ψ * φ) b)) ∈
      Submodule.span (ZMod p) {M.xV, M.yV} := by
    have heq : M.model (Additive.ofMul ((ψ * φ) b)) =
        w' (ggLin (p := p) M.model φ (M.model (Additive.ofMul b))) := by
      rw [← ggLin_apply_ofMul (p := p) M.model (ψ * φ) b, map_mul,
        mul_apply_eq_comp, hψw]
      rfl
    rw [heq]
    exact hw' _ hbspan
  rw [hnb.2.1]
  exact (ggQ2x_mem_closure_iff M ((ψ * φ) b)).mpr hspan'

end CFSG.StandardType

end
