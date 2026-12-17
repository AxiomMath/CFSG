module

public import CFSG.LocalAnalysis.StandardType.GGQTwoCor81
public import CFSG.LocalAnalysis.StandardType.GGQTwoLin

public section

namespace CFSG.StandardType

open Module

theorem ggQ2_finishD {G : Type} [Group G] [Finite G] {p : ℕ} (hLB : GGLBalanceInput)
    (hP : GGStdSubPrimeInput) {B Bs : Subgroup G} {x : G} {L D J : Subgroup G}
    (hS : GGQTwoSetting p B Bs x L D J) (hAJ : ggAutomizer J Bs ≠ ⊥)
    (hK1 : GGQTwoK1 p B Bs x D J) {y : G} {K : Subgroup G} (hnb : GGNbr p B x D J y K)
    {φ ψ : MulAut ↥Bs} (hφ : φ ∈ ggAutomizer ⊤ Bs) (hψ : ψ ∈ ggAutomizer L Bs)
    (hD : ∀ b : ↥Bs, (b : G) ∈ D → (((ψ * φ) b : ↥Bs) : G) ∈ D) :
    φ ∈ ggAutomizer (Subgroup.normalizer (ggG0 p B x L D J : Set G)) Bs := by
  obtain ⟨hcfg, -, -, -, -⟩ := hS.1
  obtain ⟨hI, hBstar, hStdSub⟩ := hcfg
  have hDBs : D ≤ Bs := hStdSub.1.1.trans hBstar.1
  obtain ⟨g, -, hgBs, hφg⟩ := mem_ggAutomizer_iff.mp hφ
  obtain ⟨k, hkL, hkBs, hψk⟩ := mem_ggAutomizer_iff.mp hψ
  have hψφg : ∀ b : ↥Bs, (((ψ * φ) b : ↥Bs) : G) = (k * g) * b * (k * g)⁻¹ := by
    intro b
    rw [MulAut.mul_apply, hψk (φ b), hφg b]
    group
  have hxmem : x ∈ D := by
    rw [hnb.2.1]
    exact Subgroup.subset_closure (Set.mem_insert x {y})
  have hymem : y ∈ D := by
    rw [hnb.2.1]
    exact Subgroup.subset_closure (Set.mem_insert_of_mem x rfl)
  have hxBs : x ∈ Bs := hDBs hxmem
  have hyBs : y ∈ Bs := hDBs hymem
  have hconj_x : (k * g) * x * (k * g)⁻¹ ∈ D := by
    have h := hD ⟨x, hxBs⟩ hxmem
    rwa [hψφg ⟨x, hxBs⟩] at h
  have hconj_y : (k * g) * y * (k * g)⁻¹ ∈ D := by
    have h := hD ⟨y, hyBs⟩ hymem
    rwa [hψφg ⟨y, hyBs⟩] at h
  let E : Subgroup G :=
    { carrier := {d : G | (k * g) * d * (k * g)⁻¹ ∈ D}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change (k * g) * (a * b) * (k * g)⁻¹ ∈ D
        have h : (k * g) * (a * b) * (k * g)⁻¹ =
            ((k * g) * a * (k * g)⁻¹) * ((k * g) * b * (k * g)⁻¹) := by group
        rw [h]
        exact D.mul_mem ha hb
      inv_mem' := by
        intro a ha
        change (k * g) * a⁻¹ * (k * g)⁻¹ ∈ D
        have h : (k * g) * a⁻¹ * (k * g)⁻¹ = ((k * g) * a * (k * g)⁻¹)⁻¹ := by group
        rw [h]
        exact D.inv_mem ha }
  have hDleE : D ≤ E := by
    rw [hnb.2.1]
    refine (Subgroup.closure_le E).mpr ?_
    intro d hd
    rw [Set.mem_insert_iff] at hd
    rcases hd with hd_eq | hd_mem
    · rw [hd_eq]
      exact hconj_x
    · rw [Set.mem_singleton_iff] at hd_mem
      rw [hd_mem]
      exact hconj_y
  have hmN : (k * g) ∈ Subgroup.normalizer (Bs : Set G) := Subgroup.mul_mem _ hkBs hgBs
  have hmD : (k * g) ∈ Subgroup.normalizer (D : Set G) :=
    Subgroup.mem_normalizer_fintype (S := (D : Set G))
      (fun n hn => show (k * g) * n * (k * g)⁻¹ ∈ D from hDleE hn)
  have hmG0 : (k * g) ∈ Subgroup.normalizer (ggG0 p B x L D J : Set G) :=
    ggQ2_normalizer_inf_le hLB hP hS.1 hAJ hK1 (Subgroup.mem_inf.mpr ⟨hmN, hmD⟩)
  have hkG0 : k ∈ Subgroup.normalizer (ggG0 p B x L D J : Set G) :=
    Subgroup.le_normalizer (le_ggG0_left p B x L D J hkL)
  have hgG0 : g ∈ Subgroup.normalizer (ggG0 p B x L D J : Set G) := by
    have h : k⁻¹ * (k * g) ∈ Subgroup.normalizer (ggG0 p B x L D J : Set G) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ hkG0) hmG0
    simpa using h
  exact mem_ggAutomizer_iff.mpr ⟨g, hgG0, hgBs, hφg⟩

private theorem ggQ2fd_parabL_L {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    {Bs : Subgroup G} {x y : G} {D L J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K) :
    M.parabL {k | k ≠ M.a} = (ggAutomizer L Bs).map (ggLin (p := p) M.model) := by
  rw [ggQ2fd_parabL_eq, ← M.automizer_L]

theorem ggQ2_xBridge {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {Bs : Subgroup G}
    {x y : G} {D L J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K)
    (hDxy : D = Subgroup.closure {x, y}) {φ : MulAut ↥Bs}
    (h : ∃ w' ∈ M.parabL {k | k ≠ M.a}, ∀ v ∈ Submodule.span (ZMod p) {M.xV, M.yV},
      w' (ggLin (p := p) M.model φ v) ∈ Submodule.span (ZMod p) {M.xV, M.yV}) :
    ∃ ψ ∈ ggAutomizer L Bs, ∀ b : ↥Bs, (b : G) ∈ D → (((ψ * φ) b : ↥Bs) : G) ∈ D := by
  obtain ⟨w', hw'parabL, hw'⟩ := h
  rw [ggQ2fd_parabL_L M] at hw'parabL
  obtain ⟨ψ, hψ, hψw⟩ := Subgroup.mem_map.mp hw'parabL
  refine ⟨ψ, hψ, fun b hbD => ?_⟩
  have hbspan : M.model (Additive.ofMul b) ∈ Submodule.span (ZMod p) {M.xV, M.yV} :=
    (ggQ2x_mem_closure_iff M b).mp (by rw [← hDxy]; exact hbD)
  have hspan' : M.model (Additive.ofMul ((ψ * φ) b)) ∈
      Submodule.span (ZMod p) {M.xV, M.yV} := by
    have heq : M.model (Additive.ofMul ((ψ * φ) b)) =
        w' (ggLin (p := p) M.model φ (M.model (Additive.ofMul b))) := by
      rw [← ggLin_apply_ofMul (p := p) M.model (ψ * φ) b, map_mul,
        mul_apply_eq_comp, hψw]
    rw [heq]
    exact hw' _ hbspan
  rw [hDxy]
  exact (ggQ2x_mem_closure_iff M ((ψ * φ) b)).mpr hspan'

end CFSG.StandardType

end
