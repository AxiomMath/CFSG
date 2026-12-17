module

public import CFSG.LocalAnalysis.StandardType.GGTwoNodeE6DepAllDefs
public import CFSG.LocalAnalysis.StandardType.GGResTwoNodeIndepFrame
public import CFSG.LocalAnalysis.StandardType.GGTwoNodeE6AllDefs
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.StandardType

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent


theorem e6F_cartan_kernel (j : Fin 6) :
    (CartanMatrix.E 6 j 0 : ZMod 3) - (CartanMatrix.E 6 j 2 : ZMod 3) + (CartanMatrix.E 6 j 4 : ZMod 3) -
      (CartanMatrix.E 6 j 5 : ZMod 3) = 0 := by
  have hint : ((3 : ℕ) : ℤ) ∣ CartanMatrix.E 6 j 0 - CartanMatrix.E 6 j 2 + CartanMatrix.E 6 j 4 -
      CartanMatrix.E 6 j 5 := by
    fin_cases j <;> decide
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (CartanMatrix.E 6 j 0 - CartanMatrix.E 6 j 2 + CartanMatrix.E 6 j 4 - CartanMatrix.E 6 j 5) 3).mpr
    hint
  push_cast at h
  exact h

theorem ggIndepE6_x_mem_span {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {h : Fin 6 → V}
    {α : Fin 6 → Module.Dual (ZMod 3) V} {x : V}
    (hpair : ∀ i j, α i (h j) = (CartanMatrix.E 6 i j : ZMod 3))
    (hind : LinearIndependent (ZMod 3) h)
    (hfix : ∀ v, (∀ i, α i v = 0) → v ∈ Submodule.span (ZMod 3) {x}) :
    x ∈ Submodule.span (ZMod 3) (Set.range h) := by
  classical
  let v : V := h 0 - h 2 + h 4 - h 5
  have hv_mem : v ∈ Submodule.span (ZMod 3) (Set.range h) :=
    Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨2, rfl⟩))
      (Submodule.subset_span ⟨4, rfl⟩)) (Submodule.subset_span ⟨5, rfl⟩)
  have hv_ker : ∀ j, α j v = 0 := by
    intro j
    simp only [v, map_sub, map_add, hpair]
    exact e6F_cartan_kernel j
  have hv_ne : v ≠ 0 := by
    intro h0
    have hsum : ∑ i : Fin 6, (fun i : Fin 6 => if i = 0 then (1 : ZMod 3) else if i = 2 then -1
        else if i = 4 then 1 else if i = 5 then -1 else 0) i • h i = 0 := by
      rw [Fin.sum_univ_six]
      simp only [v] at h0
      simp
      first
        | (rw [sub_eq_add_neg, sub_eq_add_neg] at h0; exact h0)
    have h2 := (Fintype.linearIndependent_iff.mp hind)
      (fun i : Fin 6 => if i = 0 then (1 : ZMod 3) else if i = 2 then -1
        else if i = 4 then 1 else if i = 5 then -1 else 0) hsum 0
    simp at h2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hfix v hv_ker)
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hv_ne
    rw [← hc, zero_smul]
  have hx : x = c⁻¹ • v := by
    rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [hx]
  exact Submodule.smul_mem _ _ hv_mem

private theorem ggXDatumE6_common (hFix : GGTBFixInput) {G : Type} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G}
    {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] {ML : CoxeterMatrix Λ} {CL : Matrix Λ Λ ℤ} (e : Fin 6 ≃ Λ)
    (hML : ML = CoxeterMatrix.E₆.reindex e) (hCL : GGIntCartan ML CL) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hpair : ∀ i j, α i (h j) = (CL i j : ZMod p))
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range φ)) :
    (∀ i j, α (e i) (h (e j)) = (CartanMatrix.E 6 i j : ZMod p)) ∧
      (ι (Additive.ofMul ⟨x, hx⟩) ≠ 0) ∧
      (∀ i : Fin 6, α (e i) (ι (Additive.ofMul ⟨x, hx⟩)) = 0) ∧
      (∀ v : V, (∀ i : Fin 6, α (e i) v = 0) →
        v ∈ Submodule.span (ZMod p) ({ι (Additive.ofMul ⟨x, hx⟩)} : Set V)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hpair (e i) (e j), e6Cartan_reindex e hCL hML i j]
  · intro h0
    have hx1 : (⟨x, hx⟩ : Bs) ≠ 1 := by
      intro h1
      exact l6aF_x_ne_one hH (by simpa using congrArg Subtype.val h1)
    apply hx1
    have h1 : Additive.ofMul (⟨x, hx⟩ : Bs) = 0 := ι.injective (by simpa using h0)
    have h2 : (⟨x, hx⟩ : Bs) = 1 := by
      have := congrArg Additive.toMul h1
      simpa using this
    exact h2
  · intro i
    exact l6aF_alpha_x hp2 hH hx hφ hpair hCL hAL (e i)
  · intro v hv
    exact ggIndep_fixL hFix hH hx hφ hAL v (fun j => by
      have hj := hv (e.symm j)
      simpa using hj)

theorem ggXDatumE6_indep_frame (hFix : GGTBFixInput) {G : Type} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp3 : p = 3) {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G}
    {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] {ML : CoxeterMatrix Λ} {CL : Matrix Λ Λ ℤ} (e : Fin 6 ≃ Λ)
    (hML : ML = CoxeterMatrix.E₆.reindex e) (hCL : GGIntCartan ML CL) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hpair : ∀ i j, α i (h j) = (CL i j : ZMod p))
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range φ))
    (hind : LinearIndependent (ZMod p) h) :
    GGIndepE6Frame (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨x, hx⟩)) := by
  classical
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hpair', hx_ne, hx_ker, hfix'⟩ :=
    ggXDatumE6_common hFix hp2 hH hx e hML hCL hφ hpair hAL
  have hind' : LinearIndependent (ZMod p) (fun i => h (e i)) :=
    (linearIndependent_equiv (R := ZMod p) e).mpr hind
  refine ⟨hpair', hind', hx_ne, hx_ker, ?_⟩
  subst hp3
  exact ggIndepE6_x_mem_span hpair' hind' hfix'

theorem ggXDatumE6_dep_frame (hFix : GGTBFixInput) {G : Type} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G}
    {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] {ML : CoxeterMatrix Λ} {CL : Matrix Λ Λ ℤ} (e : Fin 6 ≃ Λ)
    (hML : ML = CoxeterMatrix.E₆.reindex e) (hCL : GGIntCartan ML CL) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hpair : ∀ i j, α i (h j) = (CL i j : ZMod p))
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range φ))
    (hdep : ¬ LinearIndependent (ZMod p) h) :
    GGDepE6Frame (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨x, hx⟩)) := by
  classical
  obtain ⟨hpair', hx_ne, hx_ker, hfix'⟩ :=
    ggXDatumE6_common hFix hp2 hH hx e hML hCL hφ hpair hAL
  refine ⟨hpair', hx_ne, hx_ker, hfix', ?_⟩
  intro hli
  exact hdep ((linearIndependent_equiv (R := ZMod p) e).mp hli)

end CFSG.StandardType

end
