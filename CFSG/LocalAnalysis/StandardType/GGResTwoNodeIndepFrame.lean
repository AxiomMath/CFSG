module

public import CFSG.LocalAnalysis.StandardType.GGTwoNodeIndepDefs
public import CFSG.LocalAnalysis.StandardType.GGTBTorCartan
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.GroupTheory.Coxeter.Matrix
import CFSG.Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import CFSG.Shared.LocalAnalysis.StandardType.GGCoxeterLabel

public section

namespace CFSG.StandardType

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

public theorem l6aF_automizer_fixes_x {G : Type} [Group G] [Finite G] {p : ℕ}
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G}
    (hcfg : GGConfig p B Bs x L D J) (hxBs : x ∈ Bs) :
    ∀ ψ ∈ ggAutomizer L Bs, ψ ⟨x, hxBs⟩ = ⟨x, hxBs⟩ := by
  have hcent : L ≤ Subgroup.centralizer ({x} : Set G) := hcfg.tableB_facts.2.2.2.1
  have hle : ggAutomizer L Bs ≤ MulAction.stabilizer (MulAut ↥Bs) (⟨x, hxBs⟩ : ↥Bs) := by
    rw [ggAutomizer, Subgroup.closure_le]
    intro ψ hψ
    obtain ⟨g, hgL, -, hg⟩ := hψ
    have hmem : g ∈ Subgroup.centralizer ({x} : Set G) := hcent hgL
    have hcomm : g * x = x * g :=
      ((Subgroup.mem_centralizer_iff.mp hmem) x (by simp)).symm
    change ψ • (⟨x, hxBs⟩ : ↥Bs) = (⟨x, hxBs⟩ : ↥Bs)
    rw [MulAut.smul_def]
    apply Subtype.ext
    have h : ((ψ ⟨x, hxBs⟩ : ↥Bs) : G) = g * x * g⁻¹ := by
      have h1 := hg (⟨x, hxBs⟩ : ↥Bs)
      simpa using h1
    rw [h, hcomm]
    group
  intro ψ hψ
  simpa only [MulAction.mem_stabilizer_iff, MulAut.smul_def] using hle hψ

public theorem l6aF_alpha_x {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs)
    {Λ : Type} {ML : CoxeterMatrix Λ} {CL : Matrix Λ Λ ℤ} {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs}
    {h : Λ → V} {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ o w, ggLin (p := p) ι (φ o) w = w - α o w • h o)
    (hL : ∀ i j : Λ, α i (h j) = (CL i j : ZMod p))
    (hCL : GGIntCartan ML CL)
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range φ)) :
    ∀ j : Λ, α j (ι (Additive.ofMul ⟨x, hx⟩)) = 0 := by
  intro j
  have hfix := l6aF_automizer_fixes_x hH.1 hx
  have hmem : φ j ∈ ggAutomizer L Bs := by
    rw [hAL]
    exact Subgroup.subset_closure ⟨j, rfl⟩
  have hfixj : φ j ⟨x, hx⟩ = ⟨x, hx⟩ := hfix (φ j) hmem
  have hlin : ggLin (p := p) ι (φ j) (ι (Additive.ofMul ⟨x, hx⟩)) =
      ι (Additive.ofMul ⟨x, hx⟩) :=
    (ggLin_fix_iff (p := p) ι (φ j) ⟨x, hx⟩).mp hfixj
  have h1 := hφ j (ι (Additive.ofMul ⟨x, hx⟩))
  rw [hlin] at h1
  have h2 : α j (ι (Additive.ofMul ⟨x, hx⟩)) • h j = 0 :=
    sub_eq_self.mp h1.symm
  have h3 : α j (α j (ι (Additive.ofMul ⟨x, hx⟩)) • h j) = 0 := by
    rw [h2, map_zero]
  have hpair : α j (h j) = (2 : ZMod p) := by
    rw [hL j j, hCL.1 j]
    norm_num
  rw [map_smul, smul_eq_mul, hpair] at h3
  exact (mul_eq_zero.mp h3).resolve_right (two_ne_zero_of_ne_two hp2)

theorem l6aF_A_mul_d {p N : ℕ} [Fact p.Prime] (hpN : p ∣ N)
    (j : Fin (N - 1)) :
    ∑ k : Fin (N - 1), (CartanMatrix.A (N - 1) j k : ZMod p) *
      (((k : ℕ) + 1 : ℕ) : ZMod p) = 0 := by
  let d : Fin (N - 1) → ZMod p := fun k => (((k : ℕ) + 1 : ℕ) : ZMod p)
  change ∑ k, (CartanMatrix.A (N - 1) j k : ZMod p) * d k = 0
  rw [cartanA_row d j]
  have hc' : ∀ m : ℕ, (fun m => if hm : m < N - 1 then d ⟨m, hm⟩ else 0) m =
      (if m < N - 1 then (((m : ℕ) + 1 : ℕ) : ZMod p) else 0) := by
    intro m
    by_cases hm : m < N - 1
    · simp [d, hm]
    · simp [hm]
  have hprev : (j : ℕ) - 1 < N - 1 := by omega
  simp only [hc']
  by_cases hlast : (j : ℕ) + 1 < N - 1
  · rw [ite_eq_left j.isLt, ite_eq_left hlast]
    by_cases hj0 : (j : ℕ) = 0
    · rw [ite_eq_left hj0, hj0]; norm_num
    · rw [ite_eq_right hj0, ite_eq_left hprev]
      have hsub : ((↑j - 1 : ℕ) : ZMod p) = (↑j : ZMod p) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ (j : ℕ))]
        norm_num
      simp only [Nat.cast_add, Nat.cast_one]
      rw [hsub]; ring
  · rw [ite_eq_left j.isLt, ite_eq_right hlast]
    have hlast' : (j : ℕ) + 1 = N - 1 := by omega
    by_cases hj0 : (j : ℕ) = 0
    · rw [ite_eq_left hj0, hj0]
      have hN : N = 2 := by omega
      have h2 : (2 : ZMod p) = 0 := by
        have hNcast : ((N : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p N).2 hpN
        simpa [hN] using hNcast
      norm_num
      exact h2
    · rw [ite_eq_right hj0, ite_eq_left hprev]
      have hjval : (j : ℕ) = N - 2 := by omega
      have e1 : (N - 2 : ℕ) + 1 = N - 1 := by omega
      have e2 : (N - 2 : ℕ) - 1 + 1 = N - 2 := by omega
      rw [hjval, e1, e2]
      convert l04fD5_two_mul_pred_sub (p := p) (N := N) hpN (by omega) using 1
      ring

theorem ggIndep_x_mem_span {p N : ℕ} [Fact p.Prime] (hpN : p ∣ N) (hN : 2 ≤ N) {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] {h : Fin (N - 1) → V}
    {α : Fin (N - 1) → Module.Dual (ZMod p) V} {x : V}
    (hpair : ∀ i j, α i (h j) = (CartanMatrix.A (N - 1) i j : ZMod p))
    (hind : LinearIndependent (ZMod p) h)
    (hfix : ∀ v, (∀ i, α i v = 0) → v ∈ Submodule.span (ZMod p) {x}) :
    x ∈ Submodule.span (ZMod p) (Set.range h) := by
  classical
  let v : V := ∑ k : Fin (N - 1), (((k : ℕ) + 1 : ℕ) : ZMod p) • h k
  have hv_mem : v ∈ Submodule.span (ZMod p) (Set.range h) :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hv_ker : ∀ j, α j v = 0 := by
    intro j
    have h1 := l6aF_A_mul_d hpN j
    simp only [v, map_sum, map_smul, smul_eq_mul, hpair]
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hv_ne : v ≠ 0 := by
    intro h0
    have h2 := (Fintype.linearIndependent_iff.mp hind)
      (fun k => (((k : ℕ) + 1 : ℕ) : ZMod p)) h0 ⟨0, by omega⟩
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

theorem ggIndep_x_eq_smul_center {p N : ℕ} [Fact p.Prime] (hpN : p ∣ N) (hN : 2 ≤ N) {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] {h : Fin (N - 1) → V}
    {α : Fin (N - 1) → Module.Dual (ZMod p) V} {x : V}
    (hpair : ∀ i j, α i (h j) = (CartanMatrix.A (N - 1) i j : ZMod p))
    (hind : LinearIndependent (ZMod p) h)
    (hfix : ∀ v, (∀ i, α i v = 0) → v ∈ Submodule.span (ZMod p) {x}) :
    ∃ c : ZMod p, c ≠ 0 ∧
      x = c • ∑ k : Fin (N - 1), (((k : ℕ) + 1 : ℕ) : ZMod p) • h k := by
  classical
  let v : V := ∑ k : Fin (N - 1), (((k : ℕ) + 1 : ℕ) : ZMod p) • h k
  have hv_ker : ∀ j, α j v = 0 := by
    intro j
    have h1 := l6aF_A_mul_d hpN j
    simp only [v, map_sum, map_smul, smul_eq_mul, hpair]
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hv_ne : v ≠ 0 := by
    intro h0
    have h2 := (Fintype.linearIndependent_iff.mp hind)
      (fun k => (((k : ℕ) + 1 : ℕ) : ZMod p)) h0 ⟨0, by omega⟩
    simp at h2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hfix v hv_ker)
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hv_ne
    rw [← hc, zero_smul]
  exact ⟨c⁻¹, inv_ne_zero hc0, by
    show x = c⁻¹ • v
    rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩

theorem ggIndep_center_functional_vanish {p N : ℕ} [Fact p.Prime] (hpN : p ∣ N) {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] {h : Fin (N - 1) → V}
    {α : Fin (N - 1) → Module.Dual (ZMod p) V}
    (hpair : ∀ i j, α i (h j) = (CartanMatrix.A (N - 1) i j : ZMod p)) {w : V}
    (hw : w ∈ Submodule.span (ZMod p) (Set.range h)) :
    (∑ i : Fin (N - 1), (((i : ℕ) + 1 : ℕ) : ZMod p) • α i) w = 0 := by
  classical
  refine Submodule.span_induction (p := fun w _ => (∑ i : Fin (N - 1),
    (((i : ℕ) + 1 : ℕ) : ZMod p) • α i) w = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨j, rfl⟩
    have h1 := l6aF_A_mul_d hpN j
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hpair]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsymm : (CartanMatrix.A (N - 1) i j : ZMod p) = (CartanMatrix.A (N - 1) j i : ZMod p) := by
      simp only [CartanMatrix.A, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    rw [hsymm, mul_comm]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro c a _ ha
    rw [map_smul, ha, smul_zero]

theorem ggXDatumA_indep_frame (hFix : GGTBFixInput) {G : Type} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G}
    {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs) {N : ℕ} (hN : 5 ≤ N)
    (hpN : p ∣ N) {Λ : Type} [Fintype Λ] [DecidableEq Λ] {ML : CoxeterMatrix Λ}
    {CL : Matrix Λ Λ ℤ} (e : Fin (N - 1) ≃ Λ) (hML : ML = (CoxeterMatrix.A (N - 1)).reindex e)
    (hCL : GGIntCartan ML CL) {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hpair : ∀ i j, α i (h j) = (CL i j : ZMod p))
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range φ))
    (hind : LinearIndependent (ZMod p) h) :
    GGIndepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨x, hx⟩)) := by
  classical
  have hpair' : ∀ i j, α (e i) (h (e j)) = (CartanMatrix.A (N - 1) i j : ZMod p) := by
    intro i j
    rw [hpair (e i) (e j), ggIndep_cartan_of_reindex e hCL hML i j]
  have hind' : LinearIndependent (ZMod p) (fun i => h (e i)) :=
    (linearIndependent_equiv (R := ZMod p) e).mpr hind
  have hfix' : ∀ v : V, (∀ i : Fin (N - 1), α (e i) v = 0) →
      v ∈ Submodule.span (ZMod p) ({ι (Additive.ofMul ⟨x, hx⟩)} : Set V) := by
    intro v hv
    exact ggIndep_fixL hFix hH hx hφ hAL v (fun j => by
      have hj := hv (e.symm j)
      simpa using hj)
  refine ⟨hpair', hpN, hind', ?_, ?_, ?_, hfix'⟩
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
  · exact ggIndep_x_mem_span hpN (by omega) hpair' hind' hfix'

end CFSG.StandardType

end
