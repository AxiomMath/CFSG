module

public import CFSG.LocalAnalysis.StandardType.GGResTwoNodeIndepFrameK
public import CFSG.LocalAnalysis.StandardType.GGResTwoNodeIndepTransfer
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.LocalAnalysis.StandardType.GGCoxeterLabel

public section

namespace CFSG.StandardType

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem ggNineDepK_dep_of_notComm {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hy : y ∈ Bs)
    (hstrong : ∀ b : ↥Bs, (∀ ψ ∈ ggAutomizer K Bs, ψ b = b) → (b : G) ∈ Subgroup.zpowers y)
    {N : ℕ} (hN : 5 ≤ N) (hpN : p ∣ N) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {MK : CoxeterMatrix Λ} {CK : Matrix Λ Λ ℤ} (e : Fin (N - 1) ≃ Λ)
    (hMK : MK = (CoxeterMatrix.A (N - 1)).reindex e) (hCK : GGIntCartan MK CK) {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs}
    {h : Λ → V} {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hrefl : ∀ i, GGIsReflection p (φ i)) (hpair : ∀ i j, α i (h j) = (CK i j : ZMod p))
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    (hnc : y ∉ (ggBstarComm K Bs).map Bs.subtype) :
    ¬ LinearIndependent (ZMod p) h := by
  intro hind
  have Find := ggXDatumA_indep_frame_K hp2 hH hy hstrong hN hpN e hMK hCK hφ hpair hAK hind
  have hrange : Set.range (fun i : Fin (N - 1) => h (e i)) = Set.range h :=
    e.surjective.range_comp h
  have hymem : ι (Additive.ofMul (⟨y, hy⟩ : ↥Bs)) ∈ Submodule.span (ZMod p) (Set.range h) := by
    rw [← hrange]
    exact Find.x_mem
  have hspan := l6tr_span_eq (p := p) (X := K) (Bs := Bs) (ι := ι) (φ := φ) (h := h) (α := α)
    hφ hrefl hAK
  have hygen : ι (Additive.ofMul (⟨y, hy⟩ : ↥Bs)) ∈
      Submodule.span (ZMod p) (Set.range (fun q : ↥(ggAutomizer K Bs) × V =>
        ggLin (p := p) ι (q.1 : MulAut ↥Bs) q.2 - q.2)) := by
    rw [← hspan]
    exact hymem
  have hyH := nkF_span_gen_le_image (p := p) (X := K) (Bs := Bs) ι hygen
  obtain ⟨d, hd, hdv⟩ := hyH
  obtain ⟨c, hc, rfl⟩ := hd
  apply hnc
  refine Subgroup.mem_map.mpr ⟨c, hc, ?_⟩
  have h1 : ι (Additive.ofMul c) = ι (Additive.ofMul (⟨y, hy⟩ : ↥Bs)) := by
    rw [hdv]
  have h2 : Additive.ofMul c = Additive.ofMul (⟨y, hy⟩ : ↥Bs) := ι.injective h1
  exact congrArg Subtype.val (by simpa using h2)

theorem ggXDatumA_depframe_K {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hy : y ∈ Bs)
    (hstrong : ∀ b : ↥Bs, (∀ ψ ∈ ggAutomizer K Bs, ψ b = b) → (b : G) ∈ Subgroup.zpowers y)
    {N : ℕ} (hpN : p ∣ N) {Λ : Type} [Fintype Λ] [DecidableEq Λ] {MK : CoxeterMatrix Λ}
    {CK : Matrix Λ Λ ℤ} (e : Fin (N - 1) ≃ Λ) (hMK : MK = (CoxeterMatrix.A (N - 1)).reindex e)
    (hCK : GGIntCartan MK CK) {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hpair : ∀ i j, α i (h j) = (CK i j : ZMod p))
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    (hdep : ¬ LinearIndependent (ZMod p) h) :
    GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨y, hy⟩)) := by
  classical
  refine ⟨?_, hpN, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hpair (e i) (e j), ggIndep_cartan_of_reindex e hCK hMK i j]
  · intro h0
    have hy1 : (⟨y, hy⟩ : Bs) ≠ 1 := by
      intro h1
      exact ggRC_y_ne_one hH (by simpa using congrArg Subtype.val h1)
    apply hy1
    have h1 : Additive.ofMul (⟨y, hy⟩ : Bs) = 0 := ι.injective (by simpa using h0)
    have h2 : (⟨y, hy⟩ : Bs) = 1 := by
      have := congrArg Additive.toMul h1
      simpa using this
    exact h2
  · intro i
    exact l6aF_alpha_y hp2 hH hy hφ hpair hCK hAK (e i)
  · intro v hv
    exact l6aF_fix_K hy hstrong hφ hAK v (fun j => by
      have hj := hv (e.symm j)
      simpa using hj)
  · intro hli
    exact hdep ((linearIndependent_equiv (R := ZMod p) e).mp hli)

end CFSG.StandardType

end
