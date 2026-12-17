module

public import CFSG.LocalAnalysis.StandardType.GGForkClassify
public import CFSG.LocalAnalysis.StandardType.GGLayerCenterCyclicRootCartan
public import TauCeti.LinearAlgebra.Matrix.Cartan.Classical
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
public import CFSG.LocalAnalysis.StandardType.GGForkCells
import CFSG.Mathlib.Combinatorics.SimpleGraph.IncMatrix
import CFSG.Mathlib.Data.ZMod.Defs
import CFSG.Mathlib.FieldTheory.Finite.Basic
import CFSG.Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import CFSG.Mathlib.LinearAlgebra.Matrix.Defs

public section

namespace CFSG.StandardType

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open LayerCycRoot

private lemma ggTL_A_left {n : ℕ} (i : Fin n) (h : 1 ≤ (i : ℕ)) :
    CartanMatrix.A n i ⟨(i : ℕ) - 1, by omega⟩ = -1 := by
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

private theorem ggTL_leaf_A {n : ℕ} (i : Fin n)
    (h : ∃! c, c ≠ i ∧ CartanMatrix.A n i c ≠ 0) : (i : ℕ) = 0 ∨ (i : ℕ) = n - 1 := by
  obtain ⟨c, -, huniq⟩ := h
  by_cases h0 : (i : ℕ) = 0
  · exact Or.inl h0
  by_cases hl : (i : ℕ) = n - 1
  · exact Or.inr hl
  exfalso
  have h1 : 1 ≤ (i : ℕ) := by omega
  have h2 : (i : ℕ) + 1 < n := by omega
  have hc1 : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) = c := huniq _ ⟨fun hh => by
      have hv := congrArg Fin.val hh
      simp only at hv
      omega, by rw [ggTL_A_left i h1]; norm_num⟩
  have hc2 : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) = c := huniq _ ⟨fun hh => by
      have hv := congrArg Fin.val hh
      simp only at hv
      omega, by rw [ggLK_A_right i h2]; norm_num⟩
  have hv := congrArg Fin.val (hc1.trans hc2.symm)
  simp only at hv
  omega

theorem ggIntCartan_twoLeaf_ker {ι : Type} [Fintype ι] [DecidableEq ι] {M : CoxeterMatrix ι}
    {C : Matrix ι ι ℤ} (hM : GGIsWeylMatrix M) (hC : GGIntCartan M C) {a b : ι} (hab : a ≠ b)
    (ha : ∃! c, c ≠ a ∧ C a c ≠ 0) (hb : ∃! c, c ≠ b ∧ C b c ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {κ μ : ι → ZMod p} (hκ : ∀ i, ∑ j, (C i j : ZMod p) * κ j = 0)
    (hκa : κ a = 0) (hμ : ∀ i, ∑ j, (C i j : ZMod p) * μ j = 0) (hμb : μ b = 0) :
    κ = 0 ∨ μ = 0 := by
  have hp2 : 2 < p := (Fact.out : p.Prime).two_le.lt_of_ne (Ne.symm hp)
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 :=
    intCast_ne_zero_of_natAbs_le_two hp2 (by norm_num) (by norm_num)
  have h1 : ((1 : ℤ) : ZMod p) ≠ 0 := by simp
  have hdet : ∀ {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} (e : Fin n ≃ ι),
      (∀ i j, C (e i) (e j) = T i j) → (T.det : ZMod p) ≠ 0 → κ = 0 ∨ μ = 0 :=
    fun e he hT =>
      Or.inl (ggLK_eq_zero_of_comp e (ggLK_eq_zero_of_det hT (ggLK_transport e he hκ)))
  have hleaf : ∀ {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} (e : Fin n ≃ ι),
      (∀ i j, C (e i) (e j) = T i j) → T.transpose = T → ∀ i₀ : Fin n, KerDetect T p i₀ →
        (i₀ = e.symm a ∨ i₀ = e.symm b) → κ = 0 ∨ μ = 0 := by
    intro n T e he hT i₀ hdet hi
    rcases hi with rfl | rfl
    · refine Or.inl (ggLK_eq_zero_of_comp e (funext fun i =>
        hdet _ (ggLK_left_of_right hT (ggLK_transport e he hκ)) ?_ i))
      simpa using hκa
    · refine Or.inr (ggLK_eq_zero_of_comp e (funext fun i =>
        hdet _ (ggLK_left_of_right hT (ggLK_transport e he hμ)) ?_ i))
      simpa using hμb
  rcases ggIntCartan_models hM hC with ⟨n, e, hn, hA | ⟨hn2, hB | hCC⟩ | ⟨hn4, hD⟩⟩ |
    ⟨e, hE6⟩ | ⟨e, hE7⟩ | ⟨e, hE8⟩ | ⟨e, hF | hF⟩ | ⟨e, hG | hG⟩
  ·
    have hla := ggTL_leaf_A _ (ggLK_leaf_transport e hA ha)
    have hlb := ggTL_leaf_A _ (ggLK_leaf_transport e hA hb)
    have hne : ((e.symm a : Fin n) : ℕ) ≠ (e.symm b : Fin n) := fun h =>
      hab (e.symm.injective (Fin.ext h))
    refine hleaf e hA (CartanMatrix.A_transpose n) ⟨0, hn⟩ (kerDetect_A hp2 hn) ?_
    rcases (show ((e.symm a : Fin n) : ℕ) = 0 ∨ ((e.symm b : Fin n) : ℕ) = 0 by omega) with
      h0 | h0
    · exact Or.inl (Fin.ext h0.symm)
    · exact Or.inr (Fin.ext h0.symm)
  · exact hdet e hB (by rw [CartanMatrix.B_det (by omega)]; exact h2)
  · exact hdet e hCC (by rw [CartanMatrix.C_det (by omega)]; exact h2)
  · refine hdet e hD ?_
    rw [show (CartanMatrix.D n).submatrix Fin.rev Fin.rev =
        (CartanMatrix.D n).submatrix Fin.revPerm Fin.revPerm from rfl,
      Matrix.det_submatrix_equiv_self, CartanMatrix.D_det (by omega)]
    have h4 : ((4 : ℤ) : ZMod p) = ((2 : ℤ) : ZMod p) * ((2 : ℤ) : ZMod p) := by
      push_cast
      norm_num
    rw [h4]
    exact mul_ne_zero h2 h2
  ·
    have hla := ggLK_leaf_E6 _ (ggLK_leaf_transport e hE6 ha)
    have hlb := ggLK_leaf_E6 _ (ggLK_leaf_transport e hE6 hb)
    have hT := CartanMatrix.E_transpose 6
    rcases hla with h | h | h
    · exact hleaf e hE6 hT 0 (kerDetect_E6 hp2) (Or.inl h.symm)
    · rcases hlb with h' | h' | h'
      · exact hleaf e hE6 hT 0 (kerDetect_E6 hp2) (Or.inr h'.symm)
      · exact absurd (e.symm.injective (h.trans h'.symm)) hab
      · exact hleaf e hE6 hT 5 (ggLK_kerDetect_E6_five hp2) (Or.inr h'.symm)
    · exact hleaf e hE6 hT 5 (ggLK_kerDetect_E6_five hp2) (Or.inl h.symm)
  · exact hdet e hE7 (by rw [CartanMatrix.E₇_det]; exact h2)
  · refine hdet e hE8 ?_
    have h8 : (CartanMatrix.E 8).det = 1 := by
      rw [CartanMatrix.E_det (by norm_num)]
      norm_num
    rw [h8]
    exact h1
  · exact hdet e hF (by rw [CartanMatrix.F₄_det]; exact h1)
  · exact hdet (T := CartanMatrix.F₄.transpose) e hF
      (by rw [Matrix.det_transpose, CartanMatrix.F₄_det]; exact h1)
  · exact hdet e hG (by rw [CartanMatrix.G₂_det]; exact h1)
  · exact hdet (T := CartanMatrix.G₂.transpose) e hG
      (by rw [Matrix.det_transpose, CartanMatrix.G₂_det]; exact h1)

end CFSG.StandardType

end
