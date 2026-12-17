module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import CFSG.Mathlib.Data.Finset.Card
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.KA6L
open Matrix
open Finset
open scoped Classical
variable {K : Type} [Field K] {L : Type} [Field L] [Algebra K L]

public theorem count_symm {ι : Type} [Fintype ι] [DecidableEq ι] {ζ : L} (σ : L →ₐ[K] L) (hσζ : σ ζ = ζ ^ 2)
    (hσσ : ∀ u, σ (σ u) = u) (hζ3 : ζ ^ 3 = 1) (D : ι → L) (M : Matrix ι ι L)
    (hM : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (D i)))
    (hσM : M.map σ = M) :
    (univ.filter fun i => D i = ζ).card = (univ.filter fun i => D i = ζ ^ 2).card := by
  have hσM' : M.map σ.toRingHom = M := hσM
  have hcp : (∏ i, (Polynomial.X - Polynomial.C (D i))).map σ.toRingHom =
      ∏ i, (Polynomial.X - Polynomial.C (D i)) := by
    rw [← hM]
    have := Matrix.charpoly_map M σ.toRingHom
    rw [hσM'] at this
    exact this.symm
  have hmul : (∏ i, (Polynomial.X - Polynomial.C (D i))) =
      ((univ.val.map D).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]
    rfl
  have hpoly : ((univ.val.map fun i => σ (D i)).map fun a => Polynomial.X - Polynomial.C a).prod =
      (((univ.val.map D).map fun a => Polynomial.X - Polynomial.C a).prod).map σ.toRingHom := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro i _
    simp [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have h2 : ((univ.val.map fun i => σ (D i)).map fun a => Polynomial.X - Polynomial.C a).prod =
      ((univ.val.map D).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [hpoly]
    rw [hmul] at hcp
    exact hcp
  have hroots : univ.val.map (fun i => σ (D i)) = univ.val.map D := by
    have h1 := congrArg Polynomial.roots h2
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at h1
  have hcount : Multiset.count ζ (univ.val.map (fun i => σ (D i))) =
      Multiset.count ζ (univ.val.map D) := by
    rw [hroots]
  rw [card_filter_eq_count D ζ, ← hcount, ← card_filter_eq_count (fun i => σ (D i)) ζ]
  congr 1
  apply Finset.filter_congr
  intro i _
  constructor
  · intro h
    calc D i = σ (σ (D i)) := (hσσ _).symm
      _ = σ ζ := by rw [h]
      _ = ζ ^ 2 := hσζ
  · intro h
    rw [h, map_pow, hσζ]
    calc (ζ ^ 2) ^ 2 = ζ * ζ ^ 3 := by ring
      _ = ζ := by rw [hζ3, mul_one]

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.KA6L
