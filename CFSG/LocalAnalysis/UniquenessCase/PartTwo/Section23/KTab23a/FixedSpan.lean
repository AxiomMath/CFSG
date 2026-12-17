module

import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KTab23a.FixedLine
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
import CFSG.Mathlib.LinearAlgebra.FiniteSpan

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KTabA

open scoped Matrix Pointwise

private def fs_fixed {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (p : ℕ) {Γ : Subgroup (GL ι K)} (S : Sylow p ↥Γ) : Submodule K (ι → K) :=
  { carrier := {v | ∀ s ∈ (S : Subgroup ↥Γ), ((s : GL ι K) : Matrix ι ι K) *ᵥ v = v}
    zero_mem' := by
      intro s _
      rw [Matrix.mulVec_zero]
    add_mem' := by
      intro x y hx hy s hs
      rw [Matrix.mulVec_add, hx s hs, hy s hs]
    smul_mem' := by
      intro c x hx s hs
      rw [Matrix.mulVec_smul, hx s hs] }

theorem exists_fixed_sylow_eq_span {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] {Γ : Subgroup (GL ι K)}
    (U : Subgroup ↥Γ) (hU : IsPGroup p ↥U) (e : ι → K)
    (hfix : ∀ v : ι → K,
      (∀ u ∈ U, ((u : GL ι K) : Matrix ι ι K) *ᵥ v = v) → v ∈ Submodule.span K {e})
    (S : Sylow p ↥Γ) :
    ∃ x : ↥Γ, ∀ v : ι → K,
      (∀ s ∈ (S : Subgroup ↥Γ), ((s : GL ι K) : Matrix ι ι K) *ᵥ v = v) ↔
        v ∈ Submodule.span K {((x : GL ι K) : Matrix ι ι K) *ᵥ e} := by
  classical
  let F : Submodule K (ι → K) := fs_fixed p S
  have hcardF : Nat.card ↥F = Nat.card K := by
    change Nat.card
        {v : ι → K // ∀ s ∈ (S : Subgroup ↥Γ),
          ((s : GL ι K) : Matrix ι ι K) *ᵥ v = v} = Nat.card K
    exact card_fixed_sylow_eq_card p U hU e hfix S
  obtain ⟨P, hUP⟩ := hU.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (↥Γ) P S
  have hgS : (S : Subgroup ↥Γ) = MulAut.conj g • (P : Subgroup ↥Γ) := by
    rw [← hg, Sylow.coe_subgroup_smul]
  have hF_le : F ≤ Submodule.span K {(((g : ↥Γ) : GL ι K) : Matrix ι ι K) *ᵥ e} :=
    fun v hv => mem_span_conj_of_fixed U P (S : Subgroup ↥Γ) hUP e hfix g hgS hv
  have hK2 : 1 < Nat.card K := Finite.one_lt_card
  have hF2 : 1 < Nat.card ↥F := hcardF.symm ▸ hK2
  have hnotsub : ¬ Subsingleton ↥F := by
    intro hsub
    have hle1 : Nat.card ↥F ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  have : Nontrivial ↥F := not_subsingleton_iff_nontrivial.mp hnotsub
  obtain ⟨a, b, hab⟩ := Nontrivial.exists_pair_ne (α := ↥F)
  have hb0 : ((a : ι → K) - (b : ι → K)) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hab (Subtype.ext h))
  have hbm : ((a : ι → K) - (b : ι → K)) ∈ F := F.sub_mem a.2 b.2
  have hF_eq : F = Submodule.span K {(((g : ↥Γ) : GL ι K) : Matrix ι ι K) *ᵥ e} :=
    (eq_span_singleton_of_ne_zero_mem hbm hb0 hF_le).1
  refine ⟨g, fun v => ?_⟩
  rw [← hF_eq]
  exact Iff.rfl

end CFSG.LocalAnalysis.UniquenessCase.UC22.KTabA

end
