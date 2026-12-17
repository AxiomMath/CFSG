module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
public import CFSG.LocalAnalysis.StandardType.GGClassicalBlockDefs
import CFSG.LocalAnalysis.StandardType.GGClassicalBlockDict
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit

namespace CFSG.StandardType.ClassicalBlocks
open CFSG
open CFSG.StandardType
open CFSG.StandardType.ClassicalPosition
open CFSG.StandardType.ClassicalBlocks
open Matrix

public lemma ggOmW2_eigDimOn_eq_zero_of_b_mul_eq {ι K : Type} [Fintype ι] [DecidableEq ι]
    [Field K] [Finite K] [CharP K 2] {b : GL ι K} (hodd : Odd (orderOf b))
    {e : Matrix ι ι K}
    (he : IsPrimIdemIn (Algebra.adjoin K (Units.val '' ({b} : Set (GL ι K)))) e)
    (h1 : (b : Matrix ι ι K) * e = e) {l : AlgebraicClosure K} (hl : l ≠ 1) :
    eigDimOn (b : Matrix ι ι K) e l = 0 := by
  classical
  have hd := (eigDimOn_one_of_isPrimIdemIn (K := K) hodd he).1 h1
  have hd' : Module.finrank (AlgebraicClosure K)
        ↥(Module.End.eigenspace
          (Matrix.toLin' ((b : Matrix ι ι K).map (algebraMap K (AlgebraicClosure K)))) 1 ⊓
          LinearMap.range (Matrix.toLin' (e.map (algebraMap K (AlgebraicClosure K))))) =
      Module.finrank (AlgebraicClosure K)
        ↥(LinearMap.range (Matrix.toLin' (e.map (algebraMap K (AlgebraicClosure K))))) := by
    unfold eigDimOn at hd
    rw [hd, ggJSf2a_finrank_range_map e]
  have hrange : LinearMap.range (Matrix.toLin' (e.map (algebraMap K (AlgebraicClosure K)))) ≤
      Module.End.eigenspace
        (Matrix.toLin' ((b : Matrix ι ι K).map (algebraMap K (AlgebraicClosure K)))) 1 := by
    have heq : Module.End.eigenspace
          (Matrix.toLin' ((b : Matrix ι ι K).map (algebraMap K (AlgebraicClosure K)))) 1 ⊓
          LinearMap.range (Matrix.toLin' (e.map (algebraMap K (AlgebraicClosure K)))) =
        LinearMap.range (Matrix.toLin' (e.map (algebraMap K (AlgebraicClosure K)))) :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right hd'
    exact heq ▸ inf_le_left
  unfold eigDimOn
  have hbot : Module.End.eigenspace
        (Matrix.toLin' ((b : Matrix ι ι K).map (algebraMap K (AlgebraicClosure K)))) l ⊓
        LinearMap.range (Matrix.toLin' (e.map (algebraMap K (AlgebraicClosure K)))) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨hvE, hvR⟩ := hv
    have hv1 : v ∈ Module.End.eigenspace
        (Matrix.toLin' ((b : Matrix ι ι K).map (algebraMap K (AlgebraicClosure K)))) 1 :=
      hrange hvR
    rw [Module.End.mem_eigenspace_iff] at hv1
    have hvE' : Matrix.toLin' ((b : Matrix ι ι K).map (algebraMap K (AlgebraicClosure K))) v =
        l • v := Module.End.mem_eigenspace_iff.mp hvE
    have h0 : (l - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← hvE', hv1, one_smul, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h) hl
    · exact h
  rw [hbot, finrank_bot]

end CFSG.StandardType.ClassicalBlocks
