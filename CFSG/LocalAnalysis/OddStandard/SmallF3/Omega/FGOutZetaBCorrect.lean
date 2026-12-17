module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.FGOutZetaBDefs
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open CFSG.ClassicalInvolution

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  {Q : QuadraticForm (ZMod 3) V}

private lemma zetaBCorrect_card_sqclass :
    Nat.card (Multiplicative (TauCeti.SquareClassGroup (ZMod 3))) = 2 := by
  rw [Nat.card_eq_two_iff' 1]
  refine ⟨Multiplicative.ofAdd (TauCeti.squareClass (-1 : (ZMod 3)ˣ)), ?_, fun y hy => ?_⟩
  · intro h
    exact sqNegOne_ne_zero
      (by simpa using congrArg Multiplicative.toAdd h)
  · rcases sqClass_zmod3_eq_zero_or_sqNegOne (Multiplicative.toAdd y) with h | h
    · exact absurd (by simpa using congrArg Multiplicative.ofAdd h : y = 1) hy
    · simpa using congrArg Multiplicative.ofAdd h

private lemma zetaBCorrect_inv_mul_mem (hQ : Q.Nondegenerate) {o g : OGroup Q}
    (ho1 : (detSpinorNorm hQ o).1 = 1) (ho2 : (detSpinorNorm hQ o).2 ≠ 1)
    (hg1 : (detSpinorNorm hQ g).1 = 1) (hg2 : (detSpinorNorm hQ g).2 ≠ 1) :
    o⁻¹ * g ∈ omegaGroup hQ := by
  rw [mem_omegaGroup_iff]
  have hcomp : detSpinorNorm hQ (o⁻¹ * g) =
      (detSpinorNorm hQ o)⁻¹ * detSpinorNorm hQ g := by
    rw [map_mul, map_inv]
  rw [hcomp]
  have heq2 : (detSpinorNorm hQ o).2 = (detSpinorNorm hQ g).2 :=
    eq_of_ne_one_of_card_two zetaBCorrect_card_sqclass ho2 hg2
  apply Prod.ext
  · simp [ho1, hg1]
  · simp [heq2]

theorem zetaCorrect_holds : ZetaCorrect := by
  intro G _ _ L V _ _ _ Q hQ φ hφ w o hcover ho1 ho2 g hg1 hg2
  obtain ⟨ω, hω⟩ := hφ ⟨o⁻¹ * g, zetaBCorrect_inv_mul_mem hQ ho1 ho2 hg1 hg2⟩
  refine ⟨ω, fun l l' hl => ?_⟩
  have hwl'' : (l' : G) = w * ((ω * l * ω⁻¹ : ↥L) : G) * w⁻¹ := by
    rw [hl]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have hcov := hcover.2 (ω * l * ω⁻¹) l' hwl''
  rw [simAct_orthToSim] at hcov
  rw [hcov]
  have hωval : ((φ ω : omegaGroup hQ) : OGroup Q) = o⁻¹ * g := congrArg Subtype.val hω
  have hphi : ((φ (ω * l * ω⁻¹) : omegaGroup hQ) : OGroup Q) =
      (o⁻¹ * g) * ((φ l : omegaGroup hQ) : OGroup Q) * (o⁻¹ * g)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [hωval]
  rw [hphi]
  group

end CFSG.OddStandard.SmallF3.Omega
