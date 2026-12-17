module

public import CFSG.LocalAnalysis.GL83PartI.I713.Basic
public import CFSG.Open.StatedDefs
import CFSG.LocalAnalysis.SectionRank.SQT
import CFSG.LocalAnalysis.ComponentInitial.SymplecticPerfectCoverOuterPrime
import CFSG.CharacterTheory.Semidihedral.DihedralQuaternion
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace GL83.I713

open CFSG.Open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
  (perfect_symplectic_central_quotient_outer_prime_control)
open scoped commutatorElement

theorem outClauseFor_classical_PSp {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnonab : ∃ a b : S, a * b ≠ b * a) {n p f : ℕ}
    (h : CFSG.Open.StatedClassicalModel S .PSp n p f) : OutClauseFor S := by
  obtain ⟨⟨hp, hf, hn, -⟩, K, _, -, hK, ⟨e⟩⟩ := h
  have : Group.IsPerfect S := CFSG.Sporadic.Fi24I301Cover.isPerfect_of_isSimpleGroup hnonab
  have hJ : Nonempty (S ⧸ Subgroup.center S ≃* StatedProj (StatedSp n K)) :=
    ⟨((QuotientGroup.quotientMulEquivOfEq (CFSG.GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hnonab)).trans
      QuotientGroup.quotientBot).trans e⟩
  have hctl := perfect_symplectic_central_quotient_outer_prime_control hp hf hn hK S hJ
  intro q hq hq2 _
  have hq1 : CFSG.pRank q (Outer S) ≤ 1 := hctl.2.1 q hq hq2
  rwa [CFSG.SectionRank.pRank_eq_open_pRank_top q (Outer S)] at hq1

end GL83.I713
