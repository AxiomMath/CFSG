module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.I107Of
public import CFSG.LocalAnalysis.StandardType.ChevTwoMarking
public import CFSG.LocalAnalysis.GLTheoremA.CatA.Rk2Basic
import CFSG.Mathlib.GroupTheory.IsSubnormal

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement


@[expose] def ChevTwoNonabelian : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → IsChevSimple 2 S → ∃ a b : S, a * b ≠ b * a

theorem commutator_eq_top_of_simple_nonab {S : Type} [Group S] [IsSimpleGroup S] {a b : S} (hab : a * b ≠ b * a) :
    commutator S = ⊤ := by
  have : (commutator S).Normal := Subgroup.commutator_normal ⊤ ⊤
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator S) with h | h
  · exfalso
    have hmem : ⁅a, b⁆ ∈ commutator S := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact hab hmem
  · exact h

theorem i107LabelAt_of_nonab (hNA : ChevTwoNonabelian) : I107LabelAt := by
  intro S _ _ hS hchev
  obtain ⟨a, b, hab⟩ := hNA S hS hchev
  have hcen : Subgroup.center S = ⊥ := center_eq_bot_of_noncomm hab
  let e : S ⧸ Subgroup.center S ≃* S :=
    (QuotientGroup.quotientMulEquivOfEq hcen).trans QuotientGroup.quotientBot
  have hq : CFSG.Open.IsQuasisimple S := ⟨commutator_eq_top_of_simple_nonab hab, e.isSimpleGroup⟩
  have hchevQ : IsChevSimple 2 (S ⧸ Subgroup.center S) := FR.Res.chevSimple_of_equiv e hchev
  exact rk2_exists_label (CFSG.StandardType.ChevTwo.ys08_holds S hq hchevQ)

end CFSG.LocalAnalysis.GLTheoremA

end
