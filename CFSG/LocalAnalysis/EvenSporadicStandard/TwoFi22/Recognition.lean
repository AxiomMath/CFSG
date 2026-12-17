module

public import CFSG.Milestones.CL_LIT_Fischer_three_transposition_theorem
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.EvenSporadicStandard.TwoFi22

open Subgroup CFSG.Blueprint.NativeSporadic
open scoped commutatorElement

variable {G : Type} [Group G]

theorem isSimpleGroup_commutator_of_nonabelian [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) : IsSimpleGroup (commutator G) :=
  MulEquiv.isSimpleGroup
    ((MulEquiv.subgroupCongr (commutator_eq_top_of_nonabelian hnonab)).trans Subgroup.topEquiv)

theorem isSporadic_fi23_of_threeTransposition
    [Finite G] [IsSimpleGroup G] (hnonab : ∃ a b : G, a * b ≠ b * a) {L : Subgroup G}
    (hL : CFSG.Open.IsQuasisimple L) {t : G} (ht : orderOf t = 2)
    (hC : centralizer ({t} : Set G) = L) (hQ : IsSporadic (L ⧸ center L) .Fi22)
    (hprod : ∀ d e : G, IsConj t d → IsConj t e → orderOf (d * e) ∈ ({1, 2, 3} : Set ℕ)) :
    IsSporadic G .Fi23 := by
  have ht1 : t ≠ 1 := fun h => by rw [h, orderOf_one] at ht; exact absurd ht (by norm_num)
  have hrec := CFSG.Milestones.cl_lit_fischer_three_transposition_theorem_recognition G
    {g | IsConj t g} ⟨t, rfl⟩ (fun d hd => y4aTypes_orderOf ht hd)
    (fun d hd e he => hprod d e hd he) (closure_conjClass_eq_top ht1)
    (center_eq_bot_of_nonabelian hnonab) (isSimpleGroup_commutator_of_nonabelian hnonab) t
    (IsConj.refl t)
  obtain ⟨-, h23, -⟩ := hrec
  obtain ⟨e⟩ := hQ
  have hsub : CFSG.Open.IsSubnormal L (centralizer ({t} : Set G)) := by
    rw [hC]
    exact CFSG.Open.IsSubnormal.refl L
  obtain ⟨φ⟩ := h23.2 ⟨L, ⟨hC.ge, hsub, hL⟩, ⟨e⟩⟩
  exact ⟨φ⟩

end CFSG.EvenSporadicStandard.TwoFi22
