module

public import CFSG.Sporadic.J2.Simple

public section

namespace CFSG.Sporadic.J2

open CFSG.Blueprint

theorem isSimpleGroup_J2 : IsSimpleGroup NativeSporadic.J2 :=
  @MulEquiv.isSimpleGroup _ _ _ _ isSimpleGroup_J nativeEquiv

theorem card_J2 : Nat.card NativeSporadic.J2 = 604800 := by
  rw [Nat.card_congr nativeEquiv.toEquiv, card_J]

theorem fam_j2_simplicity :
    Finite NativeSporadic.J2 ∧ Nontrivial NativeSporadic.J2 ∧
    IsSimpleGroup NativeSporadic.J2 :=
  ⟨Nat.finite_of_card_ne_zero (by rw [card_J2]; norm_num), isSimpleGroup_J2.toNontrivial,
    isSimpleGroup_J2⟩

end CFSG.Sporadic.J2

end

namespace CFSG.ComponentClassification.RankTwoClassical
open CFSG.Blueprint
open scoped commutatorElement

public theorem carrier_j2_not_comm :
    ¬ ∀ a b : NativeSporadic.Carrier .J2, a * b = b * a := by
  intro hc
  have hs : IsSimpleGroup (NativeSporadic.Carrier .J2) := CFSG.Sporadic.J2.fam_j2_simplicity.2.2
  have hf : Finite (NativeSporadic.Carrier .J2) := CFSG.Sporadic.J2.fam_j2_simplicity.1
  let _ : CommGroup (NativeSporadic.Carrier .J2) :=
    { (inferInstance : Group (NativeSporadic.Carrier .J2)) with mul_comm := hc }
  have hp := IsSimpleGroup.prime_card (α := NativeSporadic.Carrier .J2)
  have hcard : Nat.card (NativeSporadic.Carrier .J2) = 604800 := CFSG.Sporadic.J2.card_J2
  rw [hcard] at hp
  norm_num at hp

end CFSG.ComponentClassification.RankTwoClassical

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148J

public theorem isSimpleGroup_of_mulEquiv_j2 {V : Type*} [Group V]
    (e : V ≃* CFSG.Blueprint.NativeSporadic.J2) : IsSimpleGroup V := by
  have : IsSimpleGroup CFSG.Blueprint.NativeSporadic.J2 := CFSG.Sporadic.J2.isSimpleGroup_J2
  exact MulEquiv.isSimpleGroup e

end CFSG.RankThree.PartTwo.Sec14.Ronan148J

namespace CFSG.RankThree.PartTwo.Sec13.RonanStep131b

end CFSG.RankThree.PartTwo.Sec13.RonanStep131b

namespace CFSG.ComponentClassification.RankTwoClassical
open Subgroup
open CFSG.Blueprint
open scoped commutatorElement

public theorem isPerfect_carrier_j2 :
    Group.IsPerfect (NativeSporadic.Carrier .J2) := by
  have hs : IsSimpleGroup (NativeSporadic.Carrier .J2) := CFSG.Sporadic.J2.fam_j2_simplicity.2.2
  rw [Group.isPerfect_def]
  rcases hs.eq_bot_or_eq_top_of_normal (commutator (NativeSporadic.Carrier .J2)) with h | h
  · exfalso
    apply carrier_j2_not_comm
    intro a b
    have h1 : ⁅a, b⁆ ∈ commutator (NativeSporadic.Carrier .J2) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot] at h1
    exact commutatorElement_eq_one_iff_mul_comm.1 h1
  · exact h

end CFSG.ComponentClassification.RankTwoClassical
