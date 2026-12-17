module

public import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace CFSG.RankThree.PartTwo.Sec15.LiebeckY4.Gen

public theorem _root_.CFSG.ComponentClassification.CatalogueSchreierAlternating.DegreeSix.card_alternating_six : Nat.card (alternatingGroup (Fin 6)) = 360 := by
  rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
  rfl

end CFSG.RankThree.PartTwo.Sec15.LiebeckY4.Gen

namespace CFSG.Quasithin.Vol2.Ch10.SecA

public theorem card_alt (n : ℕ) (hn : 2 ≤ n) :
    Nat.card ↥(alternatingGroup (Fin n)) = n.factorial / 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]

end CFSG.Quasithin.Vol2.Ch10.SecA

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

public lemma alt_six_nonabelian : ∃ a b : alternatingGroup (Fin 6), a * b ≠ b * a := by
  refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩, ?_⟩
  intro h
  have h' := congrArg Subtype.val h
  revert h'
  decide

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

namespace CFSG.RankThree.PartTwo.Sec15.Y4Core

public theorem alternatingGroup_five_nonabelian :
    ∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a := by
  refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    fun h => ?_⟩
  have := congrArg Subtype.val h
  revert this
  decide

end CFSG.RankThree.PartTwo.Sec15.Y4Core

namespace CFSG

public theorem center_eq_bot_of_mulEquiv_alt {X : Type*} [Group X] {N : ℕ} (hN : 4 ≤ N)
    (e : X ≃* alternatingGroup (Fin N)) : Subgroup.center X = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro z hz
  have hc : e z ∈ Subgroup.center (alternatingGroup (Fin N)) := by
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro y
    have := hz (e.symm y)
    simpa using congrArg e this
  rw [alternatingGroup.center_eq_bot (by simpa using hN), Subgroup.mem_bot] at hc
  exact e.injective (by simpa using hc)

end CFSG

namespace CFSG.OddStandard.Seitz77.A5SylowAux

public theorem mul_self_eq_one_of_pow_four :
    ∀ g : alternatingGroup (Fin 5), g ^ 4 = 1 → g * g = 1 := by
  decide +kernel

end CFSG.OddStandard.Seitz77.A5SylowAux

namespace CFSG

public theorem card_altGroup {m : ℕ} (hm : 2 ≤ m) : Nat.card (alternatingGroup (Fin m)) = m.factorial / 2 := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]

end CFSG

namespace CFSG

open Equiv in
public theorem swap_mul_swap_even {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) :
    swap a b * swap b c ∈ alternatingGroup (Fin n) := by
  rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hab, Perm.sign_swap hbc]
  decide

end CFSG

namespace CFSG.Quasithin.H13.U3
open Equiv
open Subgroup

public theorem swap_mul_swap_mem {a b c d : Fin 6} (hab : a ≠ b) (hcd : c ≠ d) :
    swap a b * swap c d ∈ alternatingGroup (Fin 6) := by
  rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hab, Perm.sign_swap hcd]
  decide

end CFSG.Quasithin.H13.U3
