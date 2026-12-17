module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section3.FirstCaseKleinUniformReflection
import Mathlib.Tactic
import CFSG.Mathlib.SetTheory.Cardinal.Finite

namespace CFSG
end CFSG
open CFSG

/-!
# The involution in the cyclic half of the fixed dihedral Sylow subgroup
-/

noncomputable section

namespace CFSG.GorensteinWalter

universe u

public theorem firstCase_S0_involution_eq_t
    {G : Type u} [Group G] [Finite G]
    (c : CentralizerSetup G) {s : G}
    (hsS0 : s ∈ c.S0) (hs : IsInvolution s) : s = c.t := by
  classical
  have hcardS : Nat.card (↥(c.S : Subgroup G)) = 2 * 2 ^ c.m := by
    rcases c.dihedralEquiv with ⟨e⟩
    calc
      Nat.card ↥(c.S : Subgroup G) = Nat.card (DihedralGroup (2 ^ c.m)) :=
        Nat.card_congr e.toEquiv
      _ = 2 * 2 ^ c.m := by
        rw [Nat.card_eq_fintype_card]
        exact DihedralGroup.card
  have hcardS0 : Nat.card ↥c.S0 = 2 ^ c.m := by
    have h1 : Nat.card ↥(c.S : Subgroup G) = 2 * Nat.card ↥c.S0 := c.S_index_two
    rw [hcardS] at h1
    exact (Nat.mul_left_cancel (by norm_num) h1).symm
  have huniq : ∀ x y : ↥c.S0, x ≠ 1 → x ^ 2 = 1 →
      y ≠ 1 → y ^ 2 = 1 → x = y :=
    unique_involution_of_cyclic_two_group c.S0_cyclic c.one_le_m hcardS0
  have htne : (⟨c.t, c.t_mem_S0⟩ : ↥c.S0) ≠ 1 := by
    intro h
    exact c.t_involution.1 (by simpa using congrArg Subtype.val h)
  have hteq : (⟨s, hsS0⟩ : ↥c.S0) = ⟨c.t, c.t_mem_S0⟩ := by
    apply huniq
    · intro h
      exact hs.1 (by simpa using congrArg Subtype.val h)
    · simpa [pow_two] using hs.2
    · exact htne
    · simpa [pow_two] using c.t_involution.2
  exact congrArg Subtype.val hteq

end CFSG.GorensteinWalter
