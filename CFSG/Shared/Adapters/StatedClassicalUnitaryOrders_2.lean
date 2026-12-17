module

public import CFSG.Blueprint.Catalog
import CFSG.Adapters.StatedClassicalUnitaryOrders
import CFSG.ClassicalGroups.Unitary.Simple

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame

public theorem u33_isSimpleGroup {N : Type} [Group N] (hN : CFSG.Blueprint.LieModel N .PSU 3 3 1) :
    IsSimpleGroup N ∧ ∃ a b : N, a * b ≠ b * a := by
  have hm := hN.statedClassicalModel_of_ne_zero (n := 3) (by decide)
  have hs : IsSimpleGroup N := (CFSG.ClassicalGroups.Unitary.fam_PSU_simplicity N 3 3 1 hm).2
  refine ⟨hs, ?_⟩
  by_contra hcon
  push Not at hcon
  have : IsMulCommutative N := ⟨⟨fun a b => hcon a b⟩⟩
  have hp : (Nat.card N).Prime := Group.is_simple_iff_prime_card.mp hs
  rw [CFSG.Open.StatedAPI.card_of_statedClassicalModel_psu_three_three hm] at hp
  norm_num at hp

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame
