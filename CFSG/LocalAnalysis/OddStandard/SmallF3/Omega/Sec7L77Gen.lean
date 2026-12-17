module

public import Mathlib.GroupTheory.Nilpotent
public import CFSG.ThirdParty.QiuzhenCFSG.Glauberman.PGroupQuotientOfPPrimeElements

public section

namespace CFSG.OddStandard.SmallF3.Omega

theorem sec7l77_solvable_of_odd_le {H : Type*} [Group H] [Finite H] (N : Subgroup H) [N.Normal]
    (hN : Group.IsSolvable N) (hodd : ∀ x : H, Odd (orderOf x) → x ∈ N) :
    Group.IsSolvable H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ : IsPGroup 2 (H ⧸ N) :=
    CFSG.Glauberman.isPGroup_quotient_of_pPrime_order_elements_mem N fun x hx =>
      hodd x (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hx))
  have : Group.IsNilpotent (H ⧸ N) := hQ.isNilpotent
  have : Group.IsSolvable (H ⧸ N) := inferInstance
  have := hN
  exact Group.isSolvable_of_subgroup_quotient N

end CFSG.OddStandard.SmallF3.Omega
