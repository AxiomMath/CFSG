module

public import CFSG.GH74.GLS.Basic
import CFSG.FeitThompson.OddOrderTheorem

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87

public theorem l31_solvable_pPrimePCore (X : Type*) [Group X] [Finite X] :
    Group.IsSolvable ↥(pPrimePCore 2 X) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Subgroup X := pPrimePCore 2 X
  let N : Subgroup X := pPrimeCore 2 X
  let g : ↥P →* ↥(pCore 2 (X ⧸ N)) :=
    ((QuotientGroup.mk' N).comp P.subtype).codRestrict (pCore 2 (X ⧸ N)) fun x => x.2
  have hNP : N ≤ P := by
    intro n hn
    show QuotientGroup.mk' N n ∈ pCore 2 (X ⧸ N)
    have h : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [h]
    exact one_mem _
  have hNsol : Group.IsSolvable ↥(N.subgroupOf P) := by
    have hcard : Nat.card ↥(N.subgroupOf P) = Nat.card ↥N :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNP).toEquiv
    exact CFSG.FeitThompson.isSolvable_of_odd_natCard _ (by
      rw [hcard]
      exact Nat.coprime_two_left.mp pPrimeCore_coprime_card)
  have hQsol : Group.IsSolvable ↥(pCore 2 (X ⧸ N)) := by
    have := (pCore_isPGroup (p := 2) (G := X ⧸ N)).isNilpotent
    infer_instance
  refine Group.isSolvable_of_ker_le_range (N.subgroupOf P).subtype g ?_
  intro x hx
  have h1 : QuotientGroup.mk' N (x : X) = 1 := congrArg Subtype.val ((MonoidHom.mem_ker).mp hx)
  exact ⟨⟨x, (QuotientGroup.eq_one_iff (x : X)).mp h1⟩, rfl⟩

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87
