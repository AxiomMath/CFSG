module

public import CFSG.ClassicalInvolution.AschTight.Sec19Targets2
import CFSG.ClassicalInvolution.Asc77.AscE184Quot
import CFSG.ClassicalInvolution.AschTight.Sec6GenAPI
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG.ClassicalInvolution.A7T22.Hyp22Core
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Disconnected.AschTight
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

public theorem not_mem_of_orderOf_four (hΩ : HypOmegaGen Ω) {L L' : Subgroup G} (hL : L ∈ Ω)
    (hL' : L' ∈ Ω) (hne : L' ≠ L) {u : G} (hu4 : orderOf u = 4) (huL : u ∈ L) (huL' : u ∈ L') :
    False :=
  hne (Sec6Gen.eq_of_le_of_le hΩ hL hL' (isPGroup_zpowers_of_orderOf_four hu4)
    (by rw [Nat.card_zpowers, hu4]) (Subgroup.zpowers_le.mpr huL)
    (Subgroup.zpowers_le.mpr huL')).symm

end CFSG.ClassicalInvolution.A7T22.Hyp22Core

namespace CFSG.ClassicalInvolution.Asc77.T3CII
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Disconnected.AschTight
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)} {N : Subgroup G} [N.Normal]

public theorem exists_conj_of_map_eq_gen (hΩ : HypOmegaGen Ω) (hN : Odd (Nat.card N))
    {K L : Subgroup G} (hK : K ∈ Ω) (hL : L ∈ Ω)
    (h : K.map (QuotientGroup.mk' N) = L.map (QuotientGroup.mk' N)) :
    ∃ n ∈ N, L = conjSub n K := by
  exact E187C.exists_conj_of_map_eq_of (fun hK => Sec6Gen.exists_uniqueInvolution hΩ hK)
    hΩ.conjInvariant (fun hQ => Sec6Gen.eight_le_of_mem_RSet hΩ hQ)
    (fun hK hJ hKJ hzK hzJ => Sec6Gen.comm_le_oddCore_of_twin hΩ hK hJ hKJ hzK hzJ)
    (fun hK hz => Sec6Gen.center_two hΩ hK hz) hN hK hL h

end CFSG.ClassicalInvolution.Asc77.T3CII

namespace CFSG.ClassicalInvolution.Asc77.T3CII
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Disconnected.AschTight
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)} {N : Subgroup G} [N.Normal]

public theorem eq_one_or_eq_of_map_eq_of_twin_gen (hΩ : HypOmegaGen Ω) (hN : Odd (Nat.card N))
    {K J : Subgroup G} (hK : K ∈ Ω) (hJ : J ∈ Ω) (hKJ : K ≠ J) {z : G}
    (hzK : IsUniqueInvolution K z) (hzJ : IsUniqueInvolution J z) {x k : G} (hx : x ∈ J)
    (hk : k ∈ K) (hk2 : IsPGroup 2 (Subgroup.zpowers k))
    (hxk : QuotientGroup.mk' N x = QuotientGroup.mk' N k) : k = 1 ∨ k = z := by
  exact E187C.eq_one_or_eq_of_map_eq_of_twin_of
    (fun hK hJ hKJ hzK hzJ => Sec6Gen.comm_le_oddCore_of_twin hΩ hK hJ hKJ hzK hzJ)
    (fun hK hz => Sec6Gen.center_two hΩ hK hz) hN hK hJ hKJ hzK hzJ hx hk hk2 hxk

end CFSG.ClassicalInvolution.Asc77.T3CII
