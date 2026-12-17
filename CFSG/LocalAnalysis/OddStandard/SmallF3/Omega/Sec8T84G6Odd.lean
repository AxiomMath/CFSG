module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec8T84GTab
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec8T84G6Cl
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec4Orders
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Shared.LieType.Simplicity.Classical_2

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem sec8t84g6_simple_of_shape [Finite G] {X : Subgroup G}
    (h : IsOmega5 X ∨ IsOmega6Minus X ∨ IsL29 X ∨ IsL281 X ∨ IsL3Eps3 X) :
    IsSimpleGroup (X ⧸ CFSG.oddCore X) := by
  rcases h with h | h | h | h | h
  · exact simple_oddCore_of_lieModel (by norm_num) h
  · exact simple_oddCore_of_lieModel (by norm_num) h
  · exact simple_oddCore_of_lieModel (by norm_num) h
  · exact simple_oddCore_of_lieModel (by norm_num) h
  · rcases h with h | h
    · exact simple_oddCore_of_lieModel (by norm_num) h
    · exact simple_oddCore_of_lieModel (by norm_num) h

theorem sec8t84g6_center_odd [Finite G] {K : Subgroup G} (hq : IsQuasisimple ↥K)
    (hs : IsSimpleGroup (↥K ⧸ CFSG.oddCore ↥K)) :
    ∀ z ∈ K ⊓ centralizer (K : Set G), Odd (orderOf z) := by
  intro z hz
  have hzcen : (⟨z, hz.1⟩ : ↥K) ∈ center ↥K := by
    rw [mem_center_iff]
    intro g
    exact Subtype.ext (mem_centralizer_iff.mp hz.2 g g.2)
  rw [center_eq_oddCore_of_simple hq hs] at hzcen
  have := AltStdSec.orderOf_odd_of_mem_oddCore hzcen
  rwa [Subgroup.orderOf_mk] at this

theorem sec8t84g6_oddCoreIn {L : Subgroup G} [Finite G] (hq : IsQuasisimple ↥L)
    (hs : IsSimpleGroup (↥L ⧸ CFSG.oddCore ↥L)) {n : G} (hn : n ∈ oddCoreIn L) :
    (∀ l ∈ L, l * n = n * l) ∧ Odd (orderOf n) := by
  rw [oddCoreIn, CFSG.inSubgroup] at hn
  obtain ⟨n', hn', rfl⟩ := Subgroup.mem_map.mp hn
  have hcen : n' ∈ center ↥L := (center_eq_oddCore_of_simple hq hs).ge hn'
  refine ⟨fun l hl => ?_, ?_⟩
  · exact congrArg Subtype.val (mem_center_iff.mp hcen ⟨l, hl⟩)
  · have := AltStdSec.orderOf_odd_of_mem_oddCore hn'
    rwa [← Subgroup.orderOf_coe] at this

theorem sec8t84g6_inv_mem_K0 [Finite G] (hGi : Sec8T84FactGamInner) {L : Subgroup G}
    (hL : IsOm6M L) {s : G} (hs : s * s = 1) (hout : InducesOutsideGStar L 6 (-1) s) {x : G}
    (hxL : x ∈ L) (hxs : x ∈ centralizer ({s} : Set G)) (hx2 : x * x = 1) :
    x ∈ layerCent L s := by
  have hsimple : IsSimpleGroup (↥L ⧸ CFSG.oddCore ↥L) :=
    simple_oddCore_of_lieModel (by norm_num) hL.2
  have hmem : x ∈ layerCent L s ⊔ oddCoreIn L :=
    hGi G L hL s hs hout x ⟨hxL, hxs⟩ (fun y _ => by rw [hx2, one_mul, mul_one])
  have hle : layerCent L s ≤ L := (t5_layerCent_le_inf L s).trans inf_le_left
  have hcent : oddCoreIn L ≤ centralizer (layerCent L s : Set G) := fun n hn => by
    rw [mem_centralizer_iff]
    intro k hk
    exact ((sec8t84g6_oddCoreIn hL.1 hsimple hn).1 k (hle hk))
  have hnorm : oddCoreIn L ≤ normalizer (layerCent L s : Set G) := fun n hn =>
    Subgroup.centralizer_le_normalizer _ (hcent hn)
  rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left (layerCent L s) _ hnorm] at hmem
  obtain ⟨k, hk, n, hn, rfl⟩ := Set.mem_mul.mp hmem
  obtain ⟨hnc, hnodd⟩ := sec8t84g6_oddCoreIn hL.1 hsimple hn
  have hkn : Commute k n := hnc k (hle hk)
  have h1 : (k * n) ^ orderOf n = k * n := pow_odd_of_mul_self hx2 hnodd
  rw [hkn.mul_pow, pow_orderOf_eq_one, mul_one] at h1
  rw [← h1]
  exact Subgroup.pow_mem _ hk _

end CFSG.OddStandard.SmallF3.Omega
