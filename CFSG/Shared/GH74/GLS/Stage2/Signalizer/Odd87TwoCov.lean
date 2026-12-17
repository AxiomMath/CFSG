module

public import CFSG.GH74.GLS.Stage2.Signalizer.Odd87Open
import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8Gen
import CFSG.GH74.GLS.Stage2.Signalizer.Odd87TwoCov

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S3
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Stage12
open CFSG.GH74.GLS.Stage2.Local
open CFSG.GH74.GLS.Stage2.Signalizer.Odd87
variable {G : Type} [Group G] [Finite G]

public theorem center_odd (hMin : MinIndexL34) (hInv : InvSec) {z : G}
    {k : Kind} {S : Subgroup G} (hctx : Stage2Ctx G z k S) {J : Subgroup G}
    (hq : IsQuasisimple ↥J) (hL : IsL34Quotient ↥J) : Odd (Nat.card ↥(center ↥J)) := by
  by_contra hodd
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heven : 2 ∣ Nat.card ↥(center ↥J) := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
  obtain ⟨d, hd⟩ := exists_prime_orderOf_dvd_card' (G := ↥(center ↥J)) 2 heven
  have hd2 : orderOf (((d : ↥J) : G)) = 2 := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hd]
  have hle : J ≤ centralizer ({((d : ↥J) : G)} : Set G) := by
    intro j hj
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp d.2 ⟨j, hj⟩)
  obtain ⟨hs, hns⟩ := Gen.quasisimple_quot hq
  have hsec : IsSection (↥J ⧸ center ↥J) ↥(centralizer ({((d : ↥J) : G)} : Set G)) :=
    ⟨J.subgroupOf (centralizer ({((d : ↥J) : G)} : Set G)),
      (QuotientGroup.mk' (center ↥J)).comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom,
      (QuotientGroup.mk'_surjective _).comp (Subgroup.subgroupOfEquivOfLe hle).surjective⟩
  have := hs
  exact not_kindFactorAll_l34 hMin k hL (hInv G z k S hctx _ hd2 _ hns hsec)

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S3
