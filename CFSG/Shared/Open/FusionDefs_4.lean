module

public import CFSG.Open.FusionDefs
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.SE.Basic

namespace CFSG.ShultStronglyClosedTI
open CFSG.Open
open CFSG.BenderSuzuki
open CFSG.BenderSuzuki.PFAppendixIII
open CFSG.BenderSuzuki.PFchapter1section1
variable {G : Type*} [Group G] [Finite G]

public theorem native_strong_embedding_of_order_conditions {M : Subgroup G}
    (h : fusionStronglyEmbedded M) : IsStronglyEmbedded M := by
  refine ⟨h.1, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := M) 2
      (even_iff_two_dvd.mp h.2.1)
    have hxorder : orderOf (x : G) = 2 := (Subgroup.orderOf_coe x).trans hx
    have hxI := orderOf_eq_prime_iff.mp hxorder
    exact ⟨x, x.property, hxI.2, hxI.1⟩
  · intro g hg x hxM hxconj hxI
    let I : Subgroup G := M ⊓ rightConjugate M g
    have hodd : Odd (Nat.card I) := by
      simpa only [I, rightConjugate, Subgroup.conjBy] using h.2.2 g hg
    let xI : I := ⟨x, hxM, hxconj⟩
    have hxorder : orderOf xI = 2 := by
      rw [← Subgroup.orderOf_coe]
      exact orderOf_eq_prime_iff.mpr ⟨hxI.2, hxI.1⟩
    have hdiv : 2 ∣ Nat.card I := hxorder ▸ orderOf_dvd_natCard xI
    have hbad := hodd.of_dvd_nat hdiv
    norm_num at hbad

end CFSG.ShultStronglyClosedTI

namespace CFSG.ShultStronglyClosedTI
open CFSG.Open
open CFSG.BenderSuzuki
open CFSG.BenderSuzuki.PFchapter1section1

public theorem order_strong_embedding_of_native {Y : Type*} [Group Y] [Finite Y]
    {M : Subgroup Y} (hM : IsStronglyEmbedded M) : fusionStronglyEmbedded M := by
  refine ⟨hM.ne_top, hM.card_even, ?_⟩
  intro g hg
  let I : Subgroup Y := M ⊓ M.map (MulAut.conj g⁻¹).toMonoidHom
  apply Nat.not_even_iff_odd.mp
  intro heven
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := I) 2 (even_iff_two_dvd.mp heven)
  have hxorder : orderOf (x : Y) = 2 := (Subgroup.orderOf_coe x).trans hx
  have hxI := orderOf_eq_prime_iff.mp hxorder
  have hxconj : (x : Y) ∈ rightConjugate M g := x.property.2
  exact hg (hM.mem_of_involution_mem_rightConjugate x.property.1 hxconj ⟨hxI.2, hxI.1⟩)

end CFSG.ShultStronglyClosedTI
