module

public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section1.Basic
public import Mathlib.Order.CompletePartialOrder
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section3.lemma_3

namespace CFSG.BenderSuzuki.PFchapter2
open CFSG
open PFchapter1section1
open PFAppendixIII
open PFchapter1section3
open scoped Pointwise

public theorem chapter2_claim16_not_stronglyReal_of_mem_peterfalviV_order_three
    {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω] [Finite Ω]
    (H D Q K V W Q0 S Q1 : Subgroup G) (t s x : G)
    (hsec : ((_root_.CFSG.BenderSuzuki.PFchapter1section1.HypothesisA G Ω H D Q t ∧
      K ≤ D ∧
      (∀ x : G, x ∈ K ↔ x ∈ D ∧ rightConjugateElem x t = x⁻¹) ∧
      V = peterfalviV D t ∧ W ≤ V ∧
      W = peterfalviW V (K : Set G) ∧ Q0 ≤ Q ∧
      (∀ x : G, x ∈ Q0 ↔ x = 1 ∨ (x ∈ H ∧ IsInvolution x)) ∧
      S ≤ Q ∧ Q1 ≤ Q ∧
      (∃ P : Sylow 2 Q, S = (P : Subgroup Q).map Q.subtype) ∧
      Odd (Nat.card Q1) ∧ Disjoint S Q1 ∧
      (∀ s : G, s ∈ S → ∀ q1 : G, q1 ∈ Q1 → s * q1 = q1 * s) ∧
      S ⊔ Q1 = Q) ∧
      s ∈ H ∧ IsInvolution s ∧
      ∃ r : G, r ∈ Q ∧ t * s * t = r⁻¹ * t * r))
    (hxV : x ∈ V) (hxne : x ≠ 1) (hx3 : x ^ 3 = 1) :
    ¬ IsStronglyReal x := by
  intro hxstrong
  have hx2 : x ^ 2 ≠ 1 := by
    intro hx2
    have hdvd2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
    have hdvd3 : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one hx3
    have hdvd1 : orderOf x ∣ 1 := by
      simpa using Nat.dvd_gcd hdvd2 hdvd3
    exact hxne (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1))
  have hodd := (lemma_3 H D Q K V W Q0 S Q1 t s hsec x hxstrong hx2).2
  have htC : t ∈ Subgroup.centralizer ({x} : Set G) := by
    have hxCt : x ∈ Subgroup.centralizer ({t} : Set G) := by
      rw [hsec.1.2.2.2.1] at hxV
      exact hxV.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (Subgroup.mem_centralizer_singleton_iff.mp hxCt).symm
  let tC : Subgroup.centralizer ({x} : Set G) := ⟨t, htC⟩
  have htC_order : orderOf tC = 2 := by
    have ht_order : orderOf t = 2 :=
      orderOf_eq_prime hsec.1.1.A1.involution_t.sq_eq_one
        hsec.1.1.A1.involution_t.ne_one
    simpa [tC] using (Subgroup.orderOf_coe tC).symm.trans ht_order
  have htwo_dvd : 2 ∣ Nat.card (Subgroup.centralizer ({x} : Set G)) := by
    rw [← htC_order]
    exact orderOf_dvd_natCard tC
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr htwo_dvd)

end CFSG.BenderSuzuki.PFchapter2
