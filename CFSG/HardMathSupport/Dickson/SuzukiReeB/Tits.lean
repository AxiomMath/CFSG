module

public import CFSG.HardMathSupport.Dickson.SuzukiReeB.Helpers
public import CFSG.RankThree.PartOne.CTP.SeitzExcModels
public import CFSG.RankThree.PartTwo.Sec4.Item417Res7ProofTits
public import CFSG.RankThree.PartOne.KE.TitsFiveCentralizer
public import CFSG.GH74.GLS.Stage2.Signalizer.Odd87L29GWXa
public import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.LayerBridge
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.Shared.RankThree.PartOne.KE.TitsFiveCentralizer

public section

namespace CFSG.HardMathSupport.Dickson.SuzukiReeB

open CFSG.Sporadic.Schreier.Tits

section TitsCore

set_option linter.unusedSectionVars false


private theorem isSolvable_centralizer_of_orderOf_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {x : titsD} (hx : x ^ p = 1) (hx1 : x ≠ 1) :
    Group.IsSolvable ↥(Subgroup.centralizer ({x} : Set titsD)) := by
  have := Fact.mk hp
  have hord : orderOf x = p := orderOf_eq_prime hx hx1
  have hdvd : p ∣ Nat.card titsD := by
    rw [← hord]
    exact orderOf_dvd_natCard x
  rcases prime_eq_of_dvd_titsD hp hp2 hdvd with rfl | rfl | rfl
  · exact isSolvable_centralizer_of_orderOf_three hord
  · exact isSolvable_centralizer_of_orderOf_five hord
  · exact isSolvable_centralizer_of_orderOf_thirteen hord

private theorem perfectInLayer_titsD {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hZ : Subgroup.center titsD = ⊥) {γ : MulAut titsD} (hγ : γ ^ p = 1) (hγ1 : γ ≠ 1) :
    CFSG.HardMathSupport.Solomon.Coordinator.PerfectInLayer γ := by
  have hinner : γ ∈ CFSG.ComponentClassification.OuterAutomorphisms.inner titsD := by
    obtain ⟨hO, -⟩ := AT_Tits_derived_group_Schreier
    obtain ⟨k, hk⟩ := hO (QuotientGroup.mk'
      (CFSG.ComponentClassification.OuterAutomorphisms.inner titsD) γ)
    have h1 : orderOf (QuotientGroup.mk'
        (CFSG.ComponentClassification.OuterAutomorphisms.inner titsD) γ) ∣ p :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hγ, map_one])
    have h2 : orderOf (QuotientGroup.mk'
        (CFSG.ComponentClassification.OuterAutomorphisms.inner titsD) γ) ∣ 2 ^ k :=
      orderOf_dvd_of_pow_eq_one hk
    have hcop : Nat.Coprime p (2 ^ k) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
    have h3 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
    exact (QuotientGroup.eq_one_iff γ).1 (orderOf_eq_one_iff.1 h3)
  have hmem : γ ∈ (MulAut.conj : titsD →* MulAut titsD).range := hinner
  obtain ⟨x, rfl, hx, hx1⟩ :=
    CFSG.HardMathSupport.Dickson.SuzukiReeB.exists_eq_conj_of_mem_range hZ hmem hγ hγ1
  apply CFSG.HardMathSupport.Dickson.SuzukiReeB.perfectInLayer_of_isSolvable
  rw [Solomon.Coordinator.b3Lie_fixSubgroup_conj]
  exact isSolvable_centralizer_of_orderOf_prime hp hp2 hx hx1

end TitsCore

theorem perfectInLayer_tits
    (hv : TauCeti.LieTypeIndex.tits.Valid)
    {S : Type} [Group S] [Finite S] [IsSimpleGroup S] (hnc : ∃ a b : S, a * b ≠ b * a)
    (he : Nonempty (S ≃* (TauCeti.CFSGIndex.lie ⟨.tits, hv⟩).Group))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {β : MulAut S} (hβ : β ^ p = 1) (hβ1 : β ≠ 1) :
    CFSG.HardMathSupport.Solomon.Coordinator.PerfectInLayer β := by
  obtain ⟨e⟩ :=
    titsModelEquiv S 2 1 (CFSG.RankThree.PartOne.CTP.reeTitsModel_tits (S := S) ⟨hv, he⟩)
  have hZ : Subgroup.center titsD = ⊥ := by
    rw [← Subgroup.map_center_eq e,
      CFSG.HardMathSupport.Solomon.Coordinator.b3Lie_center_eq_bot hnc, Subgroup.map_bot]
  apply CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.perfectInLayer_of_congr e β
  apply perfectInLayer_titsD hp hp2 hZ
  · calc MulAut.congr e β ^ p = MulAut.congr e (β ^ p) := (map_pow _ _ _).symm
      _ = 1 := by rw [hβ, map_one]
  · intro h
    apply hβ1
    apply (MulAut.congr e).injective
    rw [h, map_one]

end CFSG.HardMathSupport.Dickson.SuzukiReeB
