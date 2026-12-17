module

import CFSG.Walter.Ree.Model.JTHyp
import CFSG.Walter.ReeOrder.WardLocal.Main
import CFSG.RankThree.PartTwo.Sec4.Item417Res7ProofTits
import CFSG.RankThree.PartOne.KE.TitsFiveCentralizer
import CFSG.GH74.GLS.Stage2.Signalizer.Odd87L29GWXa
public import CFSG.Sporadic.Schreier.TitsInv
public import CFSG.Sporadic.Schreier.TitsOuter
import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
import CFSG.RankThree.PartOne.S11c.Sec66TDefs
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.Shared.RankThree.PartOne.KE.TitsFiveCentralizer
import CFSG.Shared.Walter.Ree.Model.JTHyp

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement

section Dihedral


end Dihedral

section Ward


open CFSG.Walter.Ward CFSG.Walter.WardLocal CFSG.Walter.JT

end Ward

section Gamma

open CFSG.LieType.Ree CFSG.LieType.Chevalley CFSG.Blueprint CFSG.Blueprint.Chevalley
open CFSG.ComponentClassification CFSG.RankThree.PartOne.Sec66T


public theorem isSolvable_centralizer_reeGamma {a : ℕ} (ha : 1 ≤ a) (K : Type) [Field K]
    [Finite K] [CharP K ReeTag.G2.prime] (hK : Nat.card K = 3 ^ (2 * a + 1)) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) {x : ReeTag.G2.reeGamma K a}
    (hx : orderOf x = p) :
    Group.IsSolvable (Subgroup.centralizer ({x} : Set (ReeTag.G2.reeGamma K a))) := by
  have : Finite (ModGL ReeTag.G2.tag K) := finite_modGL
  obtain ⟨hJT, hJ3, -⟩ := CFSG.Walter.Ree.Model.small_Ree_jtHyp a ha K hK
  obtain ⟨hW⟩ := CFSG.Walter.Ree.Model.small_Ree_reeTypeHyp a ha K hK
  refine Dickson.SuzukiReeB.isSolvable_of_three_not_dvd_of_sylow_two_small
    (Dickson.SuzukiReeB.not_three_dvd_card_centralizer hW hp hp2 hp3 hx) fun T => ?_
  exact Dickson.SuzukiReeB.sylow_two_centralizer_small hJT (by rw [hJ3]; decide) hp hp2 hx _
    (fun c hc => Subgroup.mem_centralizer_singleton_iff.mp hc) T

end Gamma

open CFSG.Sporadic.Schreier.Tits

section TitsCore

set_option linter.unusedSectionVars false


public theorem isSolvable_centralizer_of_orderOf_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {x : titsD} (hx : x ^ p = 1) (hx1 : x ≠ 1) :
    Group.IsSolvable ↥(Subgroup.centralizer ({x} : Set titsD)) := by
  have := Fact.mk hp
  have hord : orderOf x = p := orderOf_eq_prime hx hx1
  have hdvd : p ∣ Nat.card titsD := by
    rw [← hord]
    exact orderOf_dvd_natCard x
  rcases Dickson.SuzukiReeB.prime_eq_of_dvd_titsD hp hp2 hdvd with rfl | rfl | rfl
  · exact Dickson.SuzukiReeB.isSolvable_centralizer_of_orderOf_three hord
  · exact Dickson.SuzukiReeB.isSolvable_centralizer_of_orderOf_five hord
  · exact Dickson.SuzukiReeB.isSolvable_centralizer_of_orderOf_thirteen hord

theorem titsD_mem_inner_of_pow_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {γ : MulAut titsD}
    (hγ : γ ^ p = 1) : γ ∈ CFSG.ComponentClassification.OuterAutomorphisms.inner titsD := by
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

end TitsCore

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
