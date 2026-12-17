module

public import CFSG.Quasithin.Background.G8Nine

public section

namespace CFSG.Quasithin

open CFSG.Open

section Finite

variable {H : Type*} [Group H] [Finite H]

theorem oTwoUpper_eq_of_layer_le (hO2 : CFSG.pCore 2 H = ⊥) {X : Subgroup H}
    (hXF : X ≤ CFSG.generalizedFitting H) (hEX : CFSG.layer H ≤ X) : oTwoUpper X = X := by
  refine le_antisymm (oTwoUpper_le X) fun x hx => ?_
  have hx' : x ∈ (↑(CFSG.fittingSubgroup H ⊔ CFSG.layer H) : Set H) := hXF hx
  rw [Subgroup.normal_mul] at hx'
  obtain ⟨f, hf, e, he, rfl⟩ := Set.mem_mul.mp hx'
  have hfX : f ∈ X := by
    have := X.mul_mem hx (X.inv_mem (hEX he))
    simpa using this
  have hodd : Odd (orderOf f) :=
    (CGT.PushingUpLit.ThmOne.odd_card_fittingSubgroup_of_pCore_two_eq_bot hO2).of_dvd_nat (Subgroup.orderOf_dvd_natCard _ hf)
  have h1 : f ∈ oTwoUpper X := mem_oTwoUpper_of_odd hfX hodd
  have hperf : Group.IsPerfect (CFSG.layer H) := by
    rw [CFSG.layer_eq_componentClassification]
    exact CFSG.ComponentClassification.Layer.perfect H
  have h2 : e ∈ oTwoUpper X := B1Red.perfect_le_oTwoUpper' hEX hperf he
  exact (oTwoUpper X).mul_mem h1 h2

theorem a44_abstract (hO2 : CFSG.pCore 2 H = ⊥) {X : Subgroup H}
    (h : IsTheta H X ∨ (IsSubnormal X (CFSG.generalizedFitting H) ∧
      lambdaSubgroup (Subgroup.centralizer (X : Set H) ⊓ CFSG.generalizedFitting H) ≤ X)) :
    IsSubnormal X ⊤ ∧ oTwoUpper X = X ∧
      ∀ U : Subgroup H, IsPGroup 2 U → U ≤ Subgroup.normalizer (X : Set H) →
        U ⊓ Subgroup.centralizer (X : Set H) = ⊥ := by
  rcases h with hθ | ⟨hsub, hΛ⟩
  · have hnormal := hθ.normal
    refine ⟨A3.subnormal_of_normal le_top (hnormal.subgroupOf ⊤),
      oTwoUpper_eq_of_layer_le hO2 hθ.le_generalizedFitting hθ.layer_le, fun U hU _ => ?_⟩
    exact g8_9_two hO2 hθ hU
  · refine ⟨isSubnormal_top_of_isSubnormal_generalizedFitting hsub,
      oTwoUpper_eq_of_layer_le hO2 (IsSubnormal.le hsub) (layer_le_of_lambda_le hΛ hsub),
      fun U hU hUX => ?_⟩
    exact g8_9_one hO2 hΛ hsub hU hUX

end Finite

end CFSG.Quasithin
