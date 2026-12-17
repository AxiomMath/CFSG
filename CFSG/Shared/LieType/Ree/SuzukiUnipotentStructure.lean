module

public import CFSG.LieType.Ree.SuzukiUnipotentStructure
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian

namespace CFSG.ComponentClassification.UnbalancingLocal
open CFSG.Blueprint
open CFSG.LieType.Ree

public theorem suzukiZ0_elementary {m : ℕ} {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    IsElementaryAbelian 2 (suzukiZ0 m K) ∧ Nat.card (suzukiZ0 m K) = 2 ^ (2 * m + 1) := by
  have := Fintype.ofFinite K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K 2 := charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card, hK])
  have hmul : ∀ v w : K, suzukiSElt m K 0 v * suzukiSElt m K 0 w = suzukiSElt m K 0 (v + w) :=
    fun v w => by rw [suzukiSElt_mul hK]; simp
  refine ⟨{ toIsMulCommutative := isMulCommutative_iff.mpr ?_, exponent_dvd_p := ?_ }, ?_⟩
  · intro x y
    obtain ⟨v, hv⟩ := (mem_suzukiZ0_iff hK).mp x.2
    obtain ⟨w, hw⟩ := (mem_suzukiZ0_iff hK).mp y.2
    apply Subtype.ext
    change (x : suzukiGroup m K) * y = y * x
    rw [← hv, ← hw, hmul, hmul, add_comm]
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_
    obtain ⟨v, hv⟩ := (mem_suzukiZ0_iff hK).mp x.2
    apply Subtype.ext
    change (x : suzukiGroup m K) ^ 2 = 1
    rw [← hv, pow_two, hmul, CharTwo.add_self_eq_zero, suzukiSElt_zero_zero hK]
  · rw [← SetLike.coe_sort_coe, coe_suzukiZ0 hK, Nat.card_range_of_injective
      (fun v w h => (suzukiSElt_inj.mp h).2), hK]

end CFSG.ComponentClassification.UnbalancingLocal
