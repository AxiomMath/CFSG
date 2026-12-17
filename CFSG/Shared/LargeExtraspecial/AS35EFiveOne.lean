module

public import CFSG.LargeExtraspecial.AS35EResid
import CFSG.LargeExtraspecial.AS35EFiveOne

namespace CFSG.LargeExtraspecial.AS35V
open Subgroup
open CFSG.RankThree.OrthogonalInvolutions
variable {G : Type} [Group G] [Finite G] {S : Setting G}

public theorem isTypeA_of_mem_DbarAsc (hS : S.SixHyp) {σ : S.O} (hσ : σ ∈ S.DbarAsc) :
    IsTypeA S.q (σ : S.Qt ≃ₗ[ZMod 2] S.Qt) 2 := by
  obtain ⟨t, htD, ht, rfl⟩ := hσ
  exact (S.fiveOne_two hS.sixFour hS.weak htD ht).1

end CFSG.LargeExtraspecial.AS35V
