module

public import CFSG.Quasithin.Background.C2Defs
import CFSG.Quasithin.Background.F1Models
import CFSG.Quasithin.EmptyFaithful.S14113Stage

namespace CFSG.Quasithin
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem le_pCoreOf_of_oTwoFstarIn_le {H : Subgroup G} (h : oTwoFstarIn H ≤ pCoreOf 2 H) :
    H ≤ pCoreOf 2 H := by
  have hF : CFSG.generalizedFitting (OTwoQuot H) = ⊥ := by
    rw [← imageOTwoQuot_O2Fstar H, map_O2Fstar_eq_oTwoFstarIn]
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨⟨y, hyH⟩, hy, rfl⟩
    have hyQ : y ∈ pCoreOf 2 H := h (Subgroup.mem_subgroupOf.mp hy)
    obtain ⟨z, hz, hzy⟩ := hyQ
    have : z = ⟨y, hyH⟩ := Subtype.ext hzy
    rw [Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff _).mpr (this ▸ hz)
  have hc := CFSG.centralizer_generalizedFitting_le (OTwoQuot H)
  rw [hF] at hc
  intro x hx
  have h1 : (QuotientGroup.mk' (CFSG.Open.pCore 2 ↥H) ⟨x, hx⟩ : OTwoQuot H) ∈
      (⊥ : Subgroup (OTwoQuot H)) := by
    refine hc ?_
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [SetLike.mem_coe, Subgroup.mem_bot] at hz
    rw [hz]
    simp
  rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  exact ⟨_, h1, rfl⟩

end CFSG.Quasithin
