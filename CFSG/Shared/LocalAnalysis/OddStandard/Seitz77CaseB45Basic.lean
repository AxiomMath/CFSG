module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.LocalAnalysis.OddStandard.Seitz77CaseB45Basic

namespace CFSG.OddStandard.Seitz77.CaseB45
open Subgroup
open CFSG.ABGLocalTools
variable {G : Type} [Group G] [Finite G]

public theorem isSylowOf_cs {P K : Subgroup G} (h : IsSylowOf 2 P K) (g : G) :
    IsSylowOf 2 (cs g P) (cs g K) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isSylowOf_iff] at h ⊢
  obtain ⟨hle, hP, hdvd⟩ := h
  refine ⟨cs_mono g hle, hP.map (MulAut.conj g).toMonoidHom, ?_⟩
  have h1 := Subgroup.relIndex_mul_card P K
  have h2 := Subgroup.relIndex_mul_card (cs g P) (cs g K)
  rw [inf_eq_left.mpr hle] at h1
  rw [inf_eq_left.mpr (cs_mono g hle), nat_card_cs, nat_card_cs] at h2
  have h3 : (cs g P).relIndex (cs g K) = P.relIndex K := by
    have hpos : 0 < Nat.card P := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h2, h1]
  rw [h3]
  exact hdvd

end CFSG.OddStandard.Seitz77.CaseB45
