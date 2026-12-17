module

public import CFSG.LocalAnalysis.ComponentClassification.AschbacherTightEmbeddingData

public section

namespace CFSG.CGT.PushingUpLit.LIT.Foote

open CFSG.ComponentClassification.AschbacherTightEmbedding

variable {G : Type*} [Group G]

theorem mem_normalizer_of_tight {P L : Subgroup G} (hPL : P ≤ L)
    (ht : TightlyEmbedded (P.subgroupOf L)) {g : G} (hg : g ∈ L)
    (heven : Even (Nat.card ↥(P ⊓ rightConjugate P g))) :
    g ∈ Subgroup.normalizer (P : Set G) := by
  by_contra hng
  have hN : (⟨g, hg⟩ : ↥L) ∉ Subgroup.normalizer ((P.subgroupOf L : Subgroup L) : Set L) := by
    rw [← Subgroup.subgroupOf_normalizer_eq hPL]
    exact fun h => hng h
  have hodd := ht.2 ⟨g, hg⟩ hN
  have heq : P.subgroupOf L ⊓ rightConjugate (P.subgroupOf L) ⟨g, hg⟩ =
      (P ⊓ rightConjugate P g).subgroupOf L := by
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf, mem_rightConjugate_iff]
    rfl
  rw [heq] at hodd
  have hcard : Nat.card ((P ⊓ rightConjugate P g).subgroupOf L) =
      Nat.card ↥(P ⊓ rightConjugate P g) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left.trans hPL)).toEquiv
  rw [hcard] at hodd
  exact (Nat.not_even_iff_odd.2 hodd) heven

end CFSG.CGT.PushingUpLit.LIT.Foote
