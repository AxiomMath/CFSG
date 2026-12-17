module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9.R920OddThree
public import CFSG.GroupTheory.PGroup.LtInfNormalizer
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9

open CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.RankThreeUC (uniqueSet)

variable {G : Type} [Group G] [Finite G]

namespace SliceCore

variable {D : Data G} {L D₃ Y H : Subgroup G}

theorem exists_sylow_le_M (S : SliceCore D L D₃ Y H) {E : Subgroup G} (hEX : E ≤ Opp 3 Y)
    (hE3 : IsPGroup 3 ↥E) (hEU : E ∈ uniqueSet D.M) :
    ∃ P : Subgroup G, CFSG.ABGLocalTools.IsSylowOf 3 P H ∧ E ≤ P ∧ P ≤ D.M := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P, hP, hEP⟩ :=
    PartTwo.sylowOf_ge (hEX.trans ((F09.opp_le_self 3 Y).trans S.Y_le_H)) hE3
  exact ⟨P, hP, hEP, Section8.k891hrank_le_of_mem_uniqueSet_of_isPGroup D.maxLocal hEU hEP hP.isPGroup⟩

theorem map_conj_L_ne (S : SliceCore D L D₃ Y H) {E P : Subgroup G} (hEX : E ≤ Opp 3 Y)
    (hE3 : Nat.card E = 3) (hP : IsPGroup 3 ↥P) {h : G} (hEP : E ≤ P)
    (hhP : E.map (MulAut.conj h).toMonoidHom ≤ P)
    (hne : E.map (MulAut.conj h).toMonoidHom ≠ E) : L.map (MulAut.conj h).toMonoidHom ≠ L := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro hL
  apply hne
  have hEL : E ≤ L := hEX.trans S.opp_le_L
  have hE'L : E.map (MulAut.conj h).toMonoidHom ≤ L := hL ▸ Subgroup.map_mono hEL
  have hE'3 : Nat.card (E.map (MulAut.conj h).toMonoidHom) = 3 := by
    rw [Subgroup.card_map_of_injective (MulAut.conj h).injective, hE3]
  have hPL : IsPGroup 3 ↥(P ⊓ L) := hP.to_inf_left
  have hC : IsPGroup 3 ↥((P ⊓ L).subgroupOf L) := hPL.comap_subtype
  obtain ⟨T, hT⟩ := hC.exists_le_sylow
  have hE₁ : E.subgroupOf L ≤ (T : Subgroup ↥L) := fun x hx =>
    hT (Subgroup.mem_subgroupOf.2 ⟨hEP hx, hEL hx⟩)
  have hE₂ : (E.map (MulAut.conj h).toMonoidHom).subgroupOf L ≤ (T : Subgroup ↥L) := fun x hx =>
    hT (Subgroup.mem_subgroupOf.2 ⟨hhP hx, hE'L hx⟩)
  have h1 := eq_of_card_eq_of_le_cyclic (S.isCyclic_sylow_three_L T) hE₂ hE₁ (by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hE'L).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEL).toEquiv, hE'3, hE3])
  rw [Subgroup.subgroupOf_inj, inf_of_le_left hE'L, inf_of_le_left hEL] at h1
  exact h1

end SliceCore

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9
