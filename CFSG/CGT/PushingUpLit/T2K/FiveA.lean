module

public import CFSG.CGT.PushingUpLit.Statements
public import CFSG.CGT.PushingUpLit.T2K.FourSevenA
public import CFSG.CGT.PushingUpLit.T2K.FourSix
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.CGT.PushingUpLit.T2K

open CFSG CFSG.RankThree.PartOne CFSG.Open CFSG.Quasithin CFSG.CGT.PushingUpLit.BHS
open scoped commutatorElement

section PGroup

variable {G : Type} [Group G] [Finite G]

theorem isSylowOf_top_of_normalizer_le {M T : Subgroup G}
    (hT : CFSG.ABGLocalTools.IsSylowOf 2 T M) (hN : Subgroup.normalizer (T : Set G) ≤ M) :
    CFSG.ABGLocalTools.IsSylowOf 2 T ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q, hTQ⟩ := hT.isPGroup.exists_le_sylow
  have hTQeq : T = (Q : Subgroup G) := by
    refine eq_of_inf_normalizer_le Q.isPGroup hTQ ?_
    intro x ⟨hxQ, hxN⟩
    have hle : T ≤ (Q : Subgroup G) ⊓ Subgroup.normalizer (T : Set G) :=
      le_inf hTQ (Subgroup.le_normalizer)
    have heq := hT.eq_of_le hle (inf_le_right.trans hN) (Q.isPGroup.to_le inf_le_left)
    have : x ∈ (Q : Subgroup G) ⊓ Subgroup.normalizer (T : Set G) := ⟨hxQ, hxN⟩
    rw [heq] at this
    exact this
  refine (CFSG.ABGLocalTools.isSylowOf_iff).2 ⟨le_top, hT.isPGroup, ?_⟩
  rw [Subgroup.relIndex_top_right, hTQeq]
  exact Q.not_dvd_index

theorem le_of_normalizer_inf_le {N T : Subgroup G} (hT : IsPGroup 2 T)
    (hN : Subgroup.normalizer ((T ⊓ N : Subgroup G) : Set G) ≤ N) : T ≤ N := by
  have := eq_of_inf_normalizer_le hT (inf_le_left : T ⊓ N ≤ T) (fun x ⟨hxT, hxN⟩ => ⟨hxT, hN hxN⟩)
  exact this ▸ inf_le_right

end PGroup

section Natural

end Natural

variable {G : Type} [Group G] [Finite G]

theorem exists_natural_of_inClassX (hE2 : SolomonAlternatingBlockK) {K N : Subgroup G}
    (hG : CFSG.Assembly.KProper CFSG.Assembly.InCatalog G) (hs : IsSimpleGroup G)
    (hc : CFSG.Assembly.IsCharTwoType G)
    (hN : IsMaximalTwoLocal N) (hKN : K ≤ N) (hsub : (K.subgroupOf N).IsSubnormal)
    (hX : InClassX ↥K) (hu : maximalTwoLocalsContaining (K : Set G) = {N})
    (hnoG4 : ¬ CFSG.GH74.SectionalTwoRankLE G 4) :
    ∃ m : ℕ, 2 ≤ m ∧ IsNaturalSLTwoModule ↥K m := by
  obtain ⟨hshort, halt | ⟨m, hm, hnat⟩⟩ := hX
  · exact absurd (hE2 G hG hs hc N K hN hKN hsub ⟨hshort, Or.inl halt⟩ halt hu) hnoG4
  · refine ⟨m, ?_, hnat⟩
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    exact PushingUp.not_isNaturalSLTwoModule_one hshort hnat

theorem T2Hyp.of_inClassX {L M : Subgroup G} {n : ℕ} (h : T2Hyp G L M n)
    (hE2 : SolomonAlternatingBlockK) {K N : Subgroup G} (hN : IsMaximalTwoLocal N)
    (hKN : K ≤ N) (hsub : (K.subgroupOf N).IsSubnormal) (hX : InClassX ↥K)
    (hu : maximalTwoLocalsContaining (K : Set G) = {N})
    (hnoG4 : ¬ CFSG.GH74.SectionalTwoRankLE G 4) : ∃ m : ℕ, T2Hyp G K N m := by
  obtain ⟨m, hm, hnat⟩ := exists_natural_of_inClassX hE2 h.kproper h.simple h.charTwo hN hKN
    hsub hX hu hnoG4
  exact ⟨m, ⟨h.kproper, h.simple, h.charTwo, hX, hN, hKN, hsub, hu, hm, hnat⟩⟩

@[expose] def Print53 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (L M T : Subgroup G) (n : ℕ), T2Hyp G L M n →
    CFSG.ABGLocalTools.IsSylowOf 2 T ⊤ → T ≤ M →
    (∀ N : Subgroup G, IsMaximalTwoLocal N → T ≤ N → N = M) →
    ¬ CFSG.GH74.SectionalTwoRankLE G 4 →
    ∃ N K : Subgroup G, IsMaximalTwoLocal N ∧ N ≠ M ∧
      CFSG.ABGLocalTools.IsSylowOf 2 (T ⊓ N) N ∧ InClassX ↥K ∧
      (K.subgroupOf N).IsSubnormal ∧ maximalTwoLocalsContaining (K : Set G) = {N}

namespace T2Hyp

variable {L M T : Subgroup G} {n : ℕ}

theorem isSylowOf_top (hT : CFSG.ABGLocalTools.IsSylowOf 2 T M)
    (h47 : Subgroup.normalizer (thompsonJ T : Set G) ≤ M) :
    CFSG.ABGLocalTools.IsSylowOf 2 T ⊤ :=
  isSylowOf_top_of_normalizer_le hT ((normalizer_le_normalizer_thompsonJ T).trans h47)

theorem five_three (h : T2Hyp G L M n) (hE1 : FooteNonsolvableSimple)
    (hE2 : SolomonAlternatingBlockK) (hE5 : Aschbacher78One) (h53 : Print53)
    (hT : CFSG.ABGLocalTools.IsSylowOf 2 T M) (hTG : CFSG.ABGLocalTools.IsSylowOf 2 T ⊤)
    (hnG4 : ¬ CFSG.GH74.SectionalTwoRankLE G 4) :
    ∃ N : Subgroup G, IsMaximalTwoLocal N ∧ T ≤ N ∧ N ≠ M := by
  by_contra hcon
  have hall : ∀ N : Subgroup G, IsMaximalTwoLocal N → T ≤ N → N = M := by
    intro N hN hTN
    by_contra hNM
    exact hcon ⟨N, hN, hTN, hNM⟩
  obtain ⟨N, K, hN, hNM, hTN, hX, hsub, hu⟩ := h53 G L M T n h hTG hT.le hall hnG4
  have hKN : K ≤ N := by
    have : N ∈ maximalTwoLocalsContaining (K : Set G) := by rw [hu]; rfl
    exact fun x hx => this.2 hx
  obtain ⟨m, hK⟩ := h.of_inClassX hE2 hN hKN hsub hX hu hnG4
  have hNT : Subgroup.normalizer ((T ⊓ N : Subgroup G) : Set G) ≤ N :=
    hK.four_six hE1 hE5 hTN hnG4
  have hTle : T ≤ N := le_of_normalizer_inf_le hTG.isPGroup hNT
  exact hNM (hall N hN hTle)

end T2Hyp

end CFSG.CGT.PushingUpLit.T2K
