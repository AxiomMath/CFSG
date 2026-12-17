module

public import CFSG.LocalAnalysis.UniquenessCase.UC22P218s
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Facts13
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section21.ProofsFifteenTorus
import CFSG.LocalAnalysis.UniquenessCase.UC6S846g
import CFSG.LocalAnalysis.UniquenessCase.UC22P22rs
import CFSG.Shared.Open.Defs_8

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC Subgroup
open CFSG.ABGLocalTools (IsSylowOf)
open CFSG.RankThree.PartOne (IsStronglyPEmbedded)

variable {G : Type} [Group G] [Finite G]

theorem uc22s218n_not_stronglyEmbedded (D : Data G) (Ch : Choice2011 G) (h211 : S21_1 D Ch)
    (hH : H1930 D) (c : Ctx21 D Ch) {L : Subgroup G} (hLM : L ≤ D.M)
    (hML : D.M ≤ normalizer (L : Set G)) {n s r : ℕ} (hX : IsSp4 (Bar2 L) n) (hs : Odd s)
    (hsn : s ∣ n) (hr : r.Prime) (hr2 : r ≠ 2) (hrs : r ∣ 2 ^ s - 1) :
    ¬ IsStronglyPEmbedded r D.M := by
  intro hsp
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨y, hyL, hy, hyT⟩ := uc22p218c_exists_orderOf_eq_mem_normalizer_sp4 D.sylowM.isPGroup
    (D.sylowM.le.trans hML) (D.sylowM.inf_of_le_normalizer hLM hML) hX hs hsn hrs
  have hyp : IsPGroup r (zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
  have hy1 : zpowers y ≠ ⊥ := by
    intro h
    rw [zpowers_eq_bot.1 h, orderOf_one] at hy
    exact hr.one_lt.ne hy
  exact uc22p218s_false_of_le_normalizer D Ch h211 hH c hr hr2 hy
    (uc22p22r_mem_uniqueSet_of_sp D hr hsp ((zpowers_le.2 hyL).trans hLM) hyp hy1) hyT

theorem uc22s218n_normal (D : Data G) (Ch : Choice2011 G) (hSg : UC6S846.SigmaStd D)
    (h211 : S21_1 D Ch) (hH : H1930 D) (c : Ctx21 D Ch) {L : Subgroup G} (hL : L ∈ calC D.M)
    {n : ℕ} (hX : IsSp4 (Bar2 L) n) (hn : ¬ IsPowTwo n) : (L.subgroupOf D.M).Normal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hLM : L ≤ D.M := hL.1.le
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hLM]
  by_contra hML
  obtain ⟨s, hs, hs1, hsn⟩ := PartTwo.s13_exists_odd_divisor hn
  have hs3 : 3 ≤ s := by
    obtain ⟨k, rfl⟩ := hs
    omega
  have h8 : 8 ≤ 2 ^ s :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs3
  obtain ⟨r, hr, hrs⟩ := Nat.exists_prime_and_dvd (show 2 ^ s - 1 ≠ 1 by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := uc22p218c_ne_two_of_dvd (by omega) hrs
  have hrn : r ∣ 2 ^ n - 1 := hrs.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hsn)
  have hZ : ¬ r ∣ Nat.card (center (Bar2 L)) := by
    rw [uc22p218d_center_eq_bot_sp4 hX, Subgroup.card_bot]
    exact hr.not_dvd_one
  obtain ⟨E, hEL, hEel, hEc⟩ := CFSG.SectionRank.exists_pRank hr.one_lt L
  rw [uc22p218c_pRank_eq_two_of_bar2 hX hr hrn] at hEc
  have h4 : 4 ≤ CFSG.Open.pRank r D.M := by
    have := UC6S846.calCRankTwice D.M L hL hML r hr hr2 hZ E hEL hEel 2 hEc
    omega
  have hsp : IsStronglyPEmbedded r D.M :=
    UC6S846.sp_of_mem_sig hSg (UC6S846.not_solvable_of_mem_calC hL) (hSg.four_mem r hr hr2 h4)
  have hT₁ : IsPGroup 2 (D.T ⊓ normalizer (L : Set G) : Subgroup G) :=
    D.sylowM.isPGroup.to_le inf_le_left
  have hTL : IsSylowOf 2 ((D.T ⊓ normalizer (L : Set G) : Subgroup G) ⊓ L) L := by
    rw [inf_assoc, inf_eq_right.2 (le_normalizer : L ≤ normalizer (L : Set G))]
    exact ABGLocalTools.IsSylowOf.inf_of_isSubnormal D.sylowM hL.1
  obtain ⟨y, hyL, hy, hyN⟩ :=
    uc22p218c_exists_orderOf_eq_mem_normalizer_sp4 hT₁ inf_le_right hTL hX hs hsn hrs
  obtain ⟨x, hxcl, hx, hxN⟩ := exists_mem_conjClosure_orderOf_mem_normalizer D.sylowM hL hr hr2
    hZ ⟨y, hyL, hy, zpowers_le.1 hyN⟩
  have hclM : conjClosure D.M L ≤ D.M := by
    refine iSup₂_le fun K hK => ?_
    obtain ⟨g, hg, rfl⟩ := hK
    rintro _ ⟨z, hz, rfl⟩
    simpa [MulAut.conj_apply] using D.M.mul_mem (D.M.mul_mem hg (hLM hz)) (D.M.inv_mem hg)
  have hxp : IsPGroup r (zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  have hx1 : zpowers x ≠ ⊥ := by
    intro h
    rw [zpowers_eq_bot.1 h, orderOf_one] at hx
    exact hr.one_lt.ne hx
  exact uc22p218s_false_of_le_normalizer D Ch h211 hH c hr hr2 hx
    (uc22p22r_mem_uniqueSet_of_sp D hr hsp ((zpowers_le.2 hxcl).trans hclM) hxp hx1)
    (zpowers_le.2 hxN)

end CFSG.LocalAnalysis.UniquenessCase.UC22
