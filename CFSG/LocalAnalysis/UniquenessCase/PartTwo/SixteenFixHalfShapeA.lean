module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section18.EighteenThirteen
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenT7Proof
import CFSG.Mathlib.Data.Nat.Prime.Defs
import CFSG.Shared.LocalAnalysis.UniquenessCase.PartTwo.Fourteen1
import CFSG.Shared.LocalAnalysis.UniquenessCase.UC22Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G]

theorem s16fh_nonthin_alt_concl162 (D : Data G) {V₀ V L : Subgroup G}
    (hV : IsElemAbelian 2 V) (hs : 1 < s15 D.M V₀ V hV L)
    (hcomp : IsComponentOf (lBar V₀ V hV L) (Mbar D.M V₀ V hV))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hr : 2 ≤ CFSG.Open.pRank q (lBar V₀ V hV L))
    (h : Concl162 D V₀ V hV L) :
    ∃ n : ℕ, 6 ≤ n ∧ n ≤ 8 ∧ UC22.IsAlt ↥(lBar V₀ V hV L) n ∧
      SumOfNat (fun H U Z => AlternatingNatural H U Z n) (lStar D.M V₀ V hV L)
        (wStar D.M V₀ V hV L) ⊥ 2 := by
  have : Finite (MulAut (Vtil V₀ V hV)) := MulEquiv.finite_left
  have h' : Desc153 D V₀ V hV L ∨ Case162_1 D V₀ V hV L ∨ Case162_2 D V₀ V hV L ∨
      Case162_3 D V₀ V hV L ∨ Case162_4 D V₀ V hV L ∨ Case162_5 D V₀ V hV L ∨
      Case162_6 D V₀ V hV L ∨ Case162_7 D V₀ V hV L ∨ Case162_8 D V₀ V hV L ∨
      Case162_9 D V₀ V hV L := h
  rcases h' with h | h | h | h | h | h | h | h | h | h
  ·
    have h'' : Case153_1 D V₀ V hV L ∨ Case153_2 D V₀ V hV L ∨ Case153_3 D V₀ V hV L := h
    rcases h'' with h | h | h
    ·
      obtain ⟨-, -, -, -, hs1, -⟩ := h
      exfalso
      omega
    ·
      obtain ⟨K₀, p, -, hshape, hdirect, -, -, hrs, -⟩ := h
      set K : Subgroup (MulAut (Vtil V₀ V hV)) := barSub V₀ V hV K₀ with hKdef
      set N : Subgroup (MulAut (Vtil V₀ V hV)) :=
        Mbar D.M V₀ V hV ⊓
          normalizer ((lBar V₀ V hV L : Subgroup (MulAut (Vtil V₀ V hV))) : Set _) with hNdef
      have hKmem : K ∈ conjSet K N := s15_T7_mem_conjSet_self K N
      have hpos : 0 < (conjSet K N).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨K, hKmem⟩
      have hr1 : (conjSet K N).ncard ≤ 1 := by
        by_contra hlt
        have h2 : 2 ≤ (conjSet K N).ncard := by omega
        have h2s : 2 * s15 D.M V₀ V hV L ≤ (conjSet K N).ncard * s15 D.M V₀ V hV L :=
          Nat.mul_le_mul_right _ h2
        omega
      have hone : (conjSet K N).ncard = 1 := by omega
      have hXeq : lBar V₀ V hV L = K := s15_Three_eq_of_ncard_conjSet hdirect hone
      rcases hshape with ⟨-, hAlt5, -⟩ | ⟨-, hL3, -⟩
      · exfalso
        have hle : CFSG.Open.pRank q (lBar V₀ V hV L) ≤ 1 := by
          rw [hXeq]
          exact s16h_pRank_le_one_of_isAlt_five hq hq2 hAlt5
        omega
      · exfalso
        have hle : CFSG.Open.pRank q (lBar V₀ V hV L) ≤ 1 := by
          rw [hXeq]
          exact s16h_pRank_le_one_of_isL3 hq hq2 hL3
        omega
    ·
      obtain ⟨⟨K₀, -, hcyc, hdir, -⟩, -⟩ := h
      exfalso
      have hKabel : IsElemAbelian 3 (barSub V₀ V hV K₀) :=
        s15_T7_isElemAbelian_of_cyclicOrd hcyc
      have hXabel : IsElemAbelian 3 (lBar V₀ V hV L) :=
        s15_T7_isElemAbelian_of_directProd hKabel hdir
      have : IsMulCommutative ↥(lBar V₀ V hV L) := hXabel.1
      exact s16h_not_isNilpotent_of_isQuasisimple hcomp.2.2
        (inferInstance : Group.IsNilpotent ↥(lBar V₀ V hV L))
  ·
    obtain ⟨hshape, -⟩ := h
    rcases hshape with ⟨n, hn5, hn8, hAlt, hsum⟩ | ⟨hL3, -⟩
    · by_cases hn : n = 5
      · exfalso
        have hAlt5 : UC22.IsAlt ↥(lBar V₀ V hV L) 5 := hn ▸ hAlt
        have hle : CFSG.Open.pRank q (lBar V₀ V hV L) ≤ 1 :=
          s16h_pRank_le_one_of_isAlt_five hq hq2 hAlt5
        omega
      · exact ⟨n, by omega, hn8, hAlt, hsum⟩
    · exfalso
      have hle : CFSG.Open.pRank q (lBar V₀ V hV L) ≤ 1 :=
        s16h_pRank_le_one_of_isL3 hq hq2 hL3
      omega
  ·
    obtain ⟨hs1, -⟩ := h
    exfalso
    omega
  ·
    exfalso
    exact s16h_false_of_isCyclicOrd Nat.prime_five hcomp.2.2 h.1
  ·
    exfalso
    exact s16h_false_of_isPOnePlusTwo Nat.prime_three hcomp.2.2 h.1
  ·
    obtain ⟨⟨r, hrk, -⟩, -⟩ := h
    exfalso
    exact s16h_false_of_isElemAbelianOfRank hcomp.2.2 hrk
  ·
    obtain ⟨-, -, hs1, -, -⟩ := h
    exfalso
    omega
  ·
    obtain ⟨-, -, hs1⟩ := h
    exfalso
    omega
  ·
    obtain ⟨hshape, -⟩ := h
    exfalso
    rcases hshape with ⟨hL2, -⟩ | ⟨hOm, -⟩
    · have hle : CFSG.Open.pRank q (lBar V₀ V hV L) ≤ 1 :=
        s16fh_pRank_le_one_of_isL2 hq hq2 hL2
      omega
    · have hle : CFSG.Open.pRank q (lBar V₀ V hV L) ≤ 1 :=
        s16fh_pRank_le_one_of_isOmegaMinus_four (by norm_num) hq hq2 hOm
      omega
  ·
    obtain ⟨-, -, hs1, -, -⟩ := h
    exfalso
    omega
end CFSG.LocalAnalysis.UniquenessCase.PartTwo

end
