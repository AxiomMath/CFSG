module

public import CFSG.RankThree.Native.PermEnumeration
public import Certificates.Data.CFSGNative.Schreier.Check

public section

namespace CFSG.EvenSporadicStandard.HSStd.PumpTC7

open CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native CFSG.RankThree.Native CFSG.Certificates.Native

variable {n : ℕ}

theorem getElem!_rawInvs_of_lt {S : Array (Array ℕ)} {j : ℕ} (hj : j < S.size) :
    (rawInvs n S)[j]! = invCand n S[j]! := by
  rw [rawInvs, getElem!_pos _ j (by simpa using hj), Array.getElem_map, getElem!_pos S j hj]

theorem wordA_mem_closure {gs : Array (Array ℕ)} (hgs : ∀ k < gs.size, validA n gs[k]! = true) :
    ∀ w : List ℤ, lettersOK gs.size w = true →
      Rep n (wordA n gs (rawInvs n gs) w) (permOfArr n (wordA n gs (rawInvs n gs) w)) ∧
        permOfArr n (wordA n gs (rawInvs n gs) w) ∈ Subgroup.closure (permsA n gs)
  | [], _ => by
    refine ⟨?_, ?_⟩
    · have h := rep_idA (n := n)
      rwa [← permOfArr_eq_of_rep h] at h
    · rw [wordA, permOfArr_eq_of_rep (rep_idA (n := n))]
      exact Subgroup.one_mem _
  | l :: w, hw => by
    simp only [lettersOK, List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hw
    obtain ⟨⟨hl0, hlj⟩, hw⟩ := hw
    have hw' : lettersOK gs.size w = true := by
      simpa [lettersOK, List.all_eq_true] using hw
    obtain ⟨ih1, ih2⟩ := wordA_mem_closure hgs w hw'
    have hk : l.natAbs - 1 < gs.size := by omega
    have hrep := rep_of_validA (hgs _ hk)
    have hinv := rep_inv_of_validA (hgs _ hk)
    have hmem : permOfArr n gs[l.natAbs - 1]! ∈ Subgroup.closure (permsA n gs) :=
      Subgroup.subset_closure ⟨l.natAbs - 1, hk, rfl⟩
    have hlet : Rep n (letterA gs (rawInvs n gs) l)
        (permOfArr n (letterA gs (rawInvs n gs) l)) ∧
        permOfArr n (letterA gs (rawInvs n gs) l) ∈ Subgroup.closure (permsA n gs) := by
      unfold letterA
      by_cases hpos : 0 < l
      · rw [ite_eq_left hpos]
        have e : l.toNat - 1 = l.natAbs - 1 := by omega
        rw [e]
        exact ⟨hrep, hmem⟩
      · rw [ite_eq_right hpos]
        have e : (-l).toNat - 1 = l.natAbs - 1 := by omega
        rw [e, getElem!_rawInvs_of_lt hk]
        rw [permOfArr_eq_of_rep hinv]
        exact ⟨hinv, Subgroup.inv_mem _ hmem⟩
    have hprod := rep_compA hlet.1 ih1
    refine ⟨?_, ?_⟩
    · rw [wordA, permOfArr_eq_of_rep hprod]
      exact hprod
    · rw [wordA, permOfArr_eq_of_rep hprod]
      exact Subgroup.mul_mem _ hlet.2 ih2

end CFSG.EvenSporadicStandard.HSStd.PumpTC7
