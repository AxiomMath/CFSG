module

public import CFSG.LocalAnalysis.StandardType.GGK1CDefs
public import CFSG.LocalAnalysis.StandardType.GGSpNonsplitFrameTorusField
public import CFSG.LocalAnalysis.StandardType.GGSixOrderPAutPSLNonsplitLinear
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Algebra.Order.BigOperators.Ring.Multiset
import CFSG.Mathlib.Algebra.Polynomial.Basic
import CFSG.Mathlib.Algebra.Polynomial.Degree.Defs
import CFSG.Mathlib.Algebra.Polynomial.UnitTrinomial
import CFSG.Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import CFSG.Shared.LocalAnalysis.StandardType.GGSpNonsplitFrameTorusField

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly CFSG.Open Polynomial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag (proj)
open CFSG.RankThree.Classical (spEnd spForm spLin IsReciprocalTransversal AltPrimaryData
  altPrimaryData_spLin spEnd_pow orderOf_root_of_mem primaryComponent_eq_bot_of_not_mem)
open CFSG.RankThree.PartOne.KCPrimary
open CFSG.RankThree.PartOne.KCOrthogonal

private theorem ggK1CMu_dvd_X_pow_sub_one {K : Type} {r : ℕ} [Field K] {p : ℕ}
    {x : ↥(StatedSp r K)} (hx : x ^ p = 1) {h : K[X]}
    (hh : h ∈ primaryFactors (spEnd x)) : h ∣ X ^ p - 1 :=
  (mem_primaryFactors.mp hh).2.2.trans
    (minpoly.dvd K (spEnd x) (by rw [map_sub, map_pow, aeval_X, map_one, spEnd_pow hx, sub_self]))

private theorem ggK1CMu_exists_split {p nf r : ℕ} {K : Type} [Field K] [Finite K]
    (hp : p.Prime) (hp2 : p ≠ 2) (h1 : p ∣ 2 ^ nf - 1) (hK : Nat.card K = 2 ^ nf)
    {x : ↥(StatedSp r K)} (hx : x ^ p = 1) :
    ∃ m : List ℕ, GGK1CMultOf p nf 1 r K x m := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hpK : (p : K) ≠ 0 := ggK1Dw_prime_cast_ne_zero hp hp2 hK
  have H := altPrimaryData_spLin (r := r) hpK hx
  have hX : spEnd x ^ p = 1 := spEnd_pow hx
  have hsq := H.squarefree
  obtain ⟨s, hs⟩ : ∃ s, Module.finrank K (primaryComponent (spEnd x) (X - 1)) = 2 * s := by
    by_cases hmem : (X - 1 : K[X]) ∈ primaryFactors (spEnd x)
    · obtain ⟨s, hs⟩ := H.even_finrank_fixed hmem
      exact ⟨s, by rw [hs, two_mul]⟩
    · exact ⟨0, by
        rw [CFSG.RankThree.Classical.primaryComponent_eq_bot_of_not_mem
          irreducible_X_sub_one
          monic_X_sub_one hmem, finrank_bot]⟩
  set T : Finset K[X] := (primaryFactors (spEnd x)).filter (fun h => h ≠ X - 1) with hT
  have hmemT : ∀ h, h ∈ T ↔ h ∈ primaryFactors (spEnd x) ∧ h ≠ X - 1 := by
    intro h; rw [hT]; exact Finset.mem_filter
  have hdeg1 : ∀ h ∈ T, h.natDegree = 1 := by
    intro h hh
    have hh' := (hmemT h).mp hh
    have hirr := irreducible_of_mem_primaryFactors hh'.1
    have hmon := monic_of_mem_primaryFactors hh'.1
    have hgd := ggK1Df_dvd_cyclotomic hp hirr hmon
      (ggK1CMu_dvd_X_pow_sub_one hx hh'.1) hh'.2
    exact ggK1Dm_natDegree_eq_one hp hpK h1 hK hirr hgd
  have hnot : ∀ h ∈ primaryFactors (spEnd x), h ≠ X - 1 → reciprocalPolynomial h ≠ h := by
    intro h hh hne
    have hhT : h ∈ T := (hmemT h).mpr ⟨hh, hne⟩
    have hirr := irreducible_of_mem_primaryFactors hh
    have : Fact (Irreducible h) := ⟨hirr⟩
    exact ggK1CMu_not_selfDual_of_degree_one hp hp2 (monic_of_mem_primaryFactors hh)
      (hdeg1 h hhT) (orderOf_root_of_mem hp hX hh hne)
  have hsd_zero : (primaryFactors (spEnd x)).filter
      (fun h => reciprocalPolynomial h = h ∧ h ≠ X - 1) = ∅ := by
    ext h
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨hh, hself, hne⟩
    exact hnot h hh hne hself
  obtain ⟨P, hP⟩ := H.exists_isReciprocalTransversal
  have hPS : P ∪ P.image reciprocalPolynomial ⊆ T := by
    intro h hh
    rcases Finset.mem_union.mp hh with hP' | hP'
    · refine Finset.mem_filter.mpr ⟨(hP.1 h hP').1, fun hX1 => ?_⟩
      exact (hP.1 h hP').2 (by rw [hX1, CFSG.RankThree.Classical.reciprocalPolynomial_X_sub_one])
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hP'
      refine Finset.mem_filter.mpr ⟨H.reciprocal_mem (hP.1 k hk).1, fun hX1 => ?_⟩
      have hk1 : k = X - 1 := by
        calc k = reciprocalPolynomial (reciprocalPolynomial k) :=
              (H.reciprocal_reciprocal (hP.1 k hk).1).symm
          _ = reciprocalPolynomial (X - 1) := by rw [hX1]
          _ = X - 1 := CFSG.RankThree.Classical.reciprocalPolynomial_X_sub_one
      exact (hP.1 k hk).2 (by rw [hk1, CFSG.RankThree.Classical.reciprocalPolynomial_X_sub_one])
  have hpairPS : (↑(P ∪ P.image reciprocalPolynomial) : Set K[X]).Pairwise IsCoprime := by
    intro a ha b hb hab
    exact isCoprime_of_mem_primaryFactors (Finset.mem_filter.mp (hPS ha)).1
      (Finset.mem_filter.mp (hPS hb)).1 hab
  have hmonPS : ∀ h ∈ P ∪ P.image reciprocalPolynomial, h.Monic :=
    fun h hh => monic_of_mem_primaryFactors (Finset.mem_filter.mp (hPS hh)).1
  have hdvdPS : ∀ h ∈ P ∪ P.image reciprocalPolynomial, h ∣ cyclotomic p K := by
    intro h hh
    have hh' := Finset.mem_filter.mp (hPS hh)
    exact ggK1Df_dvd_cyclotomic hp (irreducible_of_mem_primaryFactors hh'.1)
      (monic_of_mem_primaryFactors hh'.1) (ggK1CMu_dvd_X_pow_sub_one hx hh'.1) hh'.2
  have hdegsum := ggK1Dm_sum_natDegree_le hpairPS hmonPS hdvdPS (cyclotomic_ne_zero p K)
  rw [natDegree_cyclotomic, Nat.totient_prime hp] at hdegsum
  have hsum1 : ∑ h ∈ P ∪ P.image reciprocalPolynomial, h.natDegree =
      (P ∪ P.image reciprocalPolynomial).card := by
    calc ∑ h ∈ P ∪ P.image reciprocalPolynomial, h.natDegree
        = ∑ _h ∈ P ∪ P.image reciprocalPolynomial, 1 :=
          Finset.sum_congr rfl (fun h hh => hdeg1 h (hPS hh))
      _ = (P ∪ P.image reciprocalPolynomial).card := by simp
  have hdisj : Disjoint P (P.image reciprocalPolynomial) := by
    rw [Finset.disjoint_left]
    intro h hh hh'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hh'
    exact hP.2.2 k hk hh
  have hinj : Set.InjOn reciprocalPolynomial (↑P : Set K[X]) :=
    H.reciprocal_injOn.mono (by intro h hh; exact (hP.1 h hh).1)
  have hcard2 : (P ∪ P.image reciprocalPolynomial).card = 2 * P.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
    omega
  have hbound2 : 2 * P.card ≤ p - 1 := by
    rw [hsum1, hcard2] at hdegsum
    exact hdegsum
  have hPH : P.card ≤ (p - 1) / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by omega)
  let M : Multiset ℕ := P.val.map (primaryMultiplicity (spEnd x))
  let l : List ℕ := M.toList
  have hlen : l.length ≤ (p - 1) / 2 := by
    have hMc : M.card = P.card := by
      dsimp only [M]
      rw [Multiset.card_map, Finset.card_val]
    rw [show l.length = M.card from Multiset.length_toList M, hMc]
    exact hPH
  have hposl : ∀ j ∈ l, j ≠ 0 := by
    intro j hj
    rw [show l = M.toList from rfl, Multiset.mem_toList] at hj
    obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.mp hj
    exact ne_of_gt (ggK1Dm_primaryMultiplicity_pos hsq (hP.1 h hh).1)
  obtain ⟨tail, htail_len, htail_sum, htail_eq⟩ := ggK1Dm_exists_tail hlen hposl
  have hlsum : l.sum = ∑ h ∈ P, primaryMultiplicity (spEnd x) h := by
    rw [show l.sum = M.sum from Multiset.sum_toList M]
    exact (Finset.sum_eq_multiset_sum (s := P)
      (f := primaryMultiplicity (spEnd x))).symm
  have hrank : r = s + ∑ h ∈ P, primaryMultiplicity (spEnd x) h := by
    have hblocks := H.finrank_eq_sum_blocks hP
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hblocks
    rw [hs, hsd_zero, Finset.sum_empty, add_zero] at hblocks
    have hsum' : ∑ h ∈ P, 2 * (h.natDegree * primaryMultiplicity (spEnd x) h) =
        2 * ∑ h ∈ P, primaryMultiplicity (spEnd x) h := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      rw [hdeg1 h (hPS (Finset.mem_union_left _ hh)), one_mul]
    rw [hsum'] at hblocks
    have h2 : r + r = 2 * (s + ∑ h ∈ P, primaryMultiplicity (spEnd x) h) := by
      rw [hblocks]; ring
    omega
  refine ⟨s :: tail, ?_, ?_, ?_, ?_⟩
  · show (s :: tail).length = (p - 1) / 2 + 1
    rw [List.length_cons, htail_len]
  · show (s :: tail).sum = r
    rw [List.sum_cons, htail_sum, hlsum, ← hrank]
  · show (s :: tail).headD 0 =
      Module.finrank K (primaryComponent (spEnd x) (X - 1)) / 2
    have hhead : s = Module.finrank K (primaryComponent (spEnd x) (X - 1)) / 2 := by
      rw [hs, Nat.mul_div_cancel_left s (by norm_num : 0 < 2)]
    simpa using hhead
  · left
    refine ⟨rfl, P, hP, ?_⟩
    show Multiset.ofList ((s :: tail).tail.filter (fun j => decide (j ≠ 0))) =
      P.val.map (primaryMultiplicity (spEnd x))
    rw [List.tail_cons, htail_eq]
    exact Multiset.coe_toList M

private theorem ggK1CMu_exists_nonsplit {p nf r : ℕ} {K : Type} [Field K] [Finite K]
    (hp : p.Prime) (hp2 : p ≠ 2) (h2 : p ∣ 2 ^ nf + 1) (hK : Nat.card K = 2 ^ nf)
    {x : ↥(StatedSp r K)} (hx : x ^ p = 1) :
    ∃ m : List ℕ, GGK1CMultOf p nf 2 r K x m := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hpK : (p : K) ≠ 0 := ggK1Dw_prime_cast_ne_zero hp hp2 hK
  have hpq : p ∣ Nat.card K + 1 := by rw [hK]; exact h2
  have H := altPrimaryData_spLin (r := r) hpK hx
  have hX : spEnd x ^ p = 1 := spEnd_pow hx
  have hsq := H.squarefree
  obtain ⟨s, hs⟩ : ∃ s, Module.finrank K (primaryComponent (spEnd x) (X - 1)) = 2 * s := by
    by_cases hmem : (X - 1 : K[X]) ∈ primaryFactors (spEnd x)
    · obtain ⟨s, hs⟩ := H.even_finrank_fixed hmem
      exact ⟨s, by rw [hs, two_mul]⟩
    · exact ⟨0, by
        rw [CFSG.RankThree.Classical.primaryComponent_eq_bot_of_not_mem
          irreducible_X_sub_one
          monic_X_sub_one hmem, finrank_bot]⟩
  set T : Finset K[X] := ggK1CSelfDualFactors x with hT
  have hmemT : ∀ h, h ∈ T ↔ h ∈ primaryFactors (spEnd x) ∧ h ≠ X - 1 := by
    intro h
    rw [hT]
    unfold ggK1CSelfDualFactors
    exact Finset.mem_filter
  have hdeg2 : ∀ h ∈ T, h.natDegree = 2 := by
    intro h hh
    have hh' := (hmemT h).mp hh
    have hirr := irreducible_of_mem_primaryFactors hh'.1
    have : Fact (Irreducible h) := ⟨hirr⟩
    have hmon := monic_of_mem_primaryFactors hh'.1
    have hgd := ggK1Df_dvd_cyclotomic hp hirr hmon
      (ggK1CMu_dvd_X_pow_sub_one hx hh'.1) hh'.2
    exact SpNS.natDegree_eq_two hp hp2 hpK hgd hpq
  have hselfdual : ∀ h ∈ primaryFactors (spEnd x), h ≠ X - 1 → reciprocalPolynomial h = h := by
    intro h hh hne
    have hhT : h ∈ T := (hmemT h).mpr ⟨hh, hne⟩
    have hirr := irreducible_of_mem_primaryFactors hh
    have : Fact (Irreducible h) := ⟨hirr⟩
    have hgd := ggK1Df_dvd_cyclotomic hp hirr (monic_of_mem_primaryFactors hh)
      (ggK1CMu_dvd_X_pow_sub_one hx hh) hne
    exact ggK1CMu_selfDual_of_degree_two hp hp2 hpK hpq hirr
      (monic_of_mem_primaryFactors hh) (H.coeff_zero_ne hh) hgd
      (orderOf_root_of_mem hp hX hh hne)
  have hP0 : IsReciprocalTransversal (spEnd x) (∅ : Finset K[X]) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h hh; simp at hh
    · intro h hh hne
      exfalso
      by_cases hX1 : h = X - 1
      · exact hne (by rw [hX1, CFSG.RankThree.Classical.reciprocalPolynomial_X_sub_one])
      · exact hne (hselfdual h hh hX1).symm
    · intro h hh; simp at hh
  have hsd_eq : (primaryFactors (spEnd x)).filter
      (fun h => reciprocalPolynomial h = h ∧ h ≠ X - 1) = T := by
    rw [hT]
    unfold ggK1CSelfDualFactors
    ext h
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hh, -, hne⟩; exact ⟨hh, hne⟩
    · rintro ⟨hh, hne⟩; exact ⟨hh, hselfdual h hh hne, hne⟩
  have hpairT : (↑T : Set K[X]).Pairwise IsCoprime := by
    intro a ha b hb hab
    exact isCoprime_of_mem_primaryFactors ((hmemT a).mp ha).1 ((hmemT b).mp hb).1 hab
  have hmonT : ∀ h ∈ T, h.Monic :=
    fun h hh => monic_of_mem_primaryFactors ((hmemT h).mp hh).1
  have hdvdT : ∀ h ∈ T, h ∣ cyclotomic p K := by
    intro h hh
    have hh' := (hmemT h).mp hh
    exact ggK1Df_dvd_cyclotomic hp (irreducible_of_mem_primaryFactors hh'.1)
      (monic_of_mem_primaryFactors hh'.1) (ggK1CMu_dvd_X_pow_sub_one hx hh'.1) hh'.2
  have hdegsum := ggK1Dm_sum_natDegree_le hpairT hmonT hdvdT (cyclotomic_ne_zero p K)
  rw [natDegree_cyclotomic, Nat.totient_prime hp] at hdegsum
  have hsum2 : ∑ h ∈ T, h.natDegree = 2 * T.card := by
    calc ∑ h ∈ T, h.natDegree = ∑ _h ∈ T, 2 :=
          Finset.sum_congr rfl (fun h hh => hdeg2 h hh)
      _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hcardT : 2 * T.card ≤ p - 1 := by
    rw [hsum2] at hdegsum
    exact hdegsum
  have hTH : T.card ≤ (p - 1) / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by omega)
  let M : Multiset ℕ := T.val.map (primaryMultiplicity (spEnd x))
  let l : List ℕ := M.toList
  have hlen : l.length ≤ (p - 1) / 2 := by
    have hMc : M.card = T.card := by
      dsimp only [M]
      rw [Multiset.card_map, Finset.card_val]
    rw [show l.length = M.card from Multiset.length_toList M, hMc]
    exact hTH
  have hposl : ∀ j ∈ l, j ≠ 0 := by
    intro j hj
    rw [show l = M.toList from rfl, Multiset.mem_toList] at hj
    obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.mp hj
    exact ne_of_gt (ggK1Dm_primaryMultiplicity_pos hsq ((hmemT h).mp hh).1)
  obtain ⟨tail, htail_len, htail_sum, htail_eq⟩ := ggK1Dm_exists_tail hlen hposl
  have hlsum : l.sum = ∑ h ∈ T, primaryMultiplicity (spEnd x) h := by
    rw [show l.sum = M.sum from Multiset.sum_toList M]
    exact (Finset.sum_eq_multiset_sum (s := T)
      (f := primaryMultiplicity (spEnd x))).symm
  have hrank : r = s + ∑ h ∈ T, primaryMultiplicity (spEnd x) h := by
    have hblocks := H.finrank_eq_sum_blocks hP0
    rw [Finset.sum_empty, add_zero] at hblocks
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hblocks
    rw [hs, hsd_eq] at hblocks
    have hsum' : ∑ h ∈ T, h.natDegree * primaryMultiplicity (spEnd x) h =
        2 * ∑ h ∈ T, primaryMultiplicity (spEnd x) h := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      rw [hdeg2 h hh]
    rw [hsum'] at hblocks
    have h2 : r + r = 2 * (s + ∑ h ∈ T, primaryMultiplicity (spEnd x) h) := by
      rw [hblocks]; ring
    omega
  refine ⟨s :: tail, ?_, ?_, ?_, ?_⟩
  · show (s :: tail).length = (p - 1) / 2 + 1
    rw [List.length_cons, htail_len]
  · show (s :: tail).sum = r
    rw [List.sum_cons, htail_sum, hlsum, ← hrank]
  · show (s :: tail).headD 0 =
      Module.finrank K (primaryComponent (spEnd x) (X - 1)) / 2
    have hhead : s = Module.finrank K (primaryComponent (spEnd x) (X - 1)) / 2 := by
      rw [hs, Nat.mul_div_cancel_left s (by norm_num : 0 < 2)]
    simpa using hhead
  · right
    refine ⟨rfl, ?_⟩
    show Multiset.ofList ((s :: tail).tail.filter (fun j => decide (j ≠ 0))) =
      (ggK1CSelfDualFactors x).val.map (primaryMultiplicity (spEnd x))
    rw [List.tail_cons, htail_eq]
    exact Multiset.coe_toList M

theorem ggK1C_mult_exists {p nf r : ℕ} {K : Type} [Field K] [Finite K]
    (hp : p.Prime) (hp2 : p ≠ 2) (_hnf : 1 ≤ nf) (hK : Nat.card K = 2 ^ nf)
    (hdvd : p ∣ 2 ^ nf - 1 ∨ p ∣ 2 ^ nf + 1)
    {x : ↥(StatedSp r K)} (hx : x ^ p = 1) :
    ∃ m : List ℕ, GGK1CMultOf p nf (ggMultOrd p nf) r K x m := by
  rcases hdvd with h1 | h2
  · have hd : ggMultOrd p nf = 1 := by simp [ggMultOrd, h1]
    simpa [hd] using ggK1CMu_exists_split (p := p) (nf := nf) (r := r) hp hp2 h1 hK hx
  · have h1' : ¬ p ∣ 2 ^ nf - 1 := by
      intro h1
      have hpd : p ∣ 2 := by
        have h := Nat.dvd_sub h2 h1
        have hsub : 2 ^ nf + 1 - (2 ^ nf - 1) = 2 := by
          have hpos : 1 ≤ 2 ^ nf := Nat.one_le_two_pow
          omega
        rwa [hsub] at h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd)
    have hd : ggMultOrd p nf = 2 := by simp [ggMultOrd, h1', h2]
    simpa [hd] using ggK1CMu_exists_nonsplit (p := p) (nf := nf) (r := r) hp hp2 h2 hK hx

end CFSG.StandardType

end
