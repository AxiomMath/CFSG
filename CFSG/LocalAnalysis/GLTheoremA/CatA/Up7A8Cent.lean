module

public import CFSG.LocalAnalysis.GLTheoremA.PartI.AltDownComp
public import CFSG.LocalAnalysis.GLTheoremA.CatA.I1416QSporRows
public import CFSG.LocalAnalysis.GLTheoremA.CatA.I112DiagChev
import CFSG.Mathlib.Data.Nat.Prime.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)

open CFSG.LocalAnalysis.GLTheoremA.AltDown
open scoped commutatorElement

theorem up7a8_top_of_centMod {G : Type} [Group G] [Finite G] {X K J : Subgroup G} {y : G}
    (hK : GLAPComponent 3 X K) (hyN : y ∈ Subgroup.normalizer (K : Set G)) (hyp : y ^ 3 = 1)
    (hJ : GLAPComponent 3 (K ⊓ Subgroup.centralizer ({y} : Set G)) J) (hCM : CentMod 3 K y) :
    imageMod 3 K J = ⊤ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hap : IsPGroup 3 (Subgroup.zpowers y) := ggIsPGroup_zpowers hyp
  have hα : chevAut 3 K ⟨y, hyN⟩ = 1 := (chevAut_eq_one_iff Nat.prime_three hK hyN).2 hCM
  have hJ' := glaPComponent_chevTransfer Nat.prime_three hyN hap hJ
  rw [hα, kdc_fixSubgroup_one] at hJ'
  have : IsSimpleGroup (PSimple 3 K) := (chev_pSimple_simple_nonabelian Nat.prime_three hK).1
  have : IsSimpleGroup ↥(⊤ : Subgroup (PSimple 3 K)) := Subgroup.topEquiv.isSimpleGroup
  have hJ'top : chevTransfer 3 K J = ⊤ := by
    have hne : chevTransfer 3 K J ≠ ⊥ := by
      intro h
      have hnt := nontrivial_of_glaPComponent Nat.prime_three hJ'
      rw [h] at hnt
      exact not_nontrivial _ hnt
    exact eq_of_isSubnormal_of_isSimpleGroup hJ'.2.1 hne
  have hsup : imageMod 3 K J ⊔ Subgroup.center (PQuot 3 K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (QuotientGroup.mk' (Subgroup.center (PQuot 3 K)) x : PSimple 3 K) ∈ chevTransfer 3 K J := by
      rw [hJ'top]
      exact Subgroup.mem_top _
    rw [chevTransfer_eq] at hx
    obtain ⟨j, hj, hjx⟩ := Subgroup.mem_map.1 hx
    have hcen : j⁻¹ * x ∈ Subgroup.center (PQuot 3 K) := QuotientGroup.eq.1 hjx
    have hx' : x = j * (j⁻¹ * x) := (mul_inv_cancel_left j x).symm
    rw [hx']
    exact Subgroup.mul_mem_sup hj hcen
  exact up7a8_eq_top_of_sup_center
    (isQuasisimple_pQuot_of_glaPComponent Nat.prime_three hK).1 hsup

theorem up7a8_pQuot_iso_of_top {G : Type} [Group G] [Finite G] {K J : Subgroup G}
    (hJK : J ≤ K) (htop : imageMod 3 K J = ⊤) : Nonempty (PQuot 3 J ≃* PQuot 3 K) :=
  (cover_facts Nat.prime_three hJK (sup_glaPPrimeCoreOf_eq_of_barX_eq_top hJK htop)).2

theorem up7a8_natCard_alt (j : ℕ) (hj : 5 ≤ j) : Nat.card (alternatingGroup (Fin j)) = j.factorial / 2 := by
  have : Nontrivial (Fin j) := Fin.nontrivial_iff_two_le.2 (by omega)
  rw [nat_card_alternatingGroup, Nat.card_fin]

section LieCerts


theorem up7a8_not_chev_card_2520 {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {T : Type} [Group T] [Finite T]
    (hT : Nat.card T = 2520) : ¬ IsChevSimple r T := by
  have hb := CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds
  by_cases h3 : r = 3
  · subst h3
    exact I1416QRows.not_isChevSimple_of_card hb Nat.prime_three (by norm_num) (a := 2) (m := 280)
      (by rw [hT]; norm_num) (by norm_num) (by norm_num)
      (fun _ => ⟨by norm_num, by norm_num, by norm_num⟩) (fun h => by norm_num at h)
  by_cases h5 : r = 5
  · subst h5
    exact I1416QRows.not_isChevSimple_of_card hb (by norm_num) (by norm_num) (a := 1) (m := 504)
      (by rw [hT]; norm_num) (by norm_num) (by norm_num)
      (fun h => by norm_num at h) (fun _ => by norm_num)
  by_cases h7 : r = 7
  · subst h7
    exact I1416QRows.not_isChevSimple_of_card hb (by norm_num) (by norm_num) (a := 1) (m := 360)
      (by rw [hT]; norm_num) (by norm_num) (by norm_num)
      (fun h => by norm_num at h) (fun h => by norm_num at h)
  have hnd : ¬ r ∣ 2520 := by
    intro hd
    rcases prime_dvd_alt_seven hr hd with h | h | h | h
    · exact hr2 h
    · exact h3 h
    · exact h5 h
    · exact h7 h
  exact I1416QRows.not_isChevSimple_of_card hb hr hr2 (a := 0) (m := 2520) (by rw [hT]; simp)
    hnd (by simp) (fun h => absurd h h3) (fun h => absurd h h5)

theorem up7a8_not_chev_card_20160 {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {T : Type} [Group T] [Finite T]
    (hT : Nat.card T = 20160) : ¬ IsChevSimple r T := by
  have hb := CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds
  by_cases h3 : r = 3
  · subst h3
    exact I1416QRows.not_isChevSimple_of_card hb Nat.prime_three (by norm_num) (a := 2) (m := 2240)
      (by rw [hT]; norm_num) (by norm_num) (by norm_num)
      (fun _ => ⟨by norm_num, by norm_num, by norm_num⟩) (fun h => by norm_num at h)
  by_cases h5 : r = 5
  · subst h5
    exact I1416QRows.not_isChevSimple_of_card hb (by norm_num) (by norm_num) (a := 1) (m := 4032)
      (by rw [hT]; norm_num) (by norm_num) (by norm_num)
      (fun h => by norm_num at h) (fun _ => by norm_num)
  by_cases h7 : r = 7
  · subst h7
    exact I1416QRows.not_isChevSimple_of_card hb (by norm_num) (by norm_num) (a := 1) (m := 2880)
      (by rw [hT]; norm_num) (by norm_num) (by norm_num)
      (fun h => by norm_num at h) (fun h => by norm_num at h)
  have hnd : ¬ r ∣ 20160 := by
    intro hd
    rcases prime_dvd_L34 hr hd with h | h | h | h
    · exact hr2 h
    · exact h3 h
    · exact h5 h
    · exact h7 h
  exact I1416QRows.not_isChevSimple_of_card hb hr hr2 (a := 0) (m := 20160) (by rw [hT]; simp)
    hnd (by simp) (fun h => absurd h h3) (fun h => absurd h h5)

theorem up7a8_not_chev_alt7 {r : ℕ} (hr : r.Prime) {S : Type} [Group S] [Finite S]
    (e : S ≃* alternatingGroup (Fin 7)) : ¬ IsChevSimple r S := by
  by_cases hr2 : r = 2
  · subst hr2
    exact CFSG.LocalAnalysis.GLTheoremA.i112d_not_chev_alt7 e
  · exact up7a8_not_chev_card_2520 hr hr2
      ((Nat.card_congr e.toEquiv).trans (by rw [up7a8_natCard_alt 7 (by norm_num)]; norm_num))

theorem up7a8_not_chev_alt8_odd {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {S : Type} [Group S] [Finite S]
    (e : S ≃* alternatingGroup (Fin 8)) : ¬ IsChevSimple r S :=
  up7a8_not_chev_card_20160 hr hr2
    ((Nat.card_congr e.toEquiv).trans (by rw [up7a8_natCard_alt 8 (by norm_num)]; norm_num))

end LieCerts

end CFSG.LocalAnalysis.GLTheoremA
