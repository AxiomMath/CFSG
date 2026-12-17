module

public import CFSG.Assembly.GL83LieDefs
public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Lin2.In23ListedOddRankProj
import CFSG.LocalAnalysis.SectionRank.ClassicalEven.Torus

namespace CFSG.Quasithin.H13.KGInsp4316
open CFSG.Open hiding StatedSL StatedSp StatedClassicalModel StatedLieTag StatedProj StatedSU
open CFSG.QuasithinUnique
open CFSG.Quasithin
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint
open CFSG.SectionRank.ClassicalEven (torusDiag coe_torusDiag torusDiag_injective scalar_eq_torusDiag torusVec torusVec_pow torusVec_one torusVec_apply_left torusVec_apply_right torusVec_apply_of_ne)
open Matrix
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem two_le_pRank_psp4 [Finite K] {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hdvd : p ∣ Nat.card K - 1) :
    2 ≤ CFSG.Open.pRank p (⊤ : Subgroup (StatedProj (StatedSp 2 K))) := by
  obtain ⟨ζ, hζ⟩ :=
    exists_prime_orderOf_dvd_card' (G := Kˣ) p (by rw [Nat.card_units]; exact hdvd)
  have hζ1 : ζ ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hζ
    exact hp.out.one_lt.ne hζ
  have hpow (j : Fin 2) : torusDiag (torusVec ζ (Sum.inl j) (Sum.inr j)) ^ p = 1 := by
    rw [← map_pow, torusVec_pow, ← hζ, pow_orderOf_eq_one, torusVec_one, map_one]
  have hmem (j : Fin 2) : torusDiag (torusVec ζ (Sum.inl j) (Sum.inr j)) ∈ StatedSp 2 K := by
    refine A3Facts.torusDiag_mem_Sp fun i => ?_
    by_cases hij : i = j
    · subst hij
      rw [torusVec_apply_left ζ Sum.inl_ne_inr, torusVec_apply_right ζ Sum.inl_ne_inr]
      simp
    · rw [torusVec_apply_of_ne ζ (by simpa using hij) Sum.inl_ne_inr,
        torusVec_apply_of_ne ζ Sum.inr_ne_inl (by simpa using hij)]
      simp
  have hent {d d' : Fin 2 ⊕ Fin 2 → Kˣ} (h : torusDiag d = torusDiag d') (i : Fin 2 ⊕ Fin 2) :
      d i = d' i :=
    congrFun (torusDiag_injective h) i
  refine CFSG.QuasithinUnique.Lin2.OddRank.two_le_pRank_statedProj (H := StatedSp 2 K)
    (hmem 0) (hmem 1) (hpow 0) (hpow 1) ((Commute.all _ _).map torusDiag) ?_ ?_
  · rintro ⟨c, hc⟩
    rw [scalar_eq_torusDiag] at hc
    have e0 := hent hc (Sum.inl 0)
    have e1 := hent hc (Sum.inl 1)
    rw [torusVec_apply_left ζ Sum.inl_ne_inr] at e0
    rw [torusVec_apply_of_ne ζ (by decide) Sum.inl_ne_inr] at e1
    exact hζ1 (e0.symm.trans e1)
  · rintro k c ⟨c', rfl⟩ h
    rw [← map_pow, torusVec_pow, scalar_eq_torusDiag, ← map_mul] at h
    have e1 := hent h (Sum.inl 1)
    have e2 := hent h (Sum.inr 1)
    simp only [Pi.mul_apply] at e1 e2
    rw [torusVec_apply_of_ne _ (by decide) Sum.inl_ne_inr, torusVec_apply_left _ Sum.inl_ne_inr,
      one_mul] at e1
    rw [torusVec_apply_of_ne _ Sum.inr_ne_inl (by decide), torusVec_apply_right _ Sum.inl_ne_inr,
      one_mul] at e2
    have hinv : ζ = ζ⁻¹ := e1.symm.trans e2
    have h2 : ζ ^ 2 = 1 := by
      rw [sq]
      nth_rewrite 2 [hinv]
      exact mul_inv_cancel ζ
    have hp2' : p ∣ 2 := hζ ▸ orderOf_dvd_of_pow_eq_one h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hp2')

end CFSG.Quasithin.H13.KGInsp4316
