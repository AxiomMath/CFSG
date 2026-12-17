module

public import CFSG.Timmesfeld.RankOne.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2CoprimeSylowCyclic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Std.Tactic.BVDecide.Normalize.Prop
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Shared.Mathlib.RingTheory.RegularLocalRing.Defs_10
import CFSG.Shared.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.II.theorem_6_14

public section

namespace CFSG.Timmesfeld.RankOne

variable (K : Type*) [Field K]

@[expose] def upperElt (t : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

@[expose] def lowerElt (t : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

theorem upperElt_mul (s t : K) : upperElt K s * upperElt K t = upperElt K (s + t) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [upperElt, add_comm]

theorem lowerElt_mul (s t : K) : lowerElt K s * lowerElt K t = lowerElt K (s + t) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [lowerElt]

theorem upperElt_zero : upperElt K 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperElt]

theorem lowerElt_zero : lowerElt K 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerElt]

theorem upperElt_injective : Function.Injective (upperElt K) := by
  intro s t hst
  have := congrArg
    (fun g : Matrix.SpecialLinearGroup (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 0 1) hst
  simpa [upperElt] using this

theorem lowerElt_injective : Function.Injective (lowerElt K) := by
  intro s t hst
  have := congrArg
    (fun g : Matrix.SpecialLinearGroup (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 1 0) hst
  simpa [lowerElt] using this

theorem mem_upperUnipotent_iff {g : Matrix.SpecialLinearGroup (Fin 2) K} :
    g ∈ upperUnipotent K ↔ ∃ t : K, g = upperElt K t := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t, ht⟩ := hx
      exact ⟨t, Subtype.ext ht⟩
    | one => exact ⟨0, (upperElt_zero K).symm⟩
    | mul x y _ _ hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact ⟨s + t, upperElt_mul K s t⟩
    | inv x _ hx =>
      obtain ⟨s, rfl⟩ := hx
      refine ⟨-s, ?_⟩
      rw [inv_eq_iff_mul_eq_one, upperElt_mul, add_neg_cancel, upperElt_zero]
  · rintro ⟨t, rfl⟩
    exact Subgroup.subset_closure ⟨t, rfl⟩

theorem mem_lowerUnipotent_iff {g : Matrix.SpecialLinearGroup (Fin 2) K} :
    g ∈ lowerUnipotent K ↔ ∃ t : K, g = lowerElt K t := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t, ht⟩ := hx
      exact ⟨t, Subtype.ext ht⟩
    | one => exact ⟨0, (lowerElt_zero K).symm⟩
    | mul x y _ _ hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact ⟨s + t, lowerElt_mul K s t⟩
    | inv x _ hx =>
      obtain ⟨s, rfl⟩ := hx
      refine ⟨-s, ?_⟩
      rw [inv_eq_iff_mul_eq_one, lowerElt_mul, add_neg_cancel, lowerElt_zero]
  · rintro ⟨t, rfl⟩
    exact Subgroup.subset_closure ⟨t, rfl⟩

theorem card_upperUnipotent : Nat.card (upperUnipotent K) = Nat.card K := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun t : K => (⟨upperElt K t, (mem_upperUnipotent_iff K).2 ⟨t, rfl⟩⟩ : upperUnipotent K))
    ⟨fun s t hst => upperElt_injective K (congrArg Subtype.val hst), ?_⟩)).symm
  rintro ⟨g, hg⟩
  obtain ⟨t, rfl⟩ := (mem_upperUnipotent_iff K).1 hg
  exact ⟨t, rfl⟩

theorem card_lowerUnipotent : Nat.card (lowerUnipotent K) = Nat.card K := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun t : K => (⟨lowerElt K t, (mem_lowerUnipotent_iff K).2 ⟨t, rfl⟩⟩ : lowerUnipotent K))
    ⟨fun s t hst => lowerElt_injective K (congrArg Subtype.val hst), ?_⟩)).symm
  rintro ⟨g, hg⟩
  obtain ⟨t, rfl⟩ := (mem_lowerUnipotent_iff K).1 hg
  exact ⟨t, rfl⟩

theorem upperUnipotent_ne_lowerUnipotent : upperUnipotent K ≠ lowerUnipotent K := by
  intro heq
  have h1 : lowerElt K 1 ∈ upperUnipotent K := heq ▸ (mem_lowerUnipotent_iff K).2 ⟨1, rfl⟩
  obtain ⟨t, ht⟩ := (mem_upperUnipotent_iff K).1 h1
  have := congrArg
    (fun g : Matrix.SpecialLinearGroup (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 1 0) ht
  simp [lowerElt, upperElt] at this

noncomputable def psl2EquivSL2 [CharP K 2] :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) K ≃* Matrix.SpecialLinearGroup (Fin 2) K :=
  (QuotientGroup.quotientMulEquivOfEq (center_sl_eq_bot K)).trans QuotientGroup.quotientBot

theorem isCyclic_sylow_psl2 {n : ℕ} (hn : 2 ≤ n) (r : ℕ) [hr : Fact r.Prime] (hr2 : r ≠ 2)
    (R : Sylow r (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 n))) :
    IsCyclic R := by
  have hcard : Nat.card (GaloisField 2 n) = 2 ^ n := GaloisField.card 2 n (by omega)
  have hcop : r.Coprime (Nat.card (GaloisField 2 n)) := by
    rw [hcard]
    exact Nat.Coprime.pow_right n ((Nat.coprime_primes hr.out Nat.prime_two).2 hr2)
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  ·
    obtain rfl : n = 2 := by omega
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 R.isPGroup
    have hdvd : r ^ k ∣ 60 := by
      rw [← hk, ← QuasithinUnique.K1.Alt.card_psl_two_four]
      exact Subgroup.card_subgroup_dvd_card _
    rcases k with _ | _ | k
    · rw [pow_zero] at hk
      have : Subsingleton R := by rw [← Finite.card_le_one_iff_subsingleton, hk]
      infer_instance
    · rw [pow_one] at hk
      exact isCyclic_of_prime_card hk
    · exfalso
      have h2 : r ^ 2 ∣ 60 := (pow_dvd_pow r (by omega)).trans hdvd
      have hle : r ^ 2 ≤ 60 := Nat.le_of_dvd (by norm_num) h2
      have hr8 : r < 8 := by nlinarith
      have hr' : r.Prime := hr.out
      interval_cases r <;> revert hr' hr2 h2 <;> norm_num
  · exact CFSG.GorensteinWalter.psl2_sylow_isCyclic_of_coprime_field_card
      (GaloisField 2 n) (p := 2) (f := n) hcard (by
        rw [hcard]
        calc 7 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn3)
      r hr2 hcop R

end CFSG.Timmesfeld.RankOne

end

namespace CFSG.Timmesfeld.Transvection
open CFSG.Timmesfeld.RankOne
open scoped commutatorElement

public theorem SL2.eq_upperElt_mul_lowerElt_mul_upperElt {K : Type*} [Field K]
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (hc : g 1 0 ≠ 0) :
    g = upperElt K ((g 0 0 - 1) / g 1 0) * lowerElt K (g 1 0) *
      upperElt K ((g 1 1 - 1) / g 1 0) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp only [upperElt, lowerElt]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    first | ring1 | linear_combination hdet | linear_combination (-1 : K) * hdet

end CFSG.Timmesfeld.Transvection

namespace CFSG.Timmesfeld.ARS.CaseH
open CFSG.Timmesfeld
open CFSG.Timmesfeld.RankOne
open Matrix
variable {E : Type*} [Field E]

public theorem val_lowerElt (b : E) : (lowerElt E b).1 = !![1, 0; b, 1] := rfl

end CFSG.Timmesfeld.ARS.CaseH

namespace CFSG.Timmesfeld.ARS.CaseH
open CFSG.Timmesfeld
open CFSG.Timmesfeld.RankOne
open Matrix
variable {E : Type*} [Field E]

public theorem val_upperElt (b : E) : (upperElt E b).1 = !![1, b; 0, 1] := rfl

end CFSG.Timmesfeld.ARS.CaseH

namespace CFSG.Timmesfeld.Bridge.Higman
open Matrix
open CFSG.Timmesfeld.RankOne
open scoped MatrixGroups
variable {K : Type*} [Field K]

public theorem lowerElt_mulVec (t : K) (v : Fin 2 → K) :
    (lowerElt K t : Matrix (Fin 2) (Fin 2) K) *ᵥ v = ![v 0, t * v 0 + v 1] := by
  ext i
  fin_cases i <;> simp [lowerElt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end CFSG.Timmesfeld.Bridge.Higman

namespace CFSG.Timmesfeld.ARS.NaturalModule
open Matrix
open CFSG.Timmesfeld.RankOne
variable {K : Type*} [Field K]

public theorem upperElt_mulVec (t : K) (v : Fin 2 → K) :
    (upperElt K t : Matrix (Fin 2) (Fin 2) K) *ᵥ v = ![v 0 + t * v 1, v 1] := by
  ext i
  fin_cases i <;> simp [CFSG.Timmesfeld.ARS.CaseH.val_upperElt, mulVec, dotProduct, Fin.sum_univ_two]

end CFSG.Timmesfeld.ARS.NaturalModule
