module

public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1F3ThetaOMain
public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1F3ThetaSp
public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1F3ThetaE6
public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1F3ThetaTwE6
public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1F3ThetaE7Main
public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofBurgE1Wire
public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofLieOrder
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa

public noncomputable section

namespace CFSG.ComponentClassification.Burgoyne

open CFSG Subgroup CFSG.Blueprint CFSG.ComponentClassification.TBLit CFSG.Assembly.LowTwoRank


theorem eq_one_of_pow_three_of_lieModel_three (X : Type) [Group X] [Finite X]
    (hsimple : IsSimpleGroup (GeneralizedFitting.subgroup X))
    (hnab : ∃ a b : GeneralizedFitting.subgroup X, a * b ≠ b * a) {τ : StatedLieTag} {n f : ℕ}
    (hL : LieModel (GeneralizedFitting.subgroup X) τ n 3 f) (hτ : ¬ (τ = .PSL ∧ n = 2)) (t : X)
    (ht : orderOf t = 2) {y : X} (hy : y ∈ oddCentralizerCore t) (hy3 : y ^ 3 = 1) : y = 1 := by
  have hadm := LieModel.admissible hL
  have hp2 : (3 : ℕ) ≠ 2 := by norm_num
  have hf : 1 ≤ f := hadm.2.1
  have hexp : y ^ ((3 ^ f) ^ 2 - 1) = 1 → y = 1 := fun h =>
    E2.eq_one_of_pow_eq_one_of_pow_three (by
      rw [← pow_mul]
      exact not_three_dvd_three_pow_sub_one (by omega)) h hy3
  have hE1 : τ ∈ oddExceptionalTags → τ ∉ torusExceptionalTags → y = 1 := fun h1 h2 => by
    rw [CatLeafProof.burgoyneExcOddCoreInput_holds X hsimple hnab τ n 3 f h1 h2 hp2 hL t ht,
      mem_bot] at hy
    exact hy
  cases τ with
  | PSL =>
    have hn : 3 ≤ n := by
      have h2 := hadm.2.2.1
      have hn2 : n ≠ 2 := fun h => hτ ⟨rfl, h⟩
      omega
    exact hexp (PSL.pow_eq_one_of_mem_oddCentralizerCore_PSL X hsimple hnab hp2 hL hn t ht hy)
  | PSU => exact hexp (U.pow_eq_one_of_mem_oddCentralizerCore_PSU X hsimple hnab hp2 hL t ht hy)
  | PSp => exact hexp (Sp.pow_eq_one_of_mem_oddCentralizerCore_PSp X hsimple hnab hp2 hL t ht hy)
  | POmegaOdd =>
    exact hexp (O.pow_eq_one_of_mem_oddCentralizerCore_POmegaOdd X hsimple hnab hp2 hL t ht hy)
  | POmegaPlus =>
    have hn : 4 ≤ n := hadm.2.2
    rcases Nat.lt_or_ge n 5 with h5 | h5
    · obtain rfl : n = 4 := by omega
      exact hexp (O.pow_eq_one_of_mem_oddCentralizerCore_POmegaPlus4 X hsimple hnab hp2 hL t ht
        hy)
    · exact hexp (O.pow_eq_one_of_mem_oddCentralizerCore_POmegaPlus X hsimple hnab hp2 h5 hL t
        ht hy)
  | POmegaMinus =>
    exact hexp (O.pow_eq_one_of_mem_oddCentralizerCore_POmegaMinus X hsimple hnab hp2 hL t ht hy)
  | G2 => exact hE1 (by decide) (by decide)
  | F4 => exact hE1 (by decide) (by decide)
  | E6 => exact hexp (E2.pow_eq_one_of_mem_oddCentralizerCore_E6 X hsimple hnab hp2 hL t ht hy)
  | E7 => exact E2.eq_one_of_pow_three_of_mem_oddCentralizerCore_E7 X hsimple hnab hL t ht hy hy3
  | E8 => exact hE1 (by decide) (by decide)
  | twistedE6 =>
    exact hexp (E2.pow_eq_one_of_mem_oddCentralizerCore_twistedE6 X hsimple hnab hp2 hL t ht hy)
  | trialityD4 => exact hE1 (by decide) (by decide)
  | twistedG2 => exact hE1 (by decide) (by decide)
  | twistedB2 => exact absurd hadm.2.2.2.1 hp2
  | twistedF4 => exact absurd hadm.2.2.2.1 hp2
  | Tits => exact absurd hadm.2.2.2.1 hp2

theorem oddCentralizerCore_eq_bot_of_lieModel_three_one (X : Type) [Group X] [Finite X]
    (hsimple : IsSimpleGroup (GeneralizedFitting.subgroup X))
    (hnab : ∃ a b : GeneralizedFitting.subgroup X, a * b ≠ b * a) {τ : StatedLieTag} {n : ℕ}
    (hL : LieModel (GeneralizedFitting.subgroup X) τ n 3 1) (t : X) (ht : orderOf t = 2) :
    oddCentralizerCore t = ⊥ := by
  have hadm := LieModel.admissible hL
  have hp2 : (3 : ℕ) ≠ 2 := by norm_num
  have hexp : (∀ y ∈ oddCentralizerCore t, y ^ ((3 ^ 1) ^ 2 - 1) = 1) →
      oddCentralizerCore t = ⊥ := by
    intro h
    rw [eq_bot_iff]
    intro y hy
    rw [mem_bot]
    have h8 : y ^ 2 ^ 3 = 1 := by
      have := h y hy
      norm_num at this ⊢
      exact this
    have hodd := odd_orderOf_of_mem_oddCentralizerCore hy
    have hco : Nat.Coprime (orderOf y) (2 ^ 3) :=
      Nat.Coprime.pow_right 3 (Nat.coprime_two_right.2 hodd)
    exact orderOf_eq_one_iff.1 (hco.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one h8))
  have hE1 : τ ∈ oddExceptionalTags → τ ∉ torusExceptionalTags →
      oddCentralizerCore t = ⊥ := fun h1 h2 =>
    CatLeafProof.burgoyneExcOddCoreInput_holds X hsimple hnab τ n 3 1 h1 h2 hp2 hL t ht
  cases τ with
  | PSL =>
    have hn : 3 ≤ n := by
      obtain ⟨h2, -, h3⟩ := hadm.2.2
      by_contra hlt
      exact h3 (by rw [show n = 2 by omega]; rfl)
    exact hexp fun y hy =>
      PSL.pow_eq_one_of_mem_oddCentralizerCore_PSL X hsimple hnab hp2 hL hn t ht hy
  | PSU => exact hexp fun y hy =>
      U.pow_eq_one_of_mem_oddCentralizerCore_PSU X hsimple hnab hp2 hL t ht hy
  | PSp => exact hexp fun y hy =>
      Sp.pow_eq_one_of_mem_oddCentralizerCore_PSp X hsimple hnab hp2 hL t ht hy
  | POmegaOdd => exact hexp fun y hy =>
      O.pow_eq_one_of_mem_oddCentralizerCore_POmegaOdd X hsimple hnab hp2 hL t ht hy
  | POmegaPlus =>
    have hn : 4 ≤ n := hadm.2.2
    rcases Nat.lt_or_ge n 5 with h5 | h5
    · obtain rfl : n = 4 := by omega
      exact hexp fun y hy =>
        O.pow_eq_one_of_mem_oddCentralizerCore_POmegaPlus4 X hsimple hnab hp2 hL t ht hy
    · exact hexp fun y hy =>
        O.pow_eq_one_of_mem_oddCentralizerCore_POmegaPlus X hsimple hnab hp2 h5 hL t ht hy
  | POmegaMinus => exact hexp fun y hy =>
      O.pow_eq_one_of_mem_oddCentralizerCore_POmegaMinus X hsimple hnab hp2 hL t ht hy
  | G2 => exact hE1 (by decide) (by decide)
  | F4 => exact hE1 (by decide) (by decide)
  | E6 => exact hexp fun y hy =>
      E2.pow_eq_one_of_mem_oddCentralizerCore_E6 X hsimple hnab hp2 hL t ht hy
  | E7 => exact E2.oddCentralizerCore_eq_bot_E7_three X hsimple hnab hL t ht
  | E8 => exact hE1 (by decide) (by decide)
  | twistedE6 => exact hexp fun y hy =>
      E2.pow_eq_one_of_mem_oddCentralizerCore_twistedE6 X hsimple hnab hp2 hL t ht hy
  | trialityD4 => exact hE1 (by decide) (by decide)
  | twistedG2 => exact hE1 (by decide) (by decide)
  | twistedB2 => exact absurd hadm.2.2.2.1 hp2
  | twistedF4 => exact absurd hadm.2.2.2.1 hp2
  | Tits => exact absurd hadm.2.2.2.1 hp2

theorem exists_ne_commute_of_lieModel_three
    {X : Type} [Group X]
    [IsSimpleGroup X] {τ : StatedLieTag} {n f : ℕ} (hL : LieModel X τ n 3 f)
    (hτ : ¬ (τ = .PSL ∧ n = 2)) : ∃ a b : X, a * b ≠ b * a := by
  have hadm := LieModel.admissible hL
  obtain ⟨hfin, -, hfac⟩ := CatLeafProof.lieOrderFormulasInput X τ n 3 f hadm hL
  have : Finite X := hfin
  have hf : 1 ≤ f := hadm.2.1
  have hN : 2 ≤ CatLeaf.lieSylowExponent τ n := by
    cases τ with
    | PSL =>
      have h2 := hadm.2.2.1
      have hn2 : n ≠ 2 := fun h => hτ ⟨rfl, h⟩
      have h6 : 2 * 2 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
      show 2 ≤ n * (n - 1) / 2
      exact (Nat.le_div_iff_mul_le (by norm_num)).2 h6
    | PSU =>
      have h3 := hadm.2.2.1
      have h6 : 2 * 2 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
      show 2 ≤ n * (n - 1) / 2
      exact (Nat.le_div_iff_mul_le (by norm_num)).2 h6
    | PSp =>
      have h2 := hadm.2.2.1
      change 2 ≤ n ^ 2
      nlinarith
    | POmegaOdd =>
      have h3 := hadm.2.2.1
      change 2 ≤ n ^ 2
      nlinarith
    | POmegaPlus =>
      have h4 : 4 ≤ n := hadm.2.2
      show 2 ≤ n * (n - 1)
      exact le_trans (by omega) (Nat.mul_le_mul h4 (show 3 ≤ n - 1 by omega))
    | POmegaMinus =>
      have h4 : 4 ≤ n := hadm.2.2
      show 2 ≤ n * (n - 1)
      exact le_trans (by omega) (Nat.mul_le_mul h4 (show 3 ≤ n - 1 by omega))
    | twistedB2 => exact absurd hadm.2.2.2.1 (by norm_num)
    | twistedF4 => exact absurd hadm.2.2.2.1 (by norm_num)
    | Tits => exact absurd hadm.2.2.2.1 (by norm_num)
    | _ => simp [CatLeaf.lieSylowExponent]
  have hpos : Nat.card X ≠ 0 := Nat.card_pos.ne'
  refine nonabelian_of_simple_of_sq_dvd Nat.prime_three
    ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hpos).2 ?_)
  rw [hfac]
  nlinarith

end CFSG.ComponentClassification.Burgoyne
