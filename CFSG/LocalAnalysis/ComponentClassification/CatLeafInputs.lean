module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Blueprint.Catalog
public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.Open.FusionDefs

public section

namespace CFSG.ComponentClassification.CatLeaf

open CFSG Subgroup CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

@[expose] def GLS3OddLieAutComponentsInput : Prop :=
  ∀ (J : Type) [Group J] (τ : StatedLieTag) (n p f : ℕ), p.Prime → p ≠ 2 →
    StatedLieAdmissible τ n p f → Blueprint.LieModel J τ n p f →
    ∀ α : MulAut J, orderOf α = 2 → ∀ K : Subgroup (fixedSubgroup α), IsComponent K →
      (∃ (τ' : StatedLieTag) (n' f' : ℕ), StatedLieAdmissible τ' n' p f' ∧
          Blueprint.LieModel (K ⧸ center K) τ' n' p f') ∨
        (p = 3 ∧ Blueprint.LieModel J .G2 0 3 1 ∧ α ∉ (MulAut.conj : J →* MulAut J).range ∧
          Blueprint.LieModel K .PSL 2 2 3)

@[expose] def lieOrderNumerator : StatedLieTag → ℕ → ℕ → ℕ
  | .PSL, n, q => q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 2 n, (q ^ i - 1)
  | .PSU, n, q => q ^ (n * (n - 1) / 2) *
      ∏ i ∈ Finset.Icc 2 n, (if Even i then q ^ i - 1 else q ^ i + 1)
  | .PSp, n, q => q ^ (n ^ 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ (2 * i) - 1)
  | .POmegaOdd, n, q => q ^ (n ^ 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ (2 * i) - 1)
  | .POmegaPlus, n, q => q ^ (n * (n - 1)) * (q ^ n - 1) *
      ∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1)
  | .POmegaMinus, n, q => q ^ (n * (n - 1)) * (q ^ n + 1) *
      ∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1)
  | .G2, _, q => q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1)
  | .F4, _, q => q ^ 24 * (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)
  | .E6, _, q => q ^ 36 * (q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) *
      (q ^ 5 - 1) * (q ^ 2 - 1)
  | .E7, _, q => q ^ 63 * (q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) *
      (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)
  | .E8, _, q => q ^ 120 * (q ^ 30 - 1) * (q ^ 24 - 1) * (q ^ 20 - 1) * (q ^ 18 - 1) *
      (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 2 - 1)
  | .twistedE6, _, q => q ^ 36 * (q ^ 12 - 1) * (q ^ 9 + 1) * (q ^ 8 - 1) * (q ^ 6 - 1) *
      (q ^ 5 + 1) * (q ^ 2 - 1)
  | .trialityD4, _, q => q ^ 12 * (q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1)
  | .twistedB2, _, q => q ^ 2 * (q ^ 2 + 1) * (q - 1)
  | .twistedG2, _, q => q ^ 3 * (q ^ 3 + 1) * (q - 1)
  | .twistedF4, _, q => q ^ 12 * (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1)
  | .Tits, _, _ => 17971200

@[expose] def lieOrderDivisor : StatedLieTag → ℕ → ℕ → ℕ
  | .PSL, n, q => Nat.gcd n (q - 1)
  | .PSU, n, q => Nat.gcd n (q + 1)
  | .PSp, _, q => Nat.gcd 2 (q - 1)
  | .POmegaOdd, _, _ => 2
  | .POmegaPlus, n, q => Nat.gcd 4 (q ^ n - 1)
  | .POmegaMinus, n, q => Nat.gcd 4 (q ^ n + 1)
  | .E6, _, q => Nat.gcd 3 (q - 1)
  | .E7, _, q => Nat.gcd 2 (q - 1)
  | .twistedE6, _, q => Nat.gcd 3 (q + 1)
  | _, _, _ => 1

@[expose] def lieSylowExponent : StatedLieTag → ℕ → ℕ
  | .PSL, n => n * (n - 1) / 2
  | .PSU, n => n * (n - 1) / 2
  | .PSp, n => n ^ 2
  | .POmegaOdd, n => n ^ 2
  | .POmegaPlus, n => n * (n - 1)
  | .POmegaMinus, n => n * (n - 1)
  | .G2, _ => 6
  | .F4, _ => 24
  | .E6, _ => 36
  | .E7, _ => 63
  | .E8, _ => 120
  | .twistedE6, _ => 36
  | .trialityD4, _ => 12
  | .twistedB2, _ => 2
  | .twistedG2, _ => 3
  | .twistedF4, _ => 12
  | .Tits, _ => 11

@[expose] def LieOrderFormulasInput : Prop :=
  ∀ (X : Type) [Group X] (t : StatedLieTag) (n p f : ℕ), StatedLieAdmissible t n p f →
    Blueprint.LieModel X t n p f →
      Finite X ∧ Nat.card X * lieOrderDivisor t n (p ^ f) = lieOrderNumerator t n (p ^ f) ∧
        (Nat.card X).factorization p = lieSylowExponent t n * f

@[expose] def EvenLieOuterTwoComponentsInput : Prop :=
  ∀ (K : Type) [Group K] (τ : StatedLieTag) (n f : ℕ), StatedLieAdmissible τ n 2 f →
    Blueprint.LieModel K τ n 2 f → ∀ α : MulAut K, orderOf α = 2 →
    α ∉ (MulAut.conj : K →* MulAut K).range →
    ∀ P : Subgroup (fixedSubgroup α), IsPComponent 2 P →
      (∃ (τ' : StatedLieTag) (n' f' : ℕ), StatedLieAdmissible τ' n' 2 f' ∧
          Blueprint.LieModel (P ⧸ Open.fusionZStar P) τ' n' 2 f') ∨
        Nonempty (P ⧸ Open.fusionZStar P ≃* alternatingGroup (Fin 6)) ∨
        Blueprint.LieModel (P ⧸ Open.fusionZStar P) .PSU 3 3 1

@[expose] def MonsterInnerInput : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S →
    Nonempty (S ≃* Blueprint.NativeSporadic.M) → ∀ α : MulAut S, α ∈ OuterAutomorphisms.inner S

@[expose] def MonsterLocalComponentsInput : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S →
    Nonempty (S ≃* Blueprint.NativeSporadic.M) → ∀ t : S, orderOf t = 2 →
    ∀ B : Subgroup (centralizer ({t} : Set S)), IsComponent B →
      2 ^ 41 ∣ Nat.card (B ⧸ center B) ∧ ¬ 2 ^ 42 ∣ Nat.card (B ⧸ center B)

end CFSG.ComponentClassification.CatLeaf

end

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open CFSG.Blueprint (LieModel)
open CFSG.ComponentClassification.CatLeaf (LieOrderFormulasInput lieOrderNumerator lieOrderDivisor lieSylowExponent)

public theorem w183b5_not_prime_card_PSp_two {X : Type} [Group X] (hO : LieOrderFormulasInput)
    {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) (h : LieModel X .PSp 2 p 1) :
    ¬ (Nat.card X).Prime := by
  obtain ⟨hfin, -, hfac⟩ := hO X .PSp 2 p 1 h.admissible h
  have hfac' : (Nat.card X).factorization p = 4 := by
    rw [hfac]
    decide
  have : Finite X := hfin
  have : Nonempty X := ⟨1⟩
  have hne : Nat.card X ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance, hfin⟩
  have hdvd : p ^ 4 ∣ Nat.card X :=
    (hp.pow_dvd_iff_le_factorization hne).2 (le_of_eq hfac'.symm)
  have hle : p ^ 4 ≤ Nat.card X := Nat.le_of_dvd Nat.card_pos hdvd
  have hlt : p < Nat.card X := by
    have hp4 : p < p ^ 4 := by
      simpa using (Nat.pow_lt_pow_iff_right hp.one_lt).2 (by norm_num : 1 < 4)
    exact lt_of_lt_of_le hp4 hle
  intro hprime
  have heq : p = Nat.card X :=
    (Nat.prime_dvd_prime_iff_eq hp hprime).mp (dvd_trans (by norm_num : p ∣ p ^ 4) hdvd)
  exact (lt_irrefl p) (heq.symm ▸ hlt)

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.ComponentClassification.GSThmB.X10Rec
open CFSG
open Subgroup
open CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

public theorem card_psl_two_eight (hO : CatLeaf.LieOrderFormulasInput) {X : Type} [Group X]
    (h : Blueprint.LieModel X .PSL 2 2 3) : Nat.card X = 504 := by
  have hadm : StatedLieAdmissible .PSL 2 2 3 := by
    refine ⟨Nat.prime_two, by norm_num, le_rfl, ?_, ?_⟩ <;> decide
  obtain ⟨-, hord, -⟩ := hO X .PSL 2 2 3 hadm h
  have h1 : CatLeaf.lieOrderDivisor .PSL 2 (2 ^ 3) = 1 := by decide
  have h2 : CatLeaf.lieOrderNumerator .PSL 2 (2 ^ 3) = 504 := by decide
  rw [h1, h2, mul_one] at hord
  exact hord

end CFSG.ComponentClassification.GSThmB.X10Rec

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Blueprint (LieModel)
open CFSG.Open
open CFSG.ComponentClassification.CatLeaf (LieOrderFormulasInput lieOrderNumerator lieOrderDivisor lieSylowExponent)

public theorem w183_card_PSL_2_2_2 {T : Type} [Group T] (hO : LieOrderFormulasInput)
    (h : LieModel T .PSL 2 2 2) : Nat.card T = 60 := by
  obtain ⟨-, hM, -⟩ := hO T .PSL 2 2 2 h.admissible h
  have hd : lieOrderDivisor .PSL 2 (2 ^ 2) = 1 := by decide
  rw [hd, mul_one] at hM
  rw [hM]
  simp [lieOrderNumerator]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Blueprint (LieModel)
open CFSG.Open
open CFSG.ComponentClassification.CatLeaf (LieOrderFormulasInput lieOrderNumerator lieOrderDivisor lieSylowExponent)

public theorem w183_card_PSL_3_2_1 {T : Type} [Group T] (hO : LieOrderFormulasInput)
    (h : LieModel T .PSL 3 2 1) : Nat.card T = 168 := by
  obtain ⟨-, hM, -⟩ := hO T .PSL 3 2 1 h.admissible h
  have hd : lieOrderDivisor .PSL 3 (2 ^ 1) = 1 := by decide
  rw [hd, mul_one] at hM
  rw [hM]
  simp [lieOrderNumerator, show Finset.Icc 2 3 = {2, 3} by decide]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Blueprint (LieModel)
open CFSG.Open
open CFSG.ComponentClassification.CatLeaf (LieOrderFormulasInput lieOrderNumerator lieOrderDivisor lieSylowExponent)

public theorem w183_card_PSp_2_2_2 {T : Type} [Group T] (hO : LieOrderFormulasInput)
    (h : LieModel T .PSp 2 2 2) : Nat.card T = 979200 := by
  obtain ⟨-, hM, -⟩ := hO T .PSp 2 2 2 h.admissible h
  have hd : lieOrderDivisor .PSp 2 (2 ^ 2) = 1 := by decide
  rw [hd, mul_one] at hM
  rw [hM]
  simp [lieOrderNumerator, show Finset.Icc 1 2 = {1, 2} by decide]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Blueprint (LieModel)
open CFSG.Open
open CFSG.ComponentClassification.CatLeaf (LieOrderFormulasInput lieOrderNumerator lieOrderDivisor lieSylowExponent)

public theorem w183_card_PSL_3_2_2 {T : Type} [Group T] (hO : LieOrderFormulasInput)
    (h : LieModel T .PSL 3 2 2) : Nat.card T = 20160 := by
  obtain ⟨-, hM, -⟩ := hO T .PSL 3 2 2 h.admissible h
  have hd : lieOrderDivisor .PSL 3 (2 ^ 2) = 3 := by decide
  rw [hd] at hM
  have hnum : lieOrderNumerator .PSL 3 (2 ^ 2) = 60480 := by
    simp [lieOrderNumerator, show Finset.Icc 2 3 = {2, 3} by decide]
  rw [hnum] at hM
  omega

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Blueprint (LieModel)
open CFSG.Open
open CFSG.ComponentClassification.CatLeaf (LieOrderFormulasInput lieOrderNumerator lieOrderDivisor lieSylowExponent)

public theorem w183_card_PSU_3_2_2 {T : Type} [Group T] (hO : LieOrderFormulasInput)
    (h : LieModel T .PSU 3 2 2) : Nat.card T = 62400 := by
  obtain ⟨-, hM, -⟩ := hO T .PSU 3 2 2 h.admissible h
  have hd : lieOrderDivisor .PSU 3 (2 ^ 2) = 1 := by decide
  rw [hd, mul_one] at hM
  rw [hM]
  have h2 : Even (2 : ℕ) := by decide
  have h3 : ¬ Even (3 : ℕ) := by decide
  simp [lieOrderNumerator, show Finset.Icc 2 3 = {2, 3} by decide, h2, h3]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.ComponentClassification.CatLeaf
open scoped MatrixGroups

public theorem pglb_lieOrderDivisor_psl_two (q : ℕ) :
    lieOrderDivisor .PSL 2 q = Nat.gcd 2 (q - 1) := rfl

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.ComponentClassification.CatLeaf
open scoped MatrixGroups

public theorem pglb_lieOrderDivisor_psl_three (q : ℕ) :
    lieOrderDivisor .PSL 3 q = Nat.gcd 3 (q - 1) := rfl

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.ComponentClassification.CatLeaf
open scoped MatrixGroups

public theorem pglb_lieOrderDivisor_psu_three (q : ℕ) :
    lieOrderDivisor .PSU 3 q = Nat.gcd 3 (q + 1) := rfl

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.GLTheoremA.I2020
open CFSG.Open
open CFSG.ComponentClassification.CatLeaf

public theorem lieOrderNumerator_PSL_two (x : ℕ) : lieOrderNumerator .PSL 2 x = x * (x ^ 2 - 1) := by
  have hprod : (∏ i ∈ Finset.Icc 2 2, (x ^ i - 1)) = (x ^ 2 - 1) := by simp
  simp only [lieOrderNumerator]
  rw [hprod]
  norm_num

end CFSG.LocalAnalysis.GLTheoremA.I2020

namespace CFSG.StandardType

public theorem lieOrderNumerator_PSL_three (Q : ℕ) :
    CFSG.ComponentClassification.CatLeaf.lieOrderNumerator .PSL 3 Q =
      Q ^ 3 * ((Q ^ 2 - 1) * (Q ^ 3 - 1)) := by
  simp [CFSG.ComponentClassification.CatLeaf.lieOrderNumerator, Finset.prod_Icc_succ_top,
    show (3 : ℕ) * (3 - 1) / 2 = 3 from rfl]

end CFSG.StandardType

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KFAE.OLThreeAdic
open CFSG.Open (StatedLieTag StatedLieAdmissible StatedClassicalModel)
open CFSG.ComponentClassification.CatLeaf (lieOrderNumerator lieOrderDivisor lieSylowExponent LieOrderFormulasInput)

public theorem lieOrderNumerator_PSU_three (q : ℕ) :
    lieOrderNumerator .PSU 3 q = q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 + 1)) := by
  have h : Finset.Icc 2 3 = {2, 3} := by decide
  simp only [lieOrderNumerator, h]
  rw [Finset.prod_pair (by norm_num)]
  have h2 : Even 2 := by decide
  have h3 : ¬ Even 3 := by decide
  simp only [h2, h3, ite_true, ite_false]

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KFAE.OLThreeAdic

namespace CFSG.EvenSporadicStandard.Induction.Thm54Reach
open CFSG.Blueprint
open CFSG.ComponentClassification.CatLeaf

public theorem card_twistedE6_two (hO : LieOrderFormulasInput) {X : Type} [Group X]
    (h : LieModel X .twistedE6 0 2 1) : Nat.card X = 76532479683774853939200 := by
  obtain ⟨-, h1, -⟩ := hO X .twistedE6 0 2 1 h.admissible h
  have hd : lieOrderDivisor .twistedE6 0 (2 ^ 1) = 3 := by decide +kernel
  have hn : lieOrderNumerator .twistedE6 0 (2 ^ 1) = 229597439051324561817600 := by
    decide +kernel
  rw [hd, hn] at h1
  omega

end CFSG.EvenSporadicStandard.Induction.Thm54Reach

namespace CFSG.EvenSporadicStandard.Induction.Thm54Reach
open CFSG.Blueprint
open CFSG.ComponentClassification.CatLeaf

public theorem card_g2_four (hO : LieOrderFormulasInput) {X : Type} [Group X]
    (h : LieModel X .G2 0 2 2) : Nat.card X = 251596800 := by
  obtain ⟨-, h1, -⟩ := hO X .G2 0 2 2 h.admissible h
  have hd : lieOrderDivisor .G2 0 (2 ^ 2) = 1 := by decide +kernel
  have hn : lieOrderNumerator .G2 0 (2 ^ 2) = 251596800 := by decide +kernel
  rw [hd, hn] at h1
  simpa using h1

end CFSG.EvenSporadicStandard.Induction.Thm54Reach

namespace CFSG.EvenSporadicStandard.Induction.Thm54Reach
open CFSG.Blueprint
open CFSG.ComponentClassification.CatLeaf

public theorem card_psu_six_two (hO : LieOrderFormulasInput) {X : Type} [Group X]
    (h : LieModel X .PSU 6 2 1) : Nat.card X = 9196830720 := by
  obtain ⟨-, h1, -⟩ := hO X .PSU 6 2 1 h.admissible h
  have hd : lieOrderDivisor .PSU 6 (2 ^ 1) = 3 := by decide +kernel
  have hn : lieOrderNumerator .PSU 6 (2 ^ 1) = 27590492160 := by decide +kernel
  rw [hd, hn] at h1
  omega

end CFSG.EvenSporadicStandard.Induction.Thm54Reach

namespace CFSG.EvenSporadicStandard.Induction.Thm54Reach
open CFSG.Blueprint
open CFSG.ComponentClassification.CatLeaf

public theorem card_pomegaMinus_eight_two (hO : LieOrderFormulasInput) {X : Type} [Group X]
    (h : LieModel X .POmegaMinus 4 2 1) : Nat.card X = 197406720 := by
  obtain ⟨-, h1, -⟩ := hO X .POmegaMinus 4 2 1 h.admissible h
  have hd : lieOrderDivisor .POmegaMinus 4 (2 ^ 1) = 1 := by decide +kernel
  have hn : lieOrderNumerator .POmegaMinus 4 (2 ^ 1) = 197406720 := by decide +kernel
  rw [hd, hn] at h1
  simpa using h1

end CFSG.EvenSporadicStandard.Induction.Thm54Reach

namespace CFSG.EvenSporadicStandard.Induction.Thm54Reach
open CFSG.Blueprint
open CFSG.ComponentClassification.CatLeaf

public theorem _root_.CFSG.OddStandard.HigherRank.YamadaG23.y6f4a_card_psp_three_two (hO : LieOrderFormulasInput) {X : Type} [Group X]
    (h : LieModel X .PSp 3 2 1) : Nat.card X = 1451520 := by
  obtain ⟨-, h1, -⟩ := hO X .PSp 3 2 1 h.admissible h
  have hd : lieOrderDivisor .PSp 3 (2 ^ 1) = 1 := by decide +kernel
  have hn : lieOrderNumerator .PSp 3 (2 ^ 1) = 1451520 := by decide +kernel
  rw [hd, hn] at h1
  simpa using h1

end CFSG.EvenSporadicStandard.Induction.Thm54Reach

namespace CFSG.EvenSporadicStandard.Induction.Thm54Reach
open CFSG.Blueprint
open CFSG.ComponentClassification.CatLeaf

public theorem card_f4_two (hO : LieOrderFormulasInput) {X : Type} [Group X]
    (h : LieModel X .F4 0 2 1) : Nat.card X = 3311126603366400 := by
  obtain ⟨-, h1, -⟩ := hO X .F4 0 2 1 h.admissible h
  have hd : lieOrderDivisor .F4 0 (2 ^ 1) = 1 := by decide +kernel
  have hn : lieOrderNumerator .F4 0 (2 ^ 1) = 3311126603366400 := by decide +kernel
  rw [hd, hn] at h1
  simpa using h1

end CFSG.EvenSporadicStandard.Induction.Thm54Reach

namespace CFSG.EvenSporadicStandard.Induction.Thm54Reach
open CFSG.Blueprint
open CFSG.ComponentClassification.CatLeaf

public theorem card_pomegaPlus_eight_two (hO : LieOrderFormulasInput) {X : Type} [Group X]
    (h : LieModel X .POmegaPlus 4 2 1) : Nat.card X = 174182400 := by
  obtain ⟨-, h1, -⟩ := hO X .POmegaPlus 4 2 1 h.admissible h
  have hd : lieOrderDivisor .POmegaPlus 4 (2 ^ 1) = 1 := by decide +kernel
  have hn : lieOrderNumerator .POmegaPlus 4 (2 ^ 1) = 174182400 := by decide +kernel
  rw [hd, hn] at h1
  simpa using h1

end CFSG.EvenSporadicStandard.Induction.Thm54Reach

namespace CFSG.LocalAnalysis.GLTheoremA.HDesc
open CFSG.Open
open CFSG.ComponentClassification.CatLeaf
open scoped Nat

public theorem sylowExp_L3 : lieSylowExponent .PSL 3 = 3 := by simp [lieSylowExponent]

end CFSG.LocalAnalysis.GLTheoremA.HDesc

namespace CFSG.LocalAnalysis.GLTheoremA.HDesc
open CFSG.Open
open CFSG.ComponentClassification.CatLeaf
open scoped Nat

public theorem sylowExp_U3 : lieSylowExponent .PSU 3 = 3 := by simp [lieSylowExponent]

end CFSG.LocalAnalysis.GLTheoremA.HDesc
