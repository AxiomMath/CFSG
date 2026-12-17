module

public import CFSG.RankThree.PartTwo.Sec21.Item226Gaps
public import CFSG.RankThree.PartTwo.Sec21.Item229Gaps
public import CFSG.LocalAnalysis.ComponentClassification.TBLitInputs
public import CFSG.RankThree.PerfectCover.HopfFormula
import CFSG.Models.Transport
import CFSG.Models.PGL
public import CFSG.RankThree.Native.DerivedGenerators
import CFSG.Mathlib.Algebra.Group.Nat.Even
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Shared.Mathlib.Algebra.Ring.Parity
import CFSG.Shared.Mathlib.NumberTheory.Padics.PadicVal.Basic
import CFSG.Shared.Models.Transport

public section


attribute [-instance] CFSG.RankThree.Native.fact_prime_five
namespace CFSG.RankThree.PartTwo.KFacts.KS21Mult

open CFSG CFSG.Assembly.LowTwoRank CFSG.Models Matrix
open CFSG.Assembly.RankThreeEven (projImage projSL projSU projSp projOmegaMinus)
open CFSG.Adapters.RankTwoModelTransports (statedProjEquivMapMk)

export CFSG.Adapters.RankTwoModelTransports (statedProjEquivProjImage)

theorem card_table_eq_one {t : StatedLieTag} {n p f : ℕ}
    (hg : Blueprint.Multiplier.genericOrders t n p f = (1, 1))
    (he : Blueprint.Multiplier.exceptionalOrders t n p f = (1, 1)) :
    Nat.card (Blueprint.Multiplier.generic t n p f ×
      Blueprint.Multiplier.exceptional t n p f) = 1 := by
  unfold Blueprint.Multiplier.generic Blueprint.Multiplier.exceptional
  rw [hg, he]
  simp

theorem center_eq_bot_of_table (hGA : ComponentClassification.TBLit.GriessMultipliersAllModels)
    {X : Type} [Group X] (hX : Group.IsPerfect X) {t : StatedLieTag} {n p f : ℕ}
    (hm : LieModel (X ⧸ Subgroup.center X) t n p f)
    (hg : Blueprint.Multiplier.genericOrders t n p f = (1, 1))
    (he : Blueprint.Multiplier.exceptionalOrders t n p f = (1, 1)) :
    Subgroup.center X = ⊥ := by
  obtain ⟨eM⟩ := (hGA _ t n p f hm).2
  have hdvd := AGLEmbedding.KlingenSpFour.card_center_dvd_griess hX (MulEquiv.refl (X ⧸ Subgroup.center X))
  rw [Nat.card_congr eM.toEquiv, card_table_eq_one hg he, Nat.dvd_one] at hdvd
  exact Subgroup.eq_bot_of_card_eq _ hdvd

theorem exceptionalOrders_PSU_five (n : ℕ) :
    Blueprint.Multiplier.exceptionalOrders .PSU 5 2 n = (1, 1) := by
  unfold Blueprint.Multiplier.exceptionalOrders
  split <;> simp_all

theorem exceptionalOrders_PSL_four {m : ℕ} (hm1 : m ≠ 1) :
    Blueprint.Multiplier.exceptionalOrders .PSL 4 2 m = (1, 1) := by
  unfold Blueprint.Multiplier.exceptionalOrders
  split <;> simp_all

theorem exceptionalOrders_PSp_three {m : ℕ} (hm1 : m ≠ 1) :
    Blueprint.Multiplier.exceptionalOrders .PSp 3 2 m = (1, 1) := by
  unfold Blueprint.Multiplier.exceptionalOrders
  split <;> simp_all

theorem exceptionalOrders_POmegaMinus_four (m : ℕ) :
    Blueprint.Multiplier.exceptionalOrders .POmegaMinus 4 2 m = (1, 1) := by
  unfold Blueprint.Multiplier.exceptionalOrders
  split <;> simp_all

theorem exceptionalOrders_PSU_six {m : ℕ} (hm1 : m ≠ 1) :
    Blueprint.Multiplier.exceptionalOrders .PSU 6 2 m = (1, 1) := by
  unfold Blueprint.Multiplier.exceptionalOrders
  split <;> simp_all

theorem centralExtensionTrivial226_of_griess
    (hGA : ComponentClassification.TBLit.GriessMultipliersAllModels) :
    Sec21.CentralExtensionTrivial226 := by
  intro X _ _ hX n hn hodd ⟨e⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hadm : StatedLieAdmissible .PSU 5 2 n := by
    refine ⟨Nat.prime_two, by omega, ?_⟩
    change 3 ≤ 5 ∧ (5, 2 ^ n) ≠ (3, 2)
    exact ⟨by norm_num, by simp⟩
  refine center_eq_bot_of_table hGA hX (lieModel_of_mulEquiv e (PGLModel.lieModel_projSU hadm)) ?_ ?_
  · change (Nat.gcd 5 (2 ^ n + 1), 1) = (1, 1)
    rw [show Nat.gcd 5 (2 ^ n + 1) = 1 from
      (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (not_five_dvd_two_pow_add_one hodd)]
  · exact exceptionalOrders_PSU_five n

theorem centralExtensionTrivial229_of_griess
    (hGA : ComponentClassification.TBLit.GriessMultipliersAllModels) :
    Sec21.CentralExtensionTrivial229 := by
  intro X _ _ hX m hm hme hcases
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact Nat.not_even_one hme
  have hq : Odd (2 ^ m - 1) := Timmesfeld.Orders.odd_two_pow_sub_one hm
  rcases hcases with he | he | ⟨b, c, hbc, he⟩ | he
  · obtain ⟨e⟩ := he
    have hadm : StatedLieAdmissible .PSL 4 2 m := by
      refine ⟨Nat.prime_two, hm, ?_⟩
      change 2 ≤ 4 ∧ (4, 2 ^ m) ≠ (2, 2) ∧ (4, 2 ^ m) ≠ (2, 3)
      exact ⟨by norm_num, by simp, by simp⟩
    refine center_eq_bot_of_table hGA hX (lieModel_of_mulEquiv e (PGLModel.lieModel_projSL hadm)) ?_ ?_
    · change (Nat.gcd 4 (2 ^ m - 1), 1) = (1, 1)
      have : Nat.Coprime (2 ^ 2) (2 ^ m - 1) :=
        Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hq)
      rw [show Nat.gcd 4 (2 ^ m - 1) = 1 by simpa using this]
    · exact exceptionalOrders_PSL_four hm1
  · obtain ⟨e⟩ := he
    have hadm : StatedLieAdmissible .PSp 3 2 m := by
      refine ⟨Nat.prime_two, hm, ?_⟩
      change 2 ≤ 3 ∧ (3, 2 ^ m) ≠ (2, 2)
      exact ⟨by norm_num, by simp⟩
    refine center_eq_bot_of_table hGA hX (lieModel_of_mulEquiv e (PGLModel.lieModel_projSp hadm)) ?_ ?_
    · change (Nat.gcd 2 (2 ^ m - 1), 1) = (1, 1)
      rw [show Nat.gcd 2 (2 ^ m - 1) = 1 from Nat.coprime_two_left.mpr hq]
    · exact exceptionalOrders_PSp_three hm1
  · obtain ⟨e⟩ := he
    have hadm : StatedLieAdmissible .POmegaMinus 4 2 m := by
      refine ⟨Nat.prime_two, hm, ?_⟩
      change 4 ≤ 4
      exact le_rfl
    refine center_eq_bot_of_table hGA hX
      (lieModel_of_mulEquiv e (PGLModel.lieModel_projOmegaMinus hadm hbc)) ?_ ?_
    · change (Nat.gcd 4 ((2 ^ m) ^ 4 + 1), 1) = (1, 1)
      have h1 : Odd ((2 ^ m) ^ 4 + 1) :=
        (Nat.even_pow.mpr ⟨Nat.even_pow.mpr ⟨even_two, hm.ne'⟩, by norm_num⟩).add_one
      have : Nat.Coprime (2 ^ 2) ((2 ^ m) ^ 4 + 1) :=
        Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr h1)
      rw [show Nat.gcd 4 ((2 ^ m) ^ 4 + 1) = 1 by simpa using this]
    · exact exceptionalOrders_POmegaMinus_four m
  · obtain ⟨e⟩ := he
    have hadm : StatedLieAdmissible .PSU 6 2 m := by
      refine ⟨Nat.prime_two, hm, ?_⟩
      change 3 ≤ 6 ∧ (6, 2 ^ m) ≠ (3, 2)
      exact ⟨by norm_num, by simp⟩
    refine center_eq_bot_of_table hGA hX (lieModel_of_mulEquiv e (PGLModel.lieModel_projSU hadm)) ?_ ?_
    · change (Nat.gcd 6 (2 ^ m + 1), 1) = (1, 1)
      have h2 : Nat.Coprime 2 (2 ^ m + 1) :=
        Nat.coprime_two_left.mpr (Nat.even_pow.mpr ⟨even_two, hm.ne'⟩).add_one
      have h3 : Nat.Coprime 3 (2 ^ m + 1) :=
        (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (not_three_dvd_two_pow_add_one_of_even hme)
      have : Nat.Coprime (2 * 3) (2 ^ m + 1) := Nat.coprime_mul_iff_left.mpr ⟨h2, h3⟩
      rw [show Nat.gcd 6 (2 ^ m + 1) = 1 by simpa using this]
    · exact exceptionalOrders_PSU_six hm1

end CFSG.RankThree.PartTwo.KFacts.KS21Mult

end

namespace CFSG.LocalAnalysis.GLTheoremA.I167
open CFSG.Open

public theorem exc_cat_twoPart_aux4 (k : ℕ) (hk : 1 ≤ k) :
    orderA 3 (2 ^ k) =
      (2 ^ k) ^ 6 * (((2 ^ k) ^ 2 - 1) * (((2 ^ k) ^ 3 - 1) * ((2 ^ k) ^ 4 - 1))) := by
  have hodd : Odd ((2 ^ k) - 1) := by
    simpa using odd_pow_sub_one_two_pow (n := k) (j := 1) hk le_rfl
  have hg : Nat.gcd 4 ((2 ^ k) - 1) = 1 :=
    Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hodd)
  unfold orderA
  rw [hg, Nat.div_one]
  have hI : Finset.Icc 2 (3 + 1) = {2, 3, 4} := by decide
  rw [hI, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]

end CFSG.LocalAnalysis.GLTheoremA.I167
