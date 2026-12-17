module

public import CFSG.CharacterTheory.Burnside.CharacterObstruction
public import CFSG.CharacterTheory.Burnside.UniverseReduction

public section

namespace CFSG

namespace Burnside

theorem finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow {G : Type*} [Group G] [Fintype G]
    {p q a b : ℕ}
    (hp : Nat.Prime p)
    (hq : Nat.Prime q)
    (_hpq : p ≠ q)
    (hcard : Fintype.card G = p ^ a * q ^ b) :
    Group.IsSolvable G := by
  have hsmall :
      ∀ (H : Type) [Group H] [Fintype H] (c e : ℕ),
        Nat.card H = p ^ c * q ^ e → Group.IsSolvable H := by
    apply
      Burnside.GroupEndgame.isSolvable_of_card_eq_prime_pow_mul_prime_pow_of_no_prime_pow_conjClass
        hp hq
    intro H _ _ hsimple hnoncomm x hx r k hr
    let : IsSimpleGroup H := hsimple
    exact Burnside.CharacterObstruction.no_prime_pow_conjClass
      hnoncomm x hx r k hr
  refine Burnside.UniverseReduction.isSolvable_of_small_simple_case
    hp hq ?_ G a b ?_
  · intro H _ _ c e hHcard _
    exact hsmall H c e hHcard
  · simpa [Nat.card_eq_fintype_card] using hcard

end Burnside

end CFSG

end

namespace CFSG.Quasithin.A312J2

public theorem _root_.CFSG.StandardType.ggIsSolvable_of_card_eq_pow_mul_pow {G : Type} [Group G] [Finite G] {p q a b : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (h : Nat.card G = p ^ a * q ^ b) : Group.IsSolvable G := by
  let _ : Fintype G := Fintype.ofFinite G
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow hp hq hpq
    (by rw [← Nat.card_eq_fintype_card]; exact h)

end CFSG.Quasithin.A312J2

namespace CFSG.ComponentClassification.Asc76X.Thm3Four

end CFSG.ComponentClassification.Asc76X.Thm3Four

namespace CFSG.EvenSmallLie.UnitarySix.YamadaEnd

public theorem _root_.CFSG.HardMathSupport.Dickson.I271.isSolvable_of_card_dvd_two_three {X : Type*} [Group X] [Finite X] {a b : ℕ}
    (h : Nat.card X ∣ 2 ^ a * 3 ^ b) : Group.IsSolvable X := by
  obtain ⟨d₁, d₂, h₁, h₂, hd⟩ := Nat.dvd_mul.mp h
  obtain ⟨m₁, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h₁
  obtain ⟨m₂, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h₂
  have := Fintype.ofFinite X
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two
    Nat.prime_three (by norm_num) (by rw [← Nat.card_eq_fintype_card, hd])

end CFSG.EvenSmallLie.UnitarySix.YamadaEnd

namespace CFSG.OddStandard.SmallF3.Omega

public theorem cl_isSolvable_of_natCard {G : Type} [Group G] [Finite G] {a b : ℕ}
    (h : Nat.card G = 2 ^ a * 3 ^ b) : Group.IsSolvable G := by
  have := Fintype.ofFinite G
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow
    Nat.prime_two Nat.prime_three (by norm_num) (by rw [← Nat.card_eq_fintype_card]; exact h)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Quasithin.Vol2.Ch11.SecB

public theorem isSolvable_SL2_three : Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow (a := 3) (b := 1)
    Nat.prime_two Nat.prime_three (by norm_num) (by decide)

end CFSG.Quasithin.Vol2.Ch11.SecB

namespace CFSG.Quasithin.H13.FiveQuotientOddIndex

end CFSG.Quasithin.H13.FiveQuotientOddIndex

namespace CFSG.LocalAnalysis.GLTheoremA.I142M.Ambig

public theorem isSolvable_of_card_dvd_pow_mul_pow {P : Type*} [Group P] [Finite P] {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (h : Nat.card P ∣ p ^ a * q ^ b) :
    Group.IsSolvable P := by
  obtain ⟨x, y, hx, hy, hxy⟩ := Nat.dvd_mul.1 h
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hx
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hq).1 hy
  have : Fintype P := Fintype.ofFinite P
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow hp hq hpq
    (by rw [← Nat.card_eq_fintype_card, ← hxy])

end CFSG.LocalAnalysis.GLTheoremA.I142M.Ambig

namespace CFSG.StandardType.TwE6MaxEleven

public theorem exists_prime_ge_five_dvd_card_of_not_isSolvable' {Y : Type*} [Group Y] [Finite Y]
    (h : ¬ Group.IsSolvable Y) : ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r ∣ Nat.card Y := by
  by_contra hcon
  push Not at hcon
  apply h
  have hn : Nat.card Y ≠ 0 := Nat.card_pos.ne'
  have hpf : ∀ r : ℕ, r.Prime → r ∣ Nat.card Y → r = 2 ∨ r = 3 := by
    intro r hr hrd
    by_contra hne
    push Not at hne
    have h5 : 5 ≤ r := by
      have h2 := hr.two_le
      have h4 : r ≠ 4 := by
        rintro rfl
        norm_num at hr
      omega
    exact hcon r hr h5 hrd
  have hcard : Nat.card Y =
      2 ^ (Nat.card Y).factorization 2 * 3 ^ (Nat.card Y).factorization 3 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod_of_support_subset _ (s := {2, 3}) ?_ _ (fun _ _ => pow_zero _),
      Finset.prod_pair (by norm_num)]
    intro r hr
    rw [Nat.support_factorization] at hr
    have := hpf r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    simpa using this
  let := Fintype.ofFinite Y
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two
    Nat.prime_three (by norm_num) (by rw [← Nat.card_eq_fintype_card, hcard])

end CFSG.StandardType.TwE6MaxEleven

namespace CFSG.Quasithin

public theorem zb_isSolvable_of_card {Y : Type*} [Group Y] [Finite Y] {n : ℕ}
    (h : Nat.card Y = 2 ^ n * 3) : Group.IsSolvable Y := by
  let _ : Fintype Y := Fintype.ofFinite Y
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow (a := n) (b := 1)
    Nat.prime_two Nat.prime_three (by norm_num) (by rw [← Nat.card_eq_fintype_card, h, pow_one])

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.GLTheoremA.S265A

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.LevelLieSp6.solvable_of_card_two_three {G : Type*} [Group G] {a b : ℕ}
    (h : Nat.card G = 2 ^ a * 3 ^ b) : Group.IsSolvable G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; positivity)
  have := Fintype.ofFinite G
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two
    Nat.prime_three (by norm_num) (by rw [← Nat.card_eq_fintype_card, h])

end CFSG.LocalAnalysis.GLTheoremA.S265A

namespace CFSG.Quasithin.GE23

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.amb_isSolvable_of_card_six {G : Type*} [Group G] [Finite G] (h : Nat.card G = 6) :
    Group.IsSolvable G := by
  have : Fintype G := Fintype.ofFinite G
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two
    Nat.prime_three (by norm_num) (a := 1) (b := 1)
    (by rw [← Nat.card_eq_fintype_card, h]; norm_num)

end CFSG.Quasithin.GE23

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

public theorem onl_isSolvable_of_card {G : Type} [Group G] [Finite G] {a : ℕ}
    (h : Nat.card G = 2 ^ a * 3) : Group.IsSolvable G := by
  have := Fintype.ofFinite G
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow (a := a) (b := 1)
    Nat.prime_two Nat.prime_three (by norm_num) (by rw [← Nat.card_eq_fintype_card, h, pow_one])

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

namespace CFSG.Quasithin.H13.Ch3Sec3

public theorem isSolvable_sl_two_zmodTwo :
    Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) := by
  have hcard : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 2 ^ 1 * 3 ^ 1 := by
    decide
  exact CFSG.Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two
    Nat.prime_three (by norm_num) hcard

end CFSG.Quasithin.H13.Ch3Sec3

namespace CFSG.Walter.JT
open scoped IsMulCommutative Pointwise MatrixGroups
open CFSG
variable {X : Type*} [Group X] [Finite X]

public theorem _root_.CFSG.SignalizerFunctorTheorem.Glauberman.isSolvable_of_prime_support {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r ≠ p)
    {H : Subgroup X} (hH : ∀ d : ℕ, d.Prime → d ∣ Nat.card H → d = r ∨ d = p) :
    Group.IsSolvable H := by
  classical
  obtain ⟨a, m, hm, hcard⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := H)).ne' r
    hr.ne_one
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hcard
    exact Nat.card_pos.ne' hcard
  have hmp : m = p ^ m.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd hm0 (fun {d} hd hdm => by
      rcases hH d hd (hcard ▸ Dvd.dvd.mul_left hdm _) with h1 | h1
      · exact absurd (h1 ▸ hdm) hm
      · exact h1)
  have : Fintype H := Fintype.ofFinite H
  exact Burnside.finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow hr hp hrp
    (by rw [← Nat.card_eq_fintype_card, hcard, hmp])

end CFSG.Walter.JT
