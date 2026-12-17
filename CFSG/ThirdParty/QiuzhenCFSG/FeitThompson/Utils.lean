module

public import Mathlib.Data.Nat.Prime.Defs

namespace CFSG
end CFSG
open CFSG

public lemma CFSG.pow_two_gt_prime {p : ℕ} [Fact p.Prime] : p < p ^ 2 := by
  simpa [pow_two] using
    Nat.mul_lt_mul_of_pos_left (Fact.out : Nat.Prime p).one_lt (Fact.out : Nat.Prime p).pos

namespace CFSG.RankThree.PartTwo.Sec4.Ronan148C

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.RonanK429.mod_three_eq_one_or_two_of_prime {p : ℕ} [hp : Fact p.Prime] (h3 : 3 < p) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have h0 : p % 3 ≠ 0 := fun h => by
    have := hp.out.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

end CFSG.RankThree.PartTwo.Sec4.Ronan148C

namespace CFSG.StandardType

end CFSG.StandardType

namespace CFSG.RankThree.PartTwo.Sec4.RonanK432

public theorem inv_eq_sq_of_pow_three {G : Type} [Group G] {a : G} (h : a ^ 3 = 1) : a⁻¹ = a ^ 2 :=
  (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h)).symm

end CFSG.RankThree.PartTwo.Sec4.RonanK432

namespace CFSG.ASVolI

public theorem comm_aux54 {G : Type*} [CommGroup G] (a x u : G) :
    a * x * (a * u)⁻¹ = x * u⁻¹ := by
  rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]

end CFSG.ASVolI

namespace CFSG.OddStandard.AltStdSec.SwapPattern
variable {G : Type} [Group G] {a : G} {b : G} {c : G}

public lemma hBac (hab : a * b = b * a) (_hac : a * c = c * a) (hbc : b * c = c * b) :
    b * (a * c) = (a * c) * b := by
  calc b * (a * c) = (b * a) * c := (mul_assoc b a c).symm
    _ = (a * b) * c := by rw [hab.symm]
    _ = a * (b * c) := by rw [mul_assoc]
    _ = a * (c * b) := by rw [hbc]
    _ = (a * c) * b := by rw [← mul_assoc]

end CFSG.OddStandard.AltStdSec.SwapPattern

namespace CFSG.OddStandard.AltStdSec.SwapPattern
variable {G : Type} [Group G] {a : G} {b : G} {c : G}

public lemma hABc (_hab : a * b = b * a) (hac : a * c = c * a) (hbc : b * c = c * b) :
    (a * b) * c = c * (a * b) := by
  calc (a * b) * c = a * (b * c) := mul_assoc a b c
    _ = a * (c * b) := by rw [hbc]
    _ = (a * c) * b := by rw [← mul_assoc]
    _ = (c * a) * b := by rw [hac.symm]
    _ = c * (a * b) := by rw [mul_assoc]

end CFSG.OddStandard.AltStdSec.SwapPattern

namespace CFSG.OddStandard.AltStdSec.SwapPattern
variable {G : Type} [Group G] {a : G} {b : G} {c : G}

public lemma hAbc (hab : a * b = b * a) (hac : a * c = c * a) (_hbc : b * c = c * b) :
    a * (b * c) = (b * c) * a := by
  calc a * (b * c) = (a * b) * c := (mul_assoc a b c).symm
    _ = (b * a) * c := by rw [hab]
    _ = b * (a * c) := by rw [mul_assoc]
    _ = b * (c * a) := by rw [hac]
    _ = (b * c) * a := by rw [← mul_assoc]

end CFSG.OddStandard.AltStdSec.SwapPattern

namespace CFSG
variable {G : Type} [Group G]

public theorem inv_conj_injective {h a b : G} (e : h⁻¹ * a * h = h⁻¹ * b * h) : a = b := by
  have := congrArg (fun y => h * y * h⁻¹) e
  simpa using this

end CFSG

namespace CFSG.StandardType

end CFSG.StandardType

namespace CFSG

public theorem ks_eqvGen_iff {α : Type*} {R : α → α → Prop} {P : α → Prop}
    (hstep : ∀ a b, R a b → (P a ↔ P b)) {a b : α} (h : Relation.EqvGen R a b) :
    P a ↔ P b := by
  induction h with
  | rel a b hab => exact hstep a b hab
  | refl a => rfl
  | symm a b hab ih => exact ih.symm
  | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂

end CFSG

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus

public theorem _root_.CFSG.eqvGen_map' {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop} (f : α → β)
    (hf : ∀ x y, R x y → R' (f x) (f y)) {x y : α} (h : Relation.EqvGen R x y) :
    Relation.EqvGen R' (f x) (f y) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (hf x y h)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

end CFSG.HardMathSupport.Timmesfeld.LangTorus

namespace CFSG

public theorem dvd_sq_sub_one_of_dvd_add_one {p c : ℕ} (h : p ∣ c + 1) : p ∣ c ^ 2 - 1 :=
  h.trans ⟨c - 1, by rw [← Nat.sq_sub_sq c 1, one_pow]⟩

end CFSG

namespace CFSG.StandardType

public theorem ggSecFiveBSp_fin_val_one {n : ℕ} [NeZero n] (hn : 1 < n) :
    (1 : Fin n).val = 1 := by
  change 1 % n = 1
  exact Nat.mod_eq_of_lt hn

end CFSG.StandardType

namespace CFSG.LocalAnalysis.GLTheoremA.T173O

public lemma _root_.CFSG.ggNbrK_not_dvd_sub_one {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpq : p ∣ 2 ^ f + 1) : ¬ p ∣ 2 ^ f - 1 := by
  intro hdiv
  have hdvd : p ∣ (2 ^ f + 1) - (2 ^ f - 1) := Nat.dvd_sub hpq hdiv
  have hsub : (2 ^ f + 1) - (2 ^ f - 1) = 2 := by
    have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    omega
  rw [hsub] at hdvd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd)

end CFSG.LocalAnalysis.GLTheoremA.T173O

namespace CFSG.Quasithin.F53Mod

public theorem _root_.CFSG.Quasithin.pow_mod_two_of_mul_self {Mg : Type*} [CommGroup Mg] {y : Mg} (hy : y * y = 1) (n : ℕ) :
    y ^ (n % 2) = y ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, sq, hy, one_pow, mul_one]

end CFSG.Quasithin.F53Mod

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R3
variable {Q : Type} [Group Q]

public theorem zpow_cases_of_pow_three {u : Q} (hu3 : u ^ 3 = 1) (j : ℤ) :
    u ^ j = 1 ∨ u ^ j = u ∨ u ^ j = u ^ 2 := by
  rw [zpow_eq_zpow_emod' j hu3]
  have hj : j % ((3 : ℕ) : ℤ) = 0 ∨ j % ((3 : ℕ) : ℤ) = 1 ∨ j % ((3 : ℕ) : ℤ) = 2 := by omega
  rcases hj with hj | hj | hj <;> rw [hj] <;> simp

end CFSG.RankThree.PartTwo.Sec15.Sylow155R3

namespace CFSG.LocalAnalysis.GLTheoremA.HSubT

public theorem pow_eq_pow_mod_three {M : Type} [Monoid M] {ω : M} (hω : ω ^ 3 = 1) (n : ℕ) :
    ω ^ n = ω ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, hω, one_pow, one_mul]

end CFSG.LocalAnalysis.GLTheoremA.HSubT

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG
variable {n : ℕ}

public theorem _root_.CFSG.StandardType.SUTorus.not_dvd_two_pow_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpq : p ∣ 2 ^ n + 1) : ¬ p ∣ 2 ^ n - 1 := by
  intro h
  have h2 : p ∣ 2 := by
    have hsub : p ∣ (2 ^ n + 1) - (2 ^ n - 1) := Nat.dvd_sub hpq h
    rwa [show (2 ^ n + 1) - (2 ^ n - 1) = 2 by
      have := Nat.one_le_two_pow (n := n); omega] at hsub
  rcases Nat.prime_two.eq_one_or_self_of_dvd p h2 with h1 | h1
  · exact hp.ne_one h1
  · exact hp2 h1

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.AGLEmbedding

public theorem not_dvd_pow_add_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) : ¬ p ∣ p ^ n + 1 := by
  intro h
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_pow_self p hn)).mp h))

end CFSG.AGLEmbedding

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus
variable {G : Type*} [Group G]

public theorem conj_eq_one_iff (n A : G) : n * A * n⁻¹ = 1 ↔ A = 1 := by
  constructor
  · intro h
    have := congrArg (fun x => n⁻¹ * x * n) h
    simpa [mul_assoc] using this
  · rintro rfl
    simp

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus

namespace CFSG.LieType.SeitzGeneration

public theorem singerUG_one_ne_zero {p : ℕ} [NeZero p] (hp : 1 < p) : (1 : Fin p) ≠ 0 := by
  intro h0
  have := congrArg Fin.val h0
  rw [StandardType.ggSecFiveBSp_fin_val_one hp] at this
  simp at this

end CFSG.LieType.SeitzGeneration
