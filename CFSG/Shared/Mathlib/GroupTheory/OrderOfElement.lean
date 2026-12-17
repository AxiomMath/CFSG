module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Pow

namespace CFSG.OddTranspositions.PartThree.CentralSymSplit
variable {Y : Type*} [Group Y]

public theorem orderOf_mul_eq_two {a b : Y} (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a)
    (hne : a ≠ b) : orderOf (a * b) = 2 := by
  refine orderOf_eq_prime (p := 2) ?_ fun h => hne ?_
  · rw [(show Commute a b from hab).mul_pow, sq a, sq b, ha, hb, one_mul]
  · rw [eq_comm, ← inv_eq_of_mul_eq_one_right ha]
    exact eq_inv_of_mul_eq_one_right h

end CFSG.OddTranspositions.PartThree.CentralSymSplit

namespace CFSG.GH74.GLS.SP.Local

public lemma orderOf_two_of {G : Type*} [Group G] {i : G} (h1 : i ≠ 1) (h2 : i * i = 1) :
    orderOf i = 2 :=
  orderOf_eq_prime (by rw [pow_two]; exact h2) h1

end CFSG.GH74.GLS.SP.Local

namespace CFSG

public theorem eq_one_of_odd_orderOf {H : Type*} [Group H] {c : H} (hodd : Odd (orderOf c)) {n : ℕ}
    (h : c ^ 2 ^ n = 1) : c = 1 := by
  have h1 : orderOf c ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one h
  have h2 : Nat.Coprime (orderOf c) (2 ^ n) := (Nat.coprime_two_right.mpr hodd).pow_right n
  exact orderOf_eq_one_iff.mp (h2.eq_one_of_dvd h1)

end CFSG

namespace CFSG.OddStandard.AltStdSec
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem eq_one_of_odd_of_sq {b : G} (hodd : Odd (orderOf b)) (h2 : b ^ 2 = 1) : b = 1 := by
  have h := orderOf_dvd_of_pow_eq_one h2
  rcases (Nat.dvd_prime Nat.prime_two).1 h with h1 | h1
  · exact orderOf_eq_one_iff.1 h1
  · rw [h1] at hodd; exact absurd hodd (by decide)

end CFSG.OddStandard.AltStdSec

namespace CFSG.ComponentClassification.HarrisLit.Hin

public theorem zpow_eq_one_or_eq {G : Type*} [Group G] {z : G} (hz : z * z = 1) (k : ℤ) :
    z ^ k = 1 ∨ z ^ k = z := by
  by_cases hz1 : z = 1
  · left
    rw [hz1, one_zpow]
  · have ho : orderOf z = 2 := orderOf_eq_prime (by rw [pow_two]; exact hz) hz1
    rw [← zpow_mod_orderOf, ho]
    rcases Int.emod_two_eq_zero_or_one k with hk2 | hk2
    · left
      rw [Nat.cast_ofNat, hk2, zpow_zero]
    · right
      rw [Nat.cast_ofNat, hk2, zpow_one]

end CFSG.ComponentClassification.HarrisLit.Hin

namespace CFSG.Sporadic.LySchreier

public theorem _root_.CFSG.ProperTwoGeneratedCore.involution_zpowers_elements {G : Type*} [Group G] {g y : G} (hg : orderOf g = 2)
    (hy : y ∈ Subgroup.zpowers g) : y = 1 ∨ y = g := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  rw [← zpow_mod_orderOf, hg, Nat.cast_ofNat]
  rcases Int.emod_two_eq k with h | h
  · left; rw [h, zpow_zero]
  · right; rw [h, zpow_one]

end CFSG.Sporadic.LySchreier

namespace CFSG.OddStandard.Solomon75
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem sca_ne_one {g : X} (hg : orderOf g = 2) : g ≠ 1 := by
  rintro rfl
  rw [orderOf_one] at hg
  exact absurd hg (by norm_num)

end CFSG.OddStandard.Solomon75

namespace CFSG.ClassicalInvolution.Q3

public theorem _root_.CFSG.Monster.GMS.orderOf_conj_aux {G : Type*} [Group G] (c g : G) : orderOf (c * g * c⁻¹) = orderOf g := by
  have := (MulAut.conj c).orderOf_eq g
  rwa [MulAut.conj_apply] at this

end CFSG.ClassicalInvolution.Q3

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem orderOf_kconj (y x : G) : orderOf (y⁻¹ * x * y) = orderOf x := by
  simpa [MulAut.conj_apply] using MulEquiv.orderOf_eq (MulAut.conj y⁻¹) x

end CFSG

namespace CFSG

public theorem pow_card_eq_one_of_mem {G : Type*} [Group G] {N : Subgroup G} {z : G} (hz : z ∈ N) :
    z ^ Nat.card N = 1 := by
  exact congrArg Subtype.val (pow_card_eq_one' (G := N) (x := ⟨z, hz⟩))

end CFSG

namespace CFSG.EvenSporadicStandard.HNRecog.Simple2S5

public lemma zpowers_eq_one_or_self {G : Type*} [Group G] {t x : G} (ht : t * t = 1)
    (ht1 : t ≠ 1) (hx : x ∈ Subgroup.zpowers t) : x = 1 ∨ x = t := by
  have : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  have ho2 : orderOf t = 2 := orderOf_eq_prime (by rw [pow_two]; exact ht) ht1
  have hmod : (orderOf t : ℤ) = 2 := by rw [ho2]; norm_num
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left
    rw [← hk, ← zpow_mod_orderOf t k, hmod, h]
    simp
  · right
    rw [← hk, ← zpow_mod_orderOf t k, hmod, h]
    simp

end CFSG.EvenSporadicStandard.HNRecog.Simple2S5

namespace CFSG.GH74.GLS.Stage1.Thm4

public theorem eq_one_of_pow_two_pow_of_odd {D : Type*} [Group D] [Finite D] (hD : Odd (Nat.card D)) {x : D}
    {m : ℕ} (hx : x ^ (2 ^ m) = 1) : x = 1 := by
  have h1 : orderOf x ∣ 2 ^ m := orderOf_dvd_of_pow_eq_one hx
  have h2 : orderOf x ∣ Nat.card D := orderOf_dvd_natCard x
  have h3 : Nat.Coprime (2 ^ m) (Nat.card D) :=
    Nat.Coprime.pow_left m ((Nat.coprime_two_left).2 hD)
  have h4 : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes h3 h1 h2
  exact orderOf_eq_one_iff.1 h4

end CFSG.GH74.GLS.Stage1.Thm4

namespace CFSG.ABGTheoremB
open scoped Pointwise commutatorElement
universe u
variable {G : Type u} [Group G]

public theorem odd_orderOf_of_mem {X : Subgroup G} (hX : Odd (Nat.card X)) {y : G} (hy : y ∈ X) :
    Odd (orderOf y) :=
  hX.of_dvd_nat (Subgroup.orderOf_dvd_natCard X hy)

end CFSG.ABGTheoremB

namespace CFSG
open Subgroup
variable {H : Type*} [Group H]

public theorem eq_one_of_mem_odd {D : Subgroup H} (hD : Odd (Nat.card D)) {x : H}
    (hx : x ∈ D) {a : ℕ} (h : x ^ 2 ^ a = 1) : x = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hD.coprime_two_right.pow_right a)
    (D.orderOf_dvd_natCard hx) (orderOf_dvd_of_pow_eq_one h))

end CFSG

namespace CFSG
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem eq_one_of_mem_odd_of_pow {B : Subgroup X} (hB : Odd (Nat.card B)) {b : X}
    (hb : b ∈ B) {n : ℕ} (hbn : b ^ 2 ^ n = 1) : b = 1 := by
  have hcop : Nat.Coprime (2 ^ n) (Nat.card B) :=
    Nat.Coprime.pow_left n (Nat.coprime_two_left.mpr hB)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hbn)
    (Subgroup.orderOf_dvd_natCard B hb))

end CFSG

namespace CFSG

public theorem mem_of_mul_self_mem {G : Type*} [Group G] {F : Subgroup G} {x : G}
    (hodd : Odd (orderOf x)) (hx2 : x * x ∈ F) : x ∈ F := by
  obtain ⟨m, hm⟩ := hodd
  have h1 : x = (x * x) ^ (m + 1) := by
    have h2 : x ^ (2 * m + 1) = 1 := by rw [← hm]; exact pow_orderOf_eq_one x
    calc x = x * x ^ (2 * m + 1) := by rw [h2, mul_one]
      _ = (x * x) ^ (m + 1) := by
        rw [← pow_two, ← pow_mul, ← pow_succ']
        congr 1
  rw [h1]
  exact F.pow_mem hx2 (m + 1)

end CFSG

namespace CFSG

public theorem mem_of_closure {G : Type*} [Group G] [Finite G] {S : Set G} {p : G → Prop} (h1 : p 1)
    (hS : ∀ s ∈ S, p s) (hmul : ∀ x y, p x → p y → p (x * y)) {x : G}
    (hx : x ∈ Subgroup.closure S) : p x := by
  refine Subgroup.closure_induction (p := fun x _ => p x) (fun s hs => hS s hs) h1
    (fun x y _ _ hx hy => hmul x y hx hy) (fun x _ hx => ?_) hx
  have hpow : ∀ k : ℕ, p (x ^ k) := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih hx
  have hn : 0 < orderOf x := orderOf_pos x
  have : x⁻¹ = x ^ (orderOf x - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel hn, pow_orderOf_eq_one]
  rw [this]
  exact hpow _

end CFSG

namespace CFSG.EvenSporadicStandard.Induction.Closing
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem eq_one_of_sq_eq_one_of_odd_center (hodd : Odd (Nat.card (center X))) {z : X}
    (hz : z ∈ center X) (hzz : z * z = 1) : z = 1 := by
  have h1 : orderOf (⟨z, hz⟩ : ↥(center X)) ∣ Nat.card (center X) := orderOf_dvd_natCard _
  have h2 : orderOf (⟨z, hz⟩ : ↥(center X)) ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_two]
    exact Subtype.ext hzz
  have h3 : orderOf (⟨z, hz⟩ : ↥(center X)) = 1 := by
    have h4 := Nat.dvd_gcd h1 h2
    have h5 : Nat.gcd (Nat.card (center X)) 2 = 1 := by
      rw [Nat.gcd_comm]
      exact Nat.coprime_two_left.2 hodd
    rw [h5] at h4
    exact Nat.dvd_one.1 h4
  have := orderOf_eq_one_iff.1 h3
  exact congrArg Subtype.val this

end CFSG.EvenSporadicStandard.Induction.Closing

namespace CFSG.GH74.Uniqueness.SU.SU1
open Subgroup
variable {P : Type} [Group P] [Finite P]

public theorem exists_pow_eq_of_mem_zpowers {a x : P} (hx : x ∈ zpowers a) : ∃ r : ℕ, a ^ r = x := by
  have := (mem_powers_iff_mem_zpowers).mpr hx
  exact (Submonoid.mem_powers_iff x a).mp this

end CFSG.GH74.Uniqueness.SU.SU1

namespace CFSG.GroupTheory

public theorem commute_of_sq_commute {G : Type*} [Group G] {u a : G}
    (hu : Odd (orderOf u)) (h : u ^ 2 * a = a * u ^ 2) : u * a = a * u := by
  have hmem : u ∈ Subgroup.zpowers (u ^ 2) :=
    mem_zpowers_pow_iff.mpr (Nat.coprime_two_left.mpr hu)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hc : Commute (u ^ 2) a := h
  have := (hc.zpow_left m).eq
  rwa [hm] at this

end CFSG.GroupTheory

namespace CFSG.GH72
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] {x : G} (hx : orderOf x = 2)

include hx in
public theorem eq_one_or_eq_of_mem_zpowers {g : G} (hg : g ∈ zpowers x) : g = 1 ∨ g = x := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hg
  have hx2 : x ^ (2 : ℤ) = 1 := by
    rw [zpow_ofNat, ← hx, pow_orderOf_eq_one]
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' n
  · left
    rw [hm, zpow_mul, hx2, one_zpow]
  · right
    rw [hm, zpow_add, zpow_mul, hx2, one_zpow, one_mul, zpow_one]

end CFSG.GH72

namespace CFSG.OddStandard.Solomon75.Sec6Fus
open scoped commutatorElement
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem _root_.CFSG.ClassicalInvolution.Asc77.orderOf_conj_mul_inv_eq (g x : X) : orderOf (g * x * g⁻¹) = orderOf x := by
  have h := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
  simpa [MulAut.conj_apply] using h

end CFSG.OddStandard.Solomon75.Sec6Fus

namespace CFSG.OddStandard.SmallF3.HarrisU33.Outside

public lemma orderOf_eq_four {G : Type*} [Group G] {a : G} (ha4 : a ^ 4 = 1)
    (ha2 : a ^ 2 ≠ 1) : orderOf a = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := orderOf_eq_prime_pow (x := a) (p := 2) (n := 1) (by simpa using ha2) (by
    rw [show (2 : ℕ) ^ (1 + 1) = 4 by norm_num]
    exact ha4)
  simpa using h

end CFSG.OddStandard.SmallF3.HarrisU33.Outside

namespace CFSG.ClassicalInvolution.Q3.Sec13.U34

public theorem exists_pow_sq_eq {M : Type*} [Group M] {y : M} (hy : Odd (orderOf y)) :
    ∃ j : ℕ, (y ^ 2) ^ j = y := by
  obtain ⟨j, hj⟩ := hy
  refine ⟨j + 1, ?_⟩
  rw [← pow_mul]
  have h1 : y ^ (2 * (j + 1)) = y ^ orderOf y * y := by
    rw [hj, ← pow_succ]
    congr 1
  rw [h1, pow_orderOf_eq_one, one_mul]

end CFSG.ClassicalInvolution.Q3.Sec13.U34

namespace CFSG
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem orderOf_two_iff {t : G} : orderOf t = 2 ↔ t * t = 1 ∧ t ≠ 1 := by
  rw [orderOf_eq_prime_iff, pow_two]

end CFSG

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public lemma _root_.CFSG.EvenSporadicStandard.HNRecog.Section3.orderOf_eq_of_isConj_five {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    orderOf x = orderOf y := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have h' := MulEquiv.orderOf_eq (MulAut.conj c) x
  simp only [MulAut.conj_apply] at h'
  rw [hc] at h'
  exact h'.symm

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinExitPf12
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G] [Finite G]

public theorem odd_orderOf_of_mem_odd {Q : Subgroup G} (hQ : Odd (Nat.card Q)) {y : G} (hy : y ∈ Q) :
    Odd (orderOf y) :=
  Odd.of_dvd_nat hQ (Subgroup.orderOf_dvd_natCard Q hy)

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinExitPf12

namespace CFSG.ProperTwoGeneratedCore.Lemma37.CoverExclusion
open scoped commutatorElement
variable {K : Type*} [Group K]

public theorem mul_self_eq_one_of_mem_center (hZ2 : Nat.card (Subgroup.center K) = 2) {s : K}
    (hs : s ∈ Subgroup.center K) : s * s = 1 := by
  have h := orderOf_dvd_natCard (⟨s, hs⟩ : Subgroup.center K)
  rw [hZ2, orderOf_dvd_iff_pow_eq_one, pow_two] at h
  exact congrArg Subtype.val h

end CFSG.ProperTwoGeneratedCore.Lemma37.CoverExclusion

namespace CFSG
open scoped commutatorElement Pointwise
variable {A : Type} [Group A]

public theorem eq_one_of_mul_self_of_odd {N : Subgroup A} (hN : Odd (Nat.card N)) {x : A}
    (hx : x ∈ N) (h2 : x * x = 1) : x = 1 := by
  have h1 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact h2)
  have h3 : orderOf x ∣ Nat.card N := Subgroup.orderOf_dvd_natCard N hx
  rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
  · exact orderOf_eq_one_iff.mp h
  · rw [h] at h3
    exact absurd (even_iff_two_dvd.mpr h3) (Nat.not_even_iff_odd.mpr hN)

end CFSG

namespace CFSG.RankThree.PartTwo.Sec11.KS11Lie5Proof

public theorem pow_three_of_orderOf {G : Type*} [Monoid G] {ζ : G} (hζ : orderOf ζ = 3) : ζ ^ 3 = 1 := by
  rw [← hζ]
  exact pow_orderOf_eq_one ζ

end CFSG.RankThree.PartTwo.Sec11.KS11Lie5Proof

namespace CFSG

public theorem caseES_eq_one_of_odd {X : Type*} [Group X] (N : Subgroup X) (hN : Odd (Nat.card ↥N)) {x : X}
    (hx : x ∈ N) (hx2 : x * x = 1) : x = 1 := by
  let y : ↥N := ⟨x, hx⟩
  have hy2 : y ^ 2 = 1 := Subtype.ext (by simpa [pow_two] using hx2)
  have h1 : orderOf y ∣ 2 := orderOf_dvd_of_pow_eq_one hy2
  have h2 : orderOf y ∣ Nat.card ↥N := orderOf_dvd_natCard y
  have h3 : orderOf y ∣ Nat.gcd 2 (Nat.card ↥N) := Nat.dvd_gcd h1 h2
  have h4 : Nat.gcd 2 (Nat.card ↥N) = 1 := (Nat.coprime_comm.mp hN.coprime_two_right)
  rw [h4] at h3
  have h5 : y = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)
  exact congrArg Subtype.val h5

end CFSG

namespace CFSG.GH74.GLS.IVK

public theorem odd_orderOf_mul_of_commute {G : Type*} [Group G] {a b : G} (hab : Commute a b)
    (ha : Odd (orderOf a)) (hb : Odd (orderOf b)) : Odd (orderOf (a * b)) := by
  have h1 := hab.orderOf_mul_dvd_lcm
  have h2 : Nat.lcm (orderOf a) (orderOf b) ∣ orderOf a * orderOf b := Nat.lcm_dvd_mul _ _
  exact (ha.mul hb).of_dvd_nat (h1.trans h2)

end CFSG.GH74.GLS.IVK

namespace CFSG.Quasithin.EmptyFaithfulMultiple.L1547

public theorem pow_three_of_card_three {H : Type*} [Group H] {R : Subgroup H} (hR : Nat.card R = 3)
    {a : H} (ha : a ∈ R) : a ^ 3 = 1 := by
  have := Subgroup.orderOf_dvd_natCard R ha
  rw [hR] at this
  exact orderOf_dvd_iff_pow_eq_one.mp this

end CFSG.Quasithin.EmptyFaithfulMultiple.L1547

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23
set_option linter.unusedSectionVars false
variable {G : Type} [Group G]

public theorem orderOf_eq_four_of_sq {y : G} (h2 : y * y ≠ 1) (h4 : y * y * (y * y) = 1) :
    orderOf y = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := orderOf_eq_prime_pow (p := 2) (n := 1) (x := y) (by rw [pow_one, sq]; exact h2)
    (by rw [show (2 : ℕ) ^ (1 + 1) = 2 + 2 from rfl, pow_add, sq]; exact h4)
  simpa using h

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23
