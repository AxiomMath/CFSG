module

public import Mathlib.FieldTheory.Finite.GaloisField

namespace CFSG
end CFSG
open CFSG

/-!
# Appendix III Suzuki two-group interfaces
-/

namespace CFSG.BenderSuzuki
namespace PFAppendixIII

section BasicGroup

/-- The finite field of order `2^m`, constructed over `ZMod 2`. -/
public abbrev BinaryGaloisField (m : ℕ) : Type :=
  GaloisField 2 m

/-- An involution is a nonidentity element whose square is one. -/
@[expose] public def IsInvolution {G : Type*} [Group G] (x : G) : Prop :=
  x ≠ 1 ∧ x ^ 2 = 1

public theorem IsInvolution.ne_one {G : Type*} [Group G] {x : G} (hx : IsInvolution x) : x ≠ 1 :=
  hx.1

/-- A strongly real element is a product of two involutions. -/
@[expose] public def IsStronglyReal {G : Type*} [Group G] (x : G) : Prop :=
  ∃ u v : G, IsInvolution u ∧ IsInvolution v ∧ x = u * v

public theorem IsInvolution.sq_eq_one {G : Type*} [Group G] {x : G} (hx : IsInvolution x) : x ^ 2 = 1 :=
  hx.2

public theorem IsInvolution.inv_eq_self {G : Type*} [Group G] {x : G} (hx : IsInvolution x) :
    x⁻¹ = x := by
  have hxx : x * x = 1 := by
    simpa [pow_two] using hx.sq_eq_one
  calc
    x⁻¹ = x⁻¹ * 1 := by simp
    _ = x⁻¹ * (x * x) := by rw [hxx]
    _ = x := by simp

/-- The set of involutions of a group. -/
@[expose] public def involutions (G : Type*) [Group G] : Set G :=
  {x : G | IsInvolution x}

/-- The right-conjugate of an element, matching the Peterfalvi convention `x^g = g⁻¹ x g`. -/
@[expose] public def rightConjugateElem {G : Type*} [Group G] (x g : G) : G :=
  g⁻¹ * x * g

public theorem isInvolution_rightConjugateElem {G : Type*} [Group G] {x g : G} (hx : IsInvolution x) :
    IsInvolution (rightConjugateElem x g) := by
  constructor
  · intro h
    apply hx.ne_one
    calc
      x = g * rightConjugateElem x g * g⁻¹ := by
        simp [rightConjugateElem, mul_assoc]
      _ = 1 := by simp [h]
  · calc
      (rightConjugateElem x g) ^ 2 = g⁻¹ * (x ^ 2) * g := by
        simp [rightConjugateElem, pow_two, mul_assoc]
      _ = 1 := by simp [hx.sq_eq_one]

public theorem rightConjugateElem_rightConjugateElem {G : Type*} [Group G] {a t : G}
    (htinv : t⁻¹ = t) :
    rightConjugateElem (rightConjugateElem a t) t = a := by
  have ht2 : t * t = 1 := by
    calc
      t * t = t⁻¹ * t := by rw [htinv]
      _ = 1 := inv_mul_cancel t
  calc
    rightConjugateElem (rightConjugateElem a t) t = t * t * a * t * t := by
      rw [rightConjugateElem, rightConjugateElem, htinv]
      group
    _ = a := by
      rw [ht2]
      simp only [one_mul]
      rw [mul_assoc, ht2, mul_one]

public theorem rightConjugateElem_involutive_of_isInvolution {G : Type*} [Group G] {t : G}
    (ht : IsInvolution t) :
    Function.Involutive (fun x : G => rightConjugateElem x t) := by
  intro x
  have htinv : t⁻¹ = t := ht.inv_eq_self
  have htt : t * t = 1 := by
    simpa [pow_two] using ht.sq_eq_one
  calc
    rightConjugateElem (rightConjugateElem x t) t = t * (t * x) := by
      simp [rightConjugateElem, htinv, htt, mul_assoc]
    _ = (t * t) * x := by rw [mul_assoc]
    _ = x := by simp [htt]

end BasicGroup

/-- Right-conjugation by `A` is regular on the Peterfalvi set `X`. -/
@[expose]
public def ConjugationRegularOn
    {G : Type*} [Group G] (A : Subgroup G) (X : Set G) : Prop :=
  (∀ x : G, x ∈ X → ∀ a : G, a ∈ A → rightConjugateElem x a ∈ X) ∧
    ∀ x : G, x ∈ X → ∀ y : G, y ∈ X →
      ∃! a : G, a ∈ A ∧ y = rightConjugateElem x a

universe u v

/-- A group action is regular on a specified set if it preserves the set and has a unique
actor carrying any chosen point of the set to any other. -/
@[expose] public def ActionRegularOn
    (K : Type u) (P : Type v) [Group K] [Group P] [MulAction K P] (X : Set P) : Prop :=
  (∀ x : P, x ∈ X → ∀ k : K, k • x ∈ X) ∧
    ∀ x : P, x ∈ X → ∀ y : P, y ∈ X → ∃! k : K, y = k • x

/--
A Suzuki `2`-group is a `2`-group `P` such that `P` is nonabelian, `P` has at
least two involutions, and a cyclic group acts faithfully on `P` and regularly
on the set of involutions of `P`.
-/
@[expose] public def IsSuzukiTwoGroup (P : Type u) [Group P] : Prop :=
  (∃ n : ℕ, Nat.card (⊤ : Subgroup P) = 2 ^ n) ∧
  ¬ IsMulCommutative P ∧
  (∃ x y : P, IsInvolution x ∧ IsInvolution y ∧ x ≠ y) ∧
  ∃ (K : Type u) (_ : Group K) (_ : MulDistribMulAction K P),
    IsCyclic K ∧ FaithfulSMul K P ∧ ActionRegularOn K P (involutions P)
/-!
# Appendix III Suzuki two-group coordinate interfaces
-/
/-- PF Appendix III, Definition 2: a Suzuki `2`-group of type A. -/
@[expose] public def IsSuzukiTwoTypeA {G : Type u} [Group G] (S : Subgroup G) : Prop :=
  ∃ (n : ℕ) (_ : n ≠ 0)
      (theta : BinaryGaloisField n ≃+* BinaryGaloisField n)
      (pairLift : BinaryGaloisField n → BinaryGaloisField n → G)
      (cocycle : BinaryGaloisField n → BinaryGaloisField n → BinaryGaloisField n),
    (∃ r : ℕ, Odd r ∧ 0 < r ∧
      ∀ x : BinaryGaloisField n, theta^[r] x = x) ∧
    (∃ x : BinaryGaloisField n, theta x ≠ x) ∧
    (∀ a b c : BinaryGaloisField n,
      cocycle (a + b) c = cocycle a c + cocycle b c) ∧
    (∀ a b c : BinaryGaloisField n,
      cocycle a (b + c) = cocycle a b + cocycle a c) ∧
    (∀ a : BinaryGaloisField n, cocycle a a = a * theta a) ∧
    (∀ a z : BinaryGaloisField n, pairLift a z ∈ S) ∧
    pairLift 0 0 = 1 ∧
    (∀ x : G, x ∈ S → ∃ a z : BinaryGaloisField n, x = pairLift a z) ∧
    (∀ a z b w : BinaryGaloisField n,
      pairLift a z = pairLift b w → a = b ∧ z = w) ∧
    (∀ a z b w : BinaryGaloisField n,
      pairLift a z * pairLift b w =
        pairLift (a + b) (z + w + cocycle a b))

/-- PF Appendix III, Definition 3: a Suzuki `2`-group of type B. -/
@[expose] public def IsSuzukiTwoTypeB {G : Type u} [Group G] (S : Subgroup G) : Prop :=
  ∃ (n : ℕ) (_ : n ≠ 0)
      (theta : BinaryGaloisField n ≃+* BinaryGaloisField n)
      (epsilon : BinaryGaloisField n)
      (tripleLift :
        BinaryGaloisField n → BinaryGaloisField n → BinaryGaloisField n → G)
      (cocycle :
        BinaryGaloisField n → BinaryGaloisField n →
          BinaryGaloisField n → BinaryGaloisField n → BinaryGaloisField n),
    epsilon ≠ 0 ∧
    (∃ r : ℕ, Odd r ∧ 0 < r ∧
      ∀ x : BinaryGaloisField n, theta^[r] x = x) ∧
    (∀ a b : BinaryGaloisField n, a ≠ 0 → b ≠ 0 →
      a * theta a + epsilon * a * theta b + b * theta b ≠ 0) ∧
    (∀ a b e f c d : BinaryGaloisField n,
      cocycle (a + e) (b + f) c d = cocycle a b c d + cocycle e f c d) ∧
    (∀ a b e f c d : BinaryGaloisField n,
      cocycle a b (e + c) (f + d) = cocycle a b e f + cocycle a b c d) ∧
    (∀ a b : BinaryGaloisField n,
      cocycle a b a b = a * theta a + epsilon * a * theta b + b * theta b) ∧
    (∀ c a b : BinaryGaloisField n, tripleLift c a b ∈ S) ∧
    tripleLift 0 0 0 = 1 ∧
    (∀ x : G, x ∈ S → ∃ c a b : BinaryGaloisField n, x = tripleLift c a b) ∧
    (∀ c a b d e f : BinaryGaloisField n,
      tripleLift c a b = tripleLift d e f → c = d ∧ a = e ∧ b = f) ∧
    (∀ c a b d e f : BinaryGaloisField n,
      tripleLift c a b * tripleLift d e f =
        tripleLift (c + d + cocycle a b e f) (a + e) (b + f))

/-- In a type-B Suzuki two-group, every involution is central. -/
public theorem IsSuzukiTwoTypeB.commute_of_isInvolution
    {G : Type u} [Group G] {S : Subgroup G} (hB : IsSuzukiTwoTypeB S)
    {x y : G} (hxS : x ∈ S) (hxI : IsInvolution x) (hyS : y ∈ S) :
    Commute x y := by
  rcases hB with ⟨n, hn, theta, epsilon, tripleLift, cocycle, hepsilon,
    hperiod, hnonzero, haddLeft, haddRight, hdiag, hmem, hone,
    hsurj, hinj, hmul⟩
  rcases hsurj x hxS with ⟨c, a, b, rfl⟩
  rcases hsurj y hyS with ⟨d, e, f, rfl⟩
  have hsquare :
      tripleLift c a b * tripleLift c a b = tripleLift 0 0 0 := by
    rw [← pow_two, hxI.sq_eq_one, hone]
  have hsquare' :
      tripleLift (c + c + cocycle a b a b) (a + a) (b + b) =
        tripleLift 0 0 0 := by
    rw [← hmul]
    exact hsquare
  have hcoords := hinj _ _ _ 0 0 0 hsquare'
  have hcocycle : cocycle a b a b = 0 := by
    have h := hcoords.1
    rw [CharTwo.add_self_eq_zero, zero_add] at h
    exact h
  have hquad : a * theta a + epsilon * a * theta b + b * theta b = 0 := by
    rw [← hdiag]
    exact hcocycle
  have hab : a = 0 ∧ b = 0 := by
    by_cases ha : a = 0
    · subst a
      simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add] at hquad
      rcases mul_eq_zero.mp hquad with hb | htb
      · exact ⟨rfl, hb⟩
      · exact ⟨rfl, theta.injective (by simpa using htb)⟩
    · by_cases hb : b = 0
      · subst b
        simp only [map_zero, mul_zero, add_zero] at hquad
        rcases mul_eq_zero.mp hquad with ha' | hta
        · exact ⟨ha', rfl⟩
        · exact ⟨theta.injective (by simpa using hta), rfl⟩
      · exact False.elim (hnonzero a b ha hb hquad)
  rcases hab with ⟨rfl, rfl⟩
  have hzeroLeft : cocycle 0 0 e f = 0 := by
    have hzero := haddLeft 0 0 0 0 e f
    simpa using hzero
  have hzeroRight : cocycle e f 0 0 = 0 := by
    have hzero := haddRight e f 0 0 0 0
    simpa using hzero
  change tripleLift c 0 0 * tripleLift d e f =
    tripleLift d e f * tripleLift c 0 0
  rw [hmul, hmul, hzeroLeft, hzeroRight]
  simp [add_comm]

end PFAppendixIII
end CFSG.BenderSuzuki

namespace CFSG.ComponentClassification.AschbacherStrongEmbedding
open CFSG.BenderSuzuki.PFAppendixIII
variable {X : Type*} [Group X]

public theorem orderOf_of_isInvolution {x : X} (h : IsInvolution x) : orderOf x = 2 :=
  orderOf_eq_prime h.sq_eq_one h.ne_one

end CFSG.ComponentClassification.AschbacherStrongEmbedding

namespace CFSG.BenderSuzuki.PFchapter1section1
open CFSG
open PFAppendixIII

public theorem rightConjugateElem_mul {M : Type*} [Group M] (x y t : M) :
    rightConjugateElem (x * y) t =
      rightConjugateElem x t * rightConjugateElem y t := by
  simp [rightConjugateElem, mul_assoc]

end CFSG.BenderSuzuki.PFchapter1section1

namespace CFSG.BenderSuzuki
universe u
open CFSG
open PFAppendixIII

public theorem isInvolution_subtype_of_mem
    {X : Type u} [Group X] {F : Subgroup X} {x : X}
    (hxF : x ∈ F) (hx : IsInvolution x) :
    IsInvolution (⟨x, hxF⟩ : F) := by
  constructor
  · intro h
    exact hx.ne_one (congrArg Subtype.val h)
  · apply Subtype.ext
    exact hx.sq_eq_one

end CFSG.BenderSuzuki

namespace CFSG.Glauberman.Dickson
universe u

/-- The field exponent in Huppert II.8.27 is nonzero. -/
public theorem huppert_II_8_27_field_exponent_ne_zero
    {F : Type u} [Field F] [Finite F] {p f : ℕ}
    (hFcard : Nat.card F = p ^ f) :
    f ≠ 0 := by
  intro hf
  subst f
  have hcard : Nat.card F = 1 := by
    simpa using hFcard
  exact (Nat.ne_of_gt (Finite.one_lt_card (α := F))) hcard

end CFSG.Glauberman.Dickson

namespace CFSG.BenderSuzuki.PFchapter2
open CFSG
open PFAppendixIII

public theorem lemma_4_braid_of_order_three_involutions
    {G : Type*} [Group G] {s t : G}
    (hs : IsInvolution s) (ht : IsInvolution t)
    (hst : orderOf (s * t) = 3) :
    t * s * t = s * t * s := by
  have ht2 : t * t = 1 := by
    simpa [pow_two] using ht.sq_eq_one
  have hs_inv : s⁻¹ = s := hs.inv_eq_self
  have ht_inv : t⁻¹ = t := ht.inv_eq_self
  have hpow : (s * t) ^ 3 = 1 := by
    simpa [hst] using pow_orderOf_eq_one (s * t)
  have hinv : (s * t)⁻¹ = (s * t) ^ 2 := by
    calc
      (s * t)⁻¹ = (s * t)⁻¹ * 1 := by simp
      _ = (s * t)⁻¹ * ((s * t) ^ 3) := by rw [hpow]
      _ = (s * t) ^ 2 := by simp [pow_succ, mul_assoc]
  calc
    t * s * t = (s * t)⁻¹ * t := by
      simp [mul_inv_rev, hs_inv, ht_inv, mul_assoc]
    _ = (s * t) ^ 2 * t := by rw [hinv]
    _ = s * t * s := by simp [pow_two, ht2, mul_assoc]

end CFSG.BenderSuzuki.PFchapter2

namespace CFSG.BenderSuzuki.PFchapter1section3
open CFSG
open PFAppendixIII

public theorem lemma_3_rightConjugateElem_eq_one_iff
    {G : Type*} [Group G] (x g : G) :
    rightConjugateElem x g = 1 ↔ x = 1 := by
  constructor
  · intro h
    calc
      x = g * rightConjugateElem x g * g⁻¹ := by
        simp [rightConjugateElem, mul_assoc]
      _ = 1 := by simp [h]
  · intro h
    simp [rightConjugateElem, h]

end CFSG.BenderSuzuki.PFchapter1section3

namespace CFSG.ComponentClassification.AschbacherStrongEmbedding
open CFSG.BenderSuzuki.PFAppendixIII
variable {X : Type*} [Group X]

end CFSG.ComponentClassification.AschbacherStrongEmbedding

namespace CFSG.Quasithin.D35ValChk

end CFSG.Quasithin.D35ValChk

namespace CFSG.BenderSuzuki.PFchapter2
open CFSG
open PFAppendixIII

public theorem claim_13_strongly_real_of_inverted_by_involution
    {G : Type*} [Group G] {x s : G}
    (hs : IsInvolution s) (hxinv : rightConjugateElem x s = x⁻¹)
    (hx2 : x ^ 2 ≠ 1) :
    IsStronglyReal x := by
  have hs_inv : s⁻¹ = s := by
    have hs_mul : s * s = 1 := by
      simpa [pow_two] using hs.sq_eq_one
    calc
      s⁻¹ = s⁻¹ * 1 := by simp
      _ = s⁻¹ * (s * s) := by rw [hs_mul]
      _ = s := by simp
  have hs_mul : s * s = 1 := by
    simpa [pow_two] using hs.sq_eq_one
  have hconj : s * x * s = x⁻¹ := by
    simpa [rightConjugateElem, hs_inv, mul_assoc] using hxinv
  have hxs_sq : (x * s) ^ 2 = 1 := by
    calc
      (x * s) ^ 2 = x * (s * x * s) := by
        simp [pow_two, mul_assoc]
      _ = 1 := by
        rw [hconj]
        simp
  have hxs_ne : x * s ≠ 1 := by
    intro hxs
    have hx_eq_s : x = s := by
      calc
        x = x * 1 := by simp
        _ = x * (s * s) := by rw [hs_mul]
        _ = (x * s) * s := by simp [mul_assoc]
        _ = s := by rw [hxs]; simp
    exact hx2 (by simpa [hx_eq_s] using hs.sq_eq_one)
  refine ⟨x * s, s, ⟨hxs_ne, hxs_sq⟩, hs, ?_⟩
  simp [hs_mul, mul_assoc]

end CFSG.BenderSuzuki.PFchapter2

namespace CFSG.BenderSuzuki.PFchapter2
open CFSG
open PFAppendixIII
open scoped Pointwise

public theorem chapter2_claim16_Z1_stronglyReal
    {G : Type*} [Group G] (Z1 : Subgroup G) (s t : G)
    (hZ1 : Z1 = Subgroup.zpowers (s * t))
    (hst3 : orderOf (s * t) = 3)
    (hs : IsInvolution s) (ht : IsInvolution t) :
    ∀ z : G, z ∈ Z1 → z ≠ 1 → IsStronglyReal z := by
  intro z hzZ1 hzne
  have hzpow : z ∈ Subgroup.zpowers (s * t) := by simpa [hZ1] using hzZ1
  have hzinv : rightConjugateElem z s = z⁻¹ := by
    rw [Subgroup.mem_zpowers_iff] at hzpow
    rcases hzpow with ⟨n, rfl⟩
    have hss : s * s = 1 := by simpa [pow_two] using hs.sq_eq_one
    have hgen : (MulAut.conj s⁻¹) (s * t) = (s * t)⁻¹ := by
      simp only [MulAut.conj_apply, hs.inv_eq_self, mul_inv_rev, ht.inv_eq_self]
      calc
        s * (s * t) * s = (s * s) * t * s := by simp [mul_assoc]
        _ = t * s := by rw [hss]; simp
    have hmap : (MulAut.conj s⁻¹) ((s * t) ^ n) = ((s * t) ^ n)⁻¹ := by
      rw [map_zpow, hgen]
      exact inv_zpow (s * t) n
    simpa [rightConjugateElem, MulAut.conj_apply] using hmap
  have hs_inv : s⁻¹ = s := hs.inv_eq_self
  have hs_mul : s * s = 1 := by simpa [pow_two] using hs.sq_eq_one
  have hconj : s * z * s = z⁻¹ := by
    simpa [rightConjugateElem, hs_inv, mul_assoc] using hzinv
  have hzs_sq : (z * s) ^ 2 = 1 := by
    calc
      (z * s) ^ 2 = z * (s * z * s) := by simp [pow_two, mul_assoc]
      _ = 1 := by rw [hconj]; simp
  have hzs_ne : z * s ≠ 1 := by
    intro hzs
    have hz_eq_s : z = s := by
      calc
        z = z * 1 := by simp
        _ = z * (s * s) := by rw [hs_mul]
        _ = (z * s) * s := by simp [mul_assoc]
        _ = s := by rw [hzs]; simp
    have hz2 : z ^ 2 = 1 := by simpa [hz_eq_s] using hs.sq_eq_one
    have hdvd2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
    have hdvd3 : orderOf z ∣ 3 := by
      rw [← hst3]
      exact orderOf_dvd_of_mem_zpowers (by simpa [hZ1] using hzZ1)
    have hdvd1 : orderOf z ∣ 1 := by simpa using Nat.dvd_gcd hdvd2 hdvd3
    exact hzne (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1))
  exact ⟨z * s, s, ⟨hzs_ne, hzs_sq⟩, hs, by simp [hs_mul, mul_assoc]⟩

end CFSG.BenderSuzuki.PFchapter2

namespace CFSG.BenderSuzuki.PFchapter2
open CFSG
open PFAppendixIII

public theorem claim_13_stronglyReal_rightConjugateElem
    {G : Type*} [Group G] {x : G} (g : G) (hx : IsStronglyReal x) :
    IsStronglyReal (rightConjugateElem x g) := by
  rcases hx with ⟨u, v, hu, hv, huv⟩
  refine ⟨rightConjugateElem u g, rightConjugateElem v g,
    isInvolution_rightConjugateElem hu, isInvolution_rightConjugateElem hv, ?_⟩
  calc
    rightConjugateElem x g = rightConjugateElem (u * v) g := by rw [huv]
    _ = rightConjugateElem u g * rightConjugateElem v g := by
      simp [rightConjugateElem, mul_assoc]

end CFSG.BenderSuzuki.PFchapter2

namespace CFSG.BenderSuzuki.PFchapter2
open CFSG
open PFAppendixIII
open scoped Pointwise commutatorElement

public theorem chapter2_claim15_closure_involution_card
    {G : Type*} [Group G] (s : G) (hs : IsInvolution s) :
    Nat.card (Subgroup.closure ({s} : Set G)) = 2 := by
  rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers,
    orderOf_eq_prime hs.sq_eq_one hs.ne_one]

end CFSG.BenderSuzuki.PFchapter2

namespace CFSG.BenderSuzuki.PFchapter1section1
open CFSG
open PFAppendixIII

public theorem proposition_6_c_exists_involution_of_even_card
    {G : Type*} [Group G] [Finite G] (K : Subgroup G)
    (hK_even : Even (Nat.card K)) :
    ∃ u : G, u ∈ K ∧ IsInvolution u := by
  classical
  have htwo_dvd_card : 2 ∣ Nat.card K := even_iff_two_dvd.mp hK_even
  obtain ⟨u, hu_order⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 htwo_dvd_card
  refine ⟨u, u.property, ?_⟩
  constructor
  · intro hu_one
    have horder_one : orderOf u = 1 := by
      have : u = 1 := by
        ext
        exact hu_one
      simp [this]
    omega
  · have hpow : u ^ 2 = 1 := by
      simpa [hu_order] using pow_orderOf_eq_one u
    exact congrArg Subtype.val hpow

end CFSG.BenderSuzuki.PFchapter1section1

namespace CFSG.BenderSuzuki
universe u
open CFSG
open PFAppendixIII
open scoped Pointwise IsMulCommutative

public theorem lemma311_conjugates_eq_inv_of_fixedPoint_free_involution
    {G : Type u} [Group G] (F : Subgroup G) [F.Normal]
    (hFcomm : IsMulCommutative F) {z : G} (hz : IsInvolution z)
    (hfixedFree : F ⊓ Subgroup.centralizer ({z} : Set G) = ⊥) :
    ∀ x : G, x ∈ F → z * x * z⁻¹ = x⁻¹ := by
  intro x hx
  let d : G := x * (z * x * z⁻¹)
  have hzxF : z * x * z⁻¹ ∈ F := by
    exact (inferInstance : F.Normal).conj_mem x hx z
  have hdF : d ∈ F := F.mul_mem hx hzxF
  have hcommF : ∀ a b : G, a ∈ F → b ∈ F → a * b = b * a := by
    intro a b ha hb
    let : IsMulCommutative F := hFcomm
    exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : F) ⟨b, hb⟩)
  have hdFix : z * d * z⁻¹ = d := by
    dsimp [d]
    have hz2 : z * z = 1 := by
      simpa [pow_two] using hz.sq_eq_one
    have hxx : x * (z * x * z⁻¹) = (z * x * z⁻¹) * x :=
      hcommF x (z * x * z⁻¹) hx hzxF
    calc
      z * (x * (z * x * z⁻¹)) * z⁻¹ =
          z * ((z * x * z⁻¹) * x) * z⁻¹ := by rw [hxx]
      _ = x * (z * x * z⁻¹) := by
        rw [hz.inv_eq_self]
        calc
          z * (z * x * z * x) * z =
              (z * z) * x * (z * x * z) := by group
          _ = x * (z * x * z) := by rw [hz2]; simp
  have hdC : d ∈ Subgroup.centralizer ({z} : Set G) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have hmul := congrArg (fun t : G => t * z) hdFix
    show d * z = z * d
    rw [← hmul]
    group
  have hdBot : d ∈ F ⊓ Subgroup.centralizer ({z} : Set G) := ⟨hdF, hdC⟩
  have hdOne : d = 1 := by
    rw [hfixedFree] at hdBot
    exact hdBot
  dsimp [d] at hdOne
  have hxEq : x = (z * x * z⁻¹)⁻¹ := mul_eq_one_iff_eq_inv.mp hdOne
  simpa using (congrArg Inv.inv hxEq).symm

end CFSG.BenderSuzuki

namespace CFSG.RankThree.PartTwo.Sec13.KF135Chev2

public theorem card_galoisField_two {n : ℕ} (hn : n ≠ 0) : Nat.card (GaloisField 2 n) = 2 ^ n :=
  GaloisField.card 2 n hn

end CFSG.RankThree.PartTwo.Sec13.KF135Chev2

namespace CFSG.Quasithin.H11
open scoped Matrix MatrixGroups
variable {F : Type} [Field F] [Finite F] [CharP F 2]

public theorem isCyclic_ringEquiv : IsCyclic (F ≃+* F) := by
  have : Fintype F := Fintype.ofFinite F
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  let e : (F ≃+* F) ≃* (F ≃ₐ[ZMod 2] F) :=
    { toFun := fun sigma => AlgEquiv.ofCommutes (e := sigma) (by
        intro x
        have h : (sigma.toRingHom.comp (algebraMap (ZMod 2) F) : ZMod 2 →+* F) =
            algebraMap (ZMod 2) F := RingHom.ext_zmod _ _
        exact DFunLike.congr_fun h x)
      invFun := fun sigma => sigma.toRingEquiv
      left_inv := by intro sigma; ext x; rfl
      right_inv := by intro sigma; ext x; rfl
      map_mul' := by intro sigma tau; ext x; rfl }
  exact e.isCyclic.mpr inferInstance

end CFSG.Quasithin.H11

namespace CFSG.ComponentClassification.TBLit.L34P

public theorem card_galoisField {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    Nat.card (GaloisField p n) = p ^ n :=
  GaloisField.card p n hn.ne'

end CFSG.ComponentClassification.TBLit.L34P
