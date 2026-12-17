module

public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Computability.Reduce
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.BEq
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Int.Package
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.List.Lemmas
public import Init.Data.List.Range
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Package
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Order.PackageFactories
public import Init.Data.Zero
public import Init.GrindInstances.Ring.Nat
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Lean.Elab.Tactic.Omega.MinNatAbs
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.NormNum.Prime

/-!
# Supplementary lemmas for `Mathlib.Algebra.Field.ZMod`

Lemmas about notions from `Mathlib.Algebra.Field.ZMod` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_eq_pow_ringChar (K : Type) [Field K] [Finite K] :
    ∃ e : ℕ, 1 ≤ e ∧ Nat.card K = ringChar K ^ e := by
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨n, -, hn⟩ := FiniteField.card K (ringChar K)
  exact ⟨(n : ℕ), n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem card_ne_three_of_charTwo (K : Type) [Field K] [Finite K] [CharP K 2] :
    Nat.card K ≠ 3 := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨f, -, hcard⟩ := FiniteField.card K 2
  rw [Nat.card_eq_fintype_card, hcard]
  intro h
  have h3 : 2 ^ (f : ℕ) % 2 = 1 := by rw [h]
  rw [Nat.pow_mod, Nat.mod_self, zero_pow f.ne_zero] at h3
  exact absurd h3 (by norm_num)

theorem card_ringEquiv_eq {K : Type} [Field K] [Finite K] {p f : ℕ} (hp : p.Prime)
    (hK : Nat.card K = p ^ f) : Nat.card (K ≃+* K) = f := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype K := Fintype.ofFinite K
  have hKF : Fintype.card K = p ^ f := by rw [← Nat.card_eq_fintype_card]; exact hK
  have : CharP K p := charP_of_card_eq_prime_pow hKF
  let : Algebra (ZMod p) K := ZMod.algebra K p
  let e : (K ≃+* K) ≃ (K ≃ₐ[ZMod p] K) :=
    { toFun := fun σ => AlgEquiv.ofCommutes (e := σ) (by
        intro x
        have h : (σ.toRingHom.comp (algebraMap (ZMod p) K) : ZMod p →+* K) =
            algebraMap (ZMod p) K := RingHom.ext_zmod _ _
        exact DFunLike.congr_fun h x)
      invFun := fun σ => σ.toRingEquiv
      left_inv := fun σ => by ext x; rfl
      right_inv := fun σ => by ext x; rfl }
  rw [Nat.card_congr e, IsGalois.card_aut_eq_finrank]
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := K)
  rw [hK, Nat.card_zmod] at h1
  exact (Nat.pow_right_injective hp.two_le h1).symm

theorem castBool_xor_and (a b c : Bool) : ((if (a ^^ (b && c)) then 1 else 0) : ZMod 2) =
    (if a then 1 else 0) + (if b then 1 else 0) * (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem cast_and (a b : Bool) : (((a && b).toNat : ℕ) : ZMod 2) = a.toNat * b.toNat := by
  cases a <;> cases b <;> decide

theorem chTrip_cube : ∀ x : Multiplicative (ZMod 3 × ZMod 3 × ZMod 3), x ^ 3 = 1 := by decide

theorem charP_five_of_card {F : Type} [Field F] [Finite F] {m : ℕ}
    (h : Nat.card F = 5 ^ m) : CharP F 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have := Fintype.ofFinite F
  exact charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card]; exact h)

theorem charP_three_of_card {F : Type} [Field F] [Finite F] {n : ℕ}
    (hF : Nat.card F = 3 ^ n) : CharP F 3 := by
  have := Fintype.ofFinite F
  obtain ⟨p, hp, m, hpp, hm⟩ := FiniteField.card' F
  rw [Nat.card_eq_fintype_card] at hF
  have hdvd : p ∣ 3 ^ n := by
    rw [← hF, hm]
    exact dvd_pow_self p m.ne_zero
  have hp3 : p = 3 :=
    (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow hdvd)
  subst hp3
  exact hp

theorem charP_two_of_card_eight {K : Type} [Field K] [Finite K] (hK : Nat.card K = 8) :
    CharP K 2 := by
  have := Fintype.ofFinite K
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' K
  have hpn : p ^ (n : ℕ) = 2 ^ 3 := by
    rw [← hcard, ← Nat.card_eq_fintype_card, hK]
    norm_num
  have hp2 : p = 2 := by
    have hdvd : p ∣ 2 ^ 3 := by
      rw [← hpn]
      exact dvd_pow_self p (PNat.ne_zero n)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hdvd)
  subst hp2
  exact hchar

theorem charP_two_of_card_four_B42 {F : Type} [Field F] (hF : Nat.card F = 4) : CharP F 2 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype F := Fintype.ofFinite F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact charP_of_card_eq_prime_pow (p := 2) (f := 2)
    (by rw [← Nat.card_eq_fintype_card, hF]; norm_num)

theorem charP_two_of_card_sixtyfour {K : Type} [Field K] [Finite K] (hK : Nat.card K = 64) : CharP K 2 := by
  have : Fintype K := Fintype.ofFinite K
  have hp : CharP K (ringChar K) := ringChar.charP K
  obtain ⟨n, hpr, hcard⟩ := FiniteField.card K (ringChar K)
  have hK' : Fintype.card K = 64 := by rw [← Nat.card_eq_fintype_card]; exact hK
  rw [hK'] at hcard
  have hdvd : ringChar K ∣ 2 ^ 6 := by
    rw [show (2 : ℕ) ^ 6 = 64 by norm_num, hcard]
    exact dvd_pow_self _ n.ne_zero
  have h2 : ringChar K = 2 :=
    (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1 (hpr.dvd_of_dvd_pow hdvd)
  rw [h2] at hp
  exact hp

theorem charP_two_of_two_dvd_card (F : Type) [Field F] [Finite F] (h : 2 ∣ Nat.card F) :
    CharP F 2 := by
  have := Fintype.ofFinite F
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  rw [Nat.card_eq_fintype_card, hn] at h
  have h2 : 2 ∣ ringChar F := Nat.prime_two.dvd_of_dvd_pow h
  have hr : ringChar F = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2).symm
  rw [← hr]
  infer_instance

theorem char_ne_two_of_odd_card {K : Type*} [Field K] [Finite K] (hK : Odd (Nat.card K)) :
    ringChar K ≠ 2 := by
  have : Fintype K := Fintype.ofFinite K
  intro h
  have h2 := (FiniteField.even_card_iff_char_two (F := K)).1 h
  rw [Nat.card_eq_fintype_card] at hK
  rw [Nat.odd_iff] at hK
  omega

theorem cube_one : ∀ r : ZMod 3, r ^ 3 = 1 → r = 1 := by decide

theorem cube_root_of_orderOf_eq_three {L : Type} [Field L] {ζ : Lˣ} (hζ : orderOf ζ = 3) :
    (ζ : L) ^ 2 + (ζ : L) + 1 = 0 ∧ (ζ : L) ≠ 1 := by
  have hζ1 : (ζ : L) ≠ 1 := fun h => by
    have : ζ = 1 := Units.ext h
    rw [this, orderOf_one] at hζ
    omega
  refine ⟨?_, hζ1⟩
  have h3 : (ζ : L) ^ 3 = 1 := by
    have := pow_orderOf_eq_one ζ
    rw [hζ] at this
    exact congrArg Units.val this |>.trans (by simp)
  have h0 : ((ζ : L) - 1) * ((ζ : L) ^ 2 + (ζ : L) + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hζ1)

theorem decide_add_eq_one : ∀ a b : ZMod 2,
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  decide

theorem eq_of_cast_eq {a b : Bool} (h : ((a.toNat : ℕ) : ZMod 2) = b.toNat) : a = b := by
  revert h
  cases a <;> cases b <;> decide

theorem eq_of_eq_zero_iff : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by
  decide

theorem eq_of_ne_one : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a = b := by decide

theorem eq_one_of_isUnit_zmod_two {x : ZMod 2} (h : IsUnit x) : x = 1 := by
  fin_cases x
  · exact absurd h not_isUnit_zero
  · rfl

theorem exists_charP_card (K : Type) [Field K] [Finite K] :
    ∃ l f : ℕ, l.Prime ∧ CharP K l ∧ 1 ≤ f ∧ Nat.card K = l ^ f := by
  have := Fintype.ofFinite K
  obtain ⟨l, hchar, n, hl, hcard⟩ := FiniteField.card' K
  refine ⟨l, (n : ℕ), hl, hchar, n.pos, ?_⟩
  rw [Nat.card_eq_fintype_card, hcard]

theorem exists_char_pow_of_sq {F : Type} [Field F] [Finite F] {q : ℕ} (hF : Nat.card F = q ^ 2) :
    ∃ p f : ℕ, p.Prime ∧ q = p ^ f := by
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = q ^ 2 := by rw [← hF, Nat.card_eq_fintype_card]
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  have hdvd : q ∣ (ringChar F) ^ (n : ℕ) := by
    rw [← hn, hcard]
    exact Dvd.intro_left q (by ring)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  exact ⟨ringChar F, i, hp, hi⟩

theorem exists_eq_pow_of_pow_three {L : Type} [Field L] {ζ : Lˣ} (hζ : orderOf ζ = 3) {b : Lˣ}
    (hb : b ^ 3 = 1) : ∃ n : ℕ, b = ζ ^ n := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hprim : IsPrimitiveRoot ((ζ : Lˣ) : L) 3 :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2 hζ)
  have hi : ((b : Lˣ) : L) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hb, Units.val_one]
  obtain ⟨n, -, hn⟩ := hprim.eq_pow_of_pow_eq_one hi
  exact ⟨n, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hn.symm)⟩

theorem exists_ne_one_ker {A : Type*} [Group A] [Finite A] {L : Type*} [Field L]
    {p : ℕ} (hp : p.Prime) (hA : Nat.card A = p ^ 2) (χ : A →* Lˣ) (hχ : ∀ a, χ a ^ p = 1) :
    ∃ a : A, a ≠ 1 ∧ χ a = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective χ := (injective_iff_map_eq_one χ).2 fun a ha => by
    by_contra hne
    exact hcon a hne ha
  have hle : Nat.card A ≤ Nat.card (rootsOfUnity p L) :=
    Nat.card_le_card_of_injective (fun a => (⟨χ a, (mem_rootsOfUnity p (χ a)).2 (hχ a)⟩ :
      rootsOfUnity p L)) fun a b hab => hinj (congrArg Subtype.val hab)
  have h2 := card_rootsOfUnity L p
  have hp2 := hp.two_le
  rw [hA] at hle
  nlinarith

theorem exists_ord_three_units (k : Type) [Field k] [Finite k] (hq : Nat.card k % 3 = 1) :
    ∃ ω : kˣ, orderOf ω = 3 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fintype k := Fintype.ofFinite k
  have hcard : Nat.card kˣ = Nat.card k - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]
  have h3 : 3 ∣ Nat.card kˣ := by
    rw [hcard]
    omega
  exact exists_prime_orderOf_dvd_card' 3 h3

theorem exists_unit_orderOf_eq {K : Type} [Field K] [Finite K] {f r : ℕ}
    (hK : Nat.card K = (2 ^ f) ^ 2) (hr : r.Prime) (hrq : r ∣ 2 ^ f + 1) :
    ∃ c : Kˣ, orderOf c = r := by
  have : Fact r.Prime := ⟨hr⟩
  have hcard : Nat.card Kˣ = (2 ^ f) ^ 2 - 1 := by rw [Nat.card_units, hK]
  have hdvd : r ∣ Nat.card Kˣ := by
    rw [hcard]
    have h := Nat.sq_sub_sq (2 ^ f) 1
    rw [one_pow] at h
    rw [h]
    exact dvd_mul_of_dvd_left hrq _
  exact exists_prime_orderOf_dvd_card' r hdvd

theorem exists_unit_orderOf_three {K : Type} [Field K] [Finite K] (h : 3 ∣ Nat.card K - 1) :
    ∃ ω : Kˣ, orderOf ω = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact exists_prime_orderOf_dvd_card' 3 (by rw [Nat.card_units]; exact h)

theorem foldl_dot_zmod (x y : ℕ) (m : ℕ) (init : Bool) :
    (if (List.range m).foldl (fun acc j => acc ^^ (x.testBit j && y.testBit j)) init = true
        then (1 : ZMod 2) else 0) =
      (if init = true then 1 else 0) +
        ∑ j ∈ Finset.range m,
          (if (x.testBit j && y.testBit j) = true then (1 : ZMod 2) else 0) := by
  induction m with
  | zero => cases init <;> simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ← add_assoc, ← ih]
    generalize (List.range m).foldl (fun acc j => acc ^^ (x.testBit j && y.testBit j)) init = b
    cases b <;> cases x.testBit m <;> cases y.testBit m <;> decide

theorem fong_eq_two_of_prime_dvd_card {F : Type} [Field F] [Finite F] [CharP F 2] {p : ℕ}
    (hp : p.Prime) (hpF : p ∣ Nat.card F) : p = 2 := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  rw [← Nat.card_eq_fintype_card] at hn
  rw [hn] at hpF
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpF)

theorem four_sum_eq_one :
    ∀ d : ZMod 3, ((((1 : ZMod 3) + d) + d) + d) + d = 1 → d = 0 := by
  decide

theorem ite_and_zmod (a b : Bool) :
    ((if a then (1 : ZMod 2) else 0) * if b then 1 else 0) = if (a && b) then 1 else 0 := by
  cases a <;> cases b <;> decide

theorem ite_inj : ∀ a b : Bool,
    ((if a then 1 else 0 : ZMod 2) = if b then 1 else 0) → a = b := by decide

theorem ite_xor_zmod (p q : Bool) :
    ((if p then 1 else 0 : ZMod 2) + if q then 1 else 0) = if (p ^^ q) then 1 else 0 := by
  cases p <;> cases q <;> decide

theorem kaGf_exists_omega {F₀ : Type} [Field F₀] [Finite F₀] {q : ℕ} (hcard : Nat.card F₀ = q ^ 2)
    (hq : 2 ≤ q) : ∃ ζ : F₀, orderOf ζ = q + 1 := by
  have : Fintype F₀ := Fintype.ofFinite F₀
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := F₀ˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcard]
  have hdvd : q - 1 ∣ orderOf g := by
    rw [hord]
    exact ⟨q + 1, by
      have : q ^ 2 - 1 = (q - 1) * (q + 1) := by
        have : 1 ≤ q := by omega
        zify [this, show 1 ≤ q ^ 2 by nlinarith]
        ring
      exact this⟩
  have h1 : orderOf (g ^ (q - 1)) = q + 1 := by
    rw [orderOf_pow_of_dvd (by omega) hdvd, hord]
    have : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      have : 1 ≤ q := by omega
      zify [this, show 1 ≤ q ^ 2 by nlinarith]
      ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  exact ⟨((g ^ (q - 1) : F₀ˣ) : F₀), by rw [orderOf_units, h1]⟩

theorem kd291_aux_T4U_chi {p : ℕ} (hp : p.Prime) {K : Type} [Field K] [Finite K]
    (hpK : p ∣ Nat.card K - 1) :
    ∃ χ : Multiplicative (ZMod p) →* Kˣ, Function.Injective χ := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) p (by rwa [Nat.card_units])
  have hprimU : IsPrimitiveRoot ζ p := by
    rw [← hζ]
    exact IsPrimitiveRoot.orderOf ζ
  exact ⟨(Subgroup.zpowers ζ).subtype.comp
    (AddEquiv.toMultiplicativeLeft hprimU.zmodEquivZPowers).toMonoidHom,
    Subtype.val_injective.comp (AddEquiv.toMultiplicativeLeft hprimU.zmodEquivZPowers).injective⟩

theorem kl_nonempty_ringEquiv {F : Type} [Field F] (h : Nat.card F = 3) : Nonempty (F ≃+* ZMod 3) := by
  have hfin : Finite F := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  have : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = Fintype.card (ZMod 3) := by
    rw [← Nat.card_eq_fintype_card, h, ZMod.card]
  exact ⟨FiniteField.ringEquivOfCardEq hc⟩

theorem lbid4_three_ne_zero {K : Type} [Field K] [Finite K] {p f : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hK : Nat.card K = p ^ f) : (3 : K) ≠ 0 := by
  intro h
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hpr, hcard⟩ := FiniteField.card K (ringChar K)
  have hdvd : ringChar K ∣ 3 := by
    have h' : ((3 : ℕ) : K) = 0 := by exact_mod_cast h
    exact (ringChar.spec K 3).mp h'
  have h3 : ringChar K = 3 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp hdvd
  rw [h3] at hcard
  have hc : 3 ∣ p ^ f := by
    rw [← hK, Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self 3 n.ne_zero
  exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow hc)).symm

theorem levTwoS2b_intCast_eq_zero_of_abs_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℤ}
    (hm : m = -2 ∨ m = 0 ∨ m = 2) (h : (m : ZMod p) = 0) : m = 0 := by
  rcases hm with rfl | rfl | rfl
  · exfalso
    have hdvd_int : (p : ℤ) ∣ -2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h
    have hdvd_int2 : (p : ℤ) ∣ 2 := dvd_neg.mp hdvd_int
    have hdvd : p ∣ 2 := by exact_mod_cast hdvd_int2
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  · rfl
  · exfalso
    have hdvd_int : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h
    have hdvd : p ∣ 2 := by exact_mod_cast hdvd_int
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega

theorem mixedParity_zero_iff : ∀ s t : ZMod 2, s + t = 0 ↔ s = t := by decide

theorem mul_two_cases : ∀ x : Multiplicative (ZMod 2),
    x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 1 := by decide

theorem multiplicative_zmod_two_sq : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := by decide

theorem natCast_ne_zero_of_two {p : ℕ} [Fact p.Prime] (hp : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have := Int.le_of_dvd (by norm_num) h'
  omega

theorem nonempty_mulEquiv_klein {E : Type*} [Group E] (h4 : Nat.card E = 4)
    (h2 : ∀ e : E, e ^ 2 = 1) :
    Nonempty (E ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have hexp : Monoid.exponent E = 2 := by
    have hdvd : Monoid.exponent E ∣ 2 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exfalso
      have hone : ∀ x : E, x = 1 := fun x => by
        have hx := Monoid.pow_exponent_eq_one x
        rwa [h, pow_one] at hx
      have hsub : Subsingleton E := ⟨fun a b => by rw [hone a, hone b]⟩
      have := Nat.card_of_subsingleton (1 : E)
      omega
    · exact h
  have : IsKleinFour E := ⟨h4, hexp⟩
  obtain ⟨e⟩ : Nonempty (E ≃* Multiplicative (ZMod 2 × ZMod 2)) := IsKleinFour.nonempty_mulEquiv
  exact ⟨e.trans (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2))⟩

theorem not_dvd_card_of_charTwo {L : Type} [Field L] [Finite L] [CharP L 2] {r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) : ¬ r ∣ Nat.card L := by
  have : Fintype L := Fintype.ofFinite L
  obtain ⟨m, -, hm⟩ := FiniteField.card L 2
  rw [Nat.card_eq_fintype_card, hm]
  exact fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))

theorem not_three_dvd_card {K : Type} [Field K] [Finite K] (h : ringChar K ≠ 3) :
    ¬ 3 ∣ Nat.card K := by
  intro h3
  have := Fintype.ofFinite K
  obtain ⟨n, hp, hcard⟩ := FiniteField.card K (ringChar K)
  rw [Nat.card_eq_fintype_card, hcard] at h3
  have h3p : 3 ∣ ringChar K := Nat.prime_three.dvd_of_dvd_pow h3
  exact h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm

theorem odd_card_and_three_le {K : Type*} [Field K] [Finite K]
    (hK : ringChar K ≠ 2) : Odd (Nat.card K) ∧ 3 ≤ Nat.card K := by
  have := Fintype.ofFinite K
  have h1 := FiniteField.odd_card_of_char_ne_two hK
  have h2 : 1 < Nat.card K := Finite.one_lt_card
  rw [Nat.card_eq_fintype_card] at h2 ⊢
  exact ⟨Nat.odd_iff.mpr h1, by omega⟩

theorem odd_card_units {F : Type} [Field F] [Finite F] [CharP F 2] :
    Odd (Nat.card Fˣ) := by
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨k, -, hk⟩ := FiniteField.card F 2
  rw [Nat.card_units, Nat.card_eq_fintype_card, hk]
  obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) = j + 1 := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
  rw [hj, pow_succ]
  have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  exact ⟨2 ^ j - 1, by omega⟩

theorem odd_cast_zmod_two {n : ℕ} (h : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := h
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast
  rw [h2]
  simp

theorem omHirr {K : Type} [Field K] [Finite K] [CharP K 2]
    (hK : Nat.card K = 2) (s : K) : s ^ 2 + 1 * s + 1 ≠ 0 := by
  have := Fintype.ofFinite K
  have h := FiniteField.pow_card s
  rw [Fintype.card_eq_nat_card, hK] at h
  rw [h, one_mul, CharTwo.add_self_eq_zero, zero_add]
  exact one_ne_zero

theorem one_add_eq_one : ∀ d : ZMod 3, (1 : ZMod 3) + d = 1 → d = 0 := by decide

theorem one_add_one_zmod_two : (1 : ZMod 2) + 1 = 0 := rfl

theorem one_add_two_eq_one : ∀ d : ZMod 3, ((1 : ZMod 3) + d) + d = 1 → d = 0 := by
  decide

theorem orderOf_natCast_mod_three_of_two {q : ℕ} (h : q % 3 = 2) :
    orderOf (q : ZMod 3) = 2 := by
  rw [← ZMod.natCast_mod, h]
  exact orderOf_eq_prime (p := 2) (by decide) (by decide)

theorem orderOf_two_zmod_three : orderOf (2 : ZMod 3) = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m
  decide

theorem orth_even_card (K : Type) [Field K] [Finite K] [CharP K 2] : Even (Nat.card K) := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, -, hn⟩ := FiniteField.card K 2
  rw [Nat.card_eq_fintype_card, hn]
  exact (Nat.even_pow.mpr ⟨even_two, PNat.ne_zero n⟩)

theorem phi6_of_orderOf {p : ℕ} [Fact p.Prime] {r : ZMod p}
    (he : orderOf r = 6) : r ^ 2 - r + 1 = 0 := by
  have h6 : r ^ 6 = 1 := by
    rw [← he]
    exact pow_orderOf_eq_one _
  have hne : ∀ m : ℕ, 0 < m → m < 6 → r ^ m ≠ 1 := fun m hm hm6 h => by
    have h1 := orderOf_dvd_of_pow_eq_one h
    rw [he] at h1
    have h2 := Nat.le_of_dvd hm h1
    omega
  have h3 : r ^ 3 + 1 = 0 := by
    have h : (r ^ 3 - 1) * (r ^ 3 + 1) = 0 := by linear_combination h6
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (hne 3 (by norm_num) (by norm_num)))
  have hr1 : r + 1 ≠ 0 := fun h =>
    hne 2 (by norm_num) (by norm_num) (by linear_combination (r - 1) * h)
  have h2 : (r + 1) * (r ^ 2 - r + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.1 h2).resolve_left hr1

theorem pks_two_ne_zero (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h
  have hpgt : 2 < p := by omega
  exact Nat.not_dvd_of_pos_of_lt (by norm_num) hpgt hdvd

theorem pow_three_eq_one_of_multiplicative_zmod : ∀ m : Multiplicative (ZMod 3), m ^ 3 = 1 := by decide

theorem pow_three_mult {ι : Type*} (x : Multiplicative (ι → ZMod 3)) : x ^ 3 = 1 := by
  apply Multiplicative.toAdd.injective
  funext k
  rw [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]

theorem pow_val_add3 {G : Type*} [Monoid G] {x : G} (hx : x ^ 3 = 1) (m n : ZMod 3) :
    x ^ (m + n).val = x ^ m.val * x ^ n.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (m.val + n.val) 3, pow_add, pow_mul, hx, one_pow, one_mul]

theorem q_mod_three (a : ℕ) : ((2 ^ (2 * a + 1) : ℕ) : ZMod 3) = 2 := by
  push_cast
  rw [pow_succ, pow_mul]
  have : (2 : ZMod 3) ^ 2 = 1 := by decide
  rw [this, one_pow, one_mul]

theorem quat_two_mul_eq_zero : ∀ a : ZMod 3, 2 * a = 0 → a = 0 := by decide

theorem rc_cast_inj {a b : ℕ} (ha : a < 3) (hb : b < 3)
    (h : (a : ZMod 3) = (b : ZMod 3)) : a = b := by
  interval_cases a <;> interval_cases b <;> first | rfl | exact absurd h (by decide)

theorem ringChar_eq_of_card {K : Type} [Field K] [Finite K] {ℓ f : ℕ} (hℓ : ℓ.Prime)
    (hK : Nat.card K = ℓ ^ f) : ringChar K = ℓ := by
  have := Fintype.ofFinite K
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : CharP K ℓ := charP_of_card_eq_prime_pow (f := f) (by rw [← Nat.card_eq_fintype_card, hK])
  exact ringChar.eq K ℓ

theorem ringChar_ne_three_of_not_dvd {K : Type} [Field K] [Finite K]
    (h : ¬ 3 ∣ Nat.card K) : ringChar K ≠ 3 := by
  classical
  intro h3
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, -, hn⟩ := FiniteField.card K (ringChar K)
  apply h
  rw [Nat.card_eq_fintype_card, hn, h3]
  exact dvd_pow_self 3 n.ne_zero

theorem ringChar_ne_two_of_card {F : Type} [Field F] [Finite F] {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hcard : Nat.card F = p ^ f) : ringChar F ≠ 2 := by
  have := Fintype.ofFinite F
  have : Fact p.Prime := ⟨hp⟩
  have hc : CharP F p := charP_of_card_eq_prime_pow (f := f) (by rw [← Nat.card_eq_fintype_card, hcard])
  rw [ringChar.eq F p]
  exact hp2

theorem ringChar_ne_two_of_card_mod {F : Type} [Field F] [Finite F] (hF4 : Nat.card F % 4 = 3) :
    ringChar F ≠ 2 := fun h => by
  have := Fintype.ofFinite F
  have hr := FiniteField.even_card_of_char_two h
  rw [← Nat.card_eq_fintype_card] at hr
  omega

theorem ringChar_ne_two_of_odd_card (F : Type) [Field F] [Finite F] (hodd : Odd (Nat.card F)) :
    ringChar F ≠ 2 := by
  intro h
  have hc : CharP F 2 := h ▸ ringChar.charP F
  have := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  have : Even (Nat.card F) := by
    rw [Nat.card_eq_fintype_card, hn]
    exact Nat.even_pow.2 ⟨even_two, PNat.ne_zero n⟩
  exact (Nat.not_even_iff_odd.2 hodd) this

theorem sign_sq {ε : ZMod 3} (h : ε ≠ 0) : ε * ε = 1 := by
  revert ε
  decide

theorem sub_eq_add2 (a b : Fin 24 → ZMod 2) : a - b = a + b := by
  funext j
  simp only [Pi.sub_apply, Pi.add_apply]
  generalize a j = x
  generalize b j = y
  revert x y
  decide

theorem three_eq_zero : (3 : ZMod 3) = 0 := by decide

theorem three_le_orderOf_two {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    3 ≤ orderOf (2 : ZMod p) := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < orderOf (2 : ZMod p) := by
    refine orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨p - 1, by omega, ?_⟩)
    refine ZMod.pow_card_sub_one_eq_one ?_
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h1 : (2 : ZMod p) ^ orderOf (2 : ZMod p) = 1 := pow_orderOf_eq_one _
  interval_cases h : orderOf (2 : ZMod p)
  · have h' : ((2 - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by norm_num), Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
      simpa using h1
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  · have h' : ((4 - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by norm_num), Nat.cast_one, sub_eq_zero]
      have : (2 : ZMod p) ^ 2 = 4 := by norm_num
      rw [this] at h1
      exact_mod_cast h1
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega

theorem three_smul_V3 : ∀ x : Fin 3 → ZMod 3, 3 • x = 0 := by decide

theorem three_sum_eq_one : ∀ c d : ZMod 3, ((c + d) + d) + d = 1 → c = 1 := by
  decide

theorem two_add_self : ∀ c : ZMod 2, c + c = 0 := by decide

theorem two_ne_zero_of_five_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem units_three : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide

theorem units_zmod_two_eq_one : ∀ u : (ZMod 2)ˣ, u = 1 := by decide

theorem val_one2 : (1 : ZMod 2).val = 1 := rfl

theorem val_one3 : (1 : ZMod 3).val = 1 := rfl

theorem val_two3 : (2 : ZMod 3).val = 2 := rfl

theorem val_zero2 : (0 : ZMod 2).val = 0 := rfl

theorem word_add_self (x : Fin 24 → ZMod 2) : x + x = 0 := by
  funext j
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this (x j)

theorem zmod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b
  decide

theorem zmod2_mul_self : ∀ a : ZMod 2, a * a = a := by decide

theorem zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by revert x y; decide

theorem zmod3_val_add_one (a : ZMod 3) : (a + 1).val = (a.val + 1) % 3 := by
  revert a; decide

theorem zmodTwo_ringEquiv_apply (σ : ZMod 2 ≃+* ZMod 2) (x : ZMod 2) : σ x = x := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases h x with rfl | rfl
  · exact map_zero σ
  · exact map_one σ

theorem zmod_three_cases_sub (i j l : ZMod 3) (h : i ≠ j) :
    l = i ∨ l = j ∨ l = j + (j - i) := by
  revert i j l
  decide

theorem zmod_three_mul_self_add_one_ne_zero : ∀ c : ZMod 3, c * c + 1 ≠ 0 := by decide

theorem zmod_three_pow_pow (x : ZMod 3) (r : ℕ) : x ^ 3 ^ r = x := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ZMod.pow_card_pow x

theorem zmod_two_eq_of_add : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

theorem zmod_two_swap : ∀ a b c : ZMod 2, a = b + c → b = a + c := by decide

theorem zmod_two_two : (2 : ZMod 2) = 0 := rfl

theorem zpow_eq_of_emod_three {K : Type} [Field K] (ω : Kˣ) (hω : orderOf ω = 3) (m n : ℤ)
    (h : m % 3 = n % 3) : ω ^ m = ω ^ n := by
  have h3 : ω ^ (3 : ℤ) = 1 := by
    rw [zpow_ofNat, ← hω, pow_orderOf_eq_one]
  have hmn : m = n + 3 * ((m - n) / 3) := by omega
  rw [hmn, zpow_add, zpow_mul, h3, one_zpow, mul_one]

theorem zpow_eq_zpow_iff_dvd {K : Type} [Field K] {ζ : Kˣ} {p : ℕ}
    (hζ : orderOf ζ = p) (x y : ℤ) :
    ζ ^ x = ζ ^ y ↔ (p : ℤ) ∣ x - y := by
  rw [← hζ, orderOf_dvd_iff_zpow_eq_one, zpow_sub, ← div_eq_mul_inv]
  exact div_eq_one.symm

section

open Finset
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem five_nsmul (v : V) : (5 : ℕ) • v = v := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), show ((5 : ℕ) : ZMod 2) = 1 from rfl, one_smul]

end

section

open Matrix
variable {F : Type} [Field F]

end

section

open Matrix
variable {K : Type*} [Field K]

theorem two_dvd_natCard [Finite K] [CharP K 2] : 2 ∣ Nat.card K := by
  let := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact (CharP.cast_eq_zero_iff K 2 _).1 (Nat.cast_card_eq_zero K)

end

section

open Matrix
variable {K : Type} [Field K]

theorem exists_orderOf_nine [Finite K] (h : 9 ∣ Nat.card K - 1) : ∃ ω : Kˣ, orderOf ω = 9 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hgo : orderOf g = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  have hcard : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  refine ⟨g ^ (orderOf g / 9), orderOf_pow_orderOf_div ?_ ?_⟩
  · rw [hgo]; exact Nat.card_pos.ne'
  · rw [hgo, hcard]; exact h

end

section

open Module
variable {K : Type} [Field K]

theorem three_ne_zero_of_card_eq [Finite K] {r f : ℕ} [Fact r.Prime] (hq : Nat.card K = r ^ f)
    (hr : r ≠ 3) : (3 : K) ≠ 0 := by
  have := Fintype.ofFinite K
  have hq' : Fintype.card K = r ^ f := by rw [← Nat.card_eq_fintype_card]; exact hq
  have : CharP K r := charP_of_card_eq_prime_pow hq'
  intro h3
  have hdvd : r ∣ 3 := (CharP.cast_eq_zero_iff K r 3).mp h3
  exact hr ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp hdvd)

end

section

open Module
variable {K : Type} [Field K] [Finite K]

theorem not_dvd_card_of_ne_zero {p : ℕ} (hp : p.Prime) (hpK : (p : K) ≠ 0) :
    ¬ p ∣ Nat.card K := by
  intro h
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨c, hc, m, hcp, hcard⟩ := FiniteField.card' K
  have := hc
  rw [Nat.card_eq_fintype_card, hcard] at h
  have hpc : p = c := (Nat.prime_dvd_prime_iff_eq hp hcp).mp (hp.dvd_of_dvd_pow h)
  apply hpK
  rw [hpc]
  exact CharP.cast_eq_zero K c

end

section

open Module
variable {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]

end

section

open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem add_add_self (x y : V) : x + y + y = x := by
  rw [add_assoc, ZModModule.add_self, add_zero]

theorem f2_add_self (v : V) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v, show (2 : ZMod 2) = 0 from rfl, zero_smul]

end

section

open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K]

theorem ringEquiv_eq_refl_of_card_prime {q : ℕ} (hq : q.Prime) (hK : Nat.card K = q)
    (σ : K ≃+* K) : σ = RingEquiv.refl K := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = q := by rw [← Nat.card_eq_fintype_card, hK]
  have : CharP K q := charP_of_card_eq_prime hcard
  let f : ZMod q →+* K := ZMod.castHom (dvd_refl q) K
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, ?_⟩
    rw [ZMod.card, hcard]
  have hσf : σ.toRingHom.comp f = f := RingHom.ext_zmod _ _
  ext a
  obtain ⟨b, rfl⟩ := hf.2 a
  exact DFunLike.congr_fun hσf b

end

section

open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K] [CharP K 2]

theorem two_dvd_card : 2 ∣ Nat.card K := by
  have := Fintype.ofFinite K
  obtain ⟨n, -, hn⟩ := FiniteField.card K 2
  rw [Nat.card_eq_fintype_card, hn]
  exact dvd_pow_self 2 n.ne_zero

end

section

open scoped MatrixGroups
variable {p : ℕ} [Fact p.Prime]

theorem two_ne_zero_of_ne_two (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)

end

section

open scoped MatrixGroups Pointwise
variable {F : Type} [Field F]

theorem exists_natCast_eq [Finite F] {p : ℕ} [Fact p.Prime] (hF : Nat.card F = p) :
    ∀ a : F, ∃ n : ℕ, (n : F) = a := by
  have := Fintype.ofFinite F
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let ψ : ZMod p ≃+* F :=
    ZMod.ringEquivOfPrime F Fact.out (by rw [← Nat.card_eq_fintype_card, hF])
  intro a
  refine ⟨(ψ.symm a).val, ?_⟩
  rw [← map_natCast ψ, ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]

end

section

open scoped MatrixGroups commutatorElement
variable {F : Type} [Field F] [Finite F]

theorem charP_three_of_card_nine (hF : Nat.card F = 9) : CharP F 3 := by
  have : Fintype F := Fintype.ofFinite F
  exact charP_of_card_eq_prime_pow (p := 3) (f := 2) (by rw [← Nat.card_eq_fintype_card, hF]; norm_num)

end

section

open scoped Pointwise
variable {G : Type*} [Group G]

theorem pow_val_add_of_pow_three {l : G} (hl : l ^ 3 = 1) (a b : ZMod 3) :
    l ^ (a + b).val = l ^ a.val * l ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hl, pow_add]

end

section

open scoped Pointwise MatrixGroups
variable {K : Type} [Field K] [CharP K 2]

theorem three_dvd_card_sq_sub_one [Finite K] : 3 ∣ Nat.card K ^ 2 - 1 := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨f, hf⟩ : ∃ f : ℕ, Nat.card K = 2 ^ f := by
    obtain ⟨n, -, hn⟩ := FiniteField.card K 2
    exact ⟨n, by rw [Nat.card_eq_fintype_card, hn]⟩
  rw [hf, ← pow_mul, mul_comm, pow_mul]
  have := Nat.sub_one_dvd_pow_sub_one (2 ^ 2) f
  simpa using this

end

section

open scoped commutatorElement
variable {F : Type} [Field F]

theorem card_ne_three [Finite F] [CharP F 2] : Nat.card F ≠ 3 := by
  intro h3
  have : Fintype F := Fintype.ofFinite F
  have h := FiniteField.even_card_iff_char_two.mp (ringChar.eq F 2)
  rw [← Nat.card_eq_fintype_card, h3] at h
  exact absurd h (by decide)

end

section

open scoped commutatorElement
variable {F : Type} [Field F] [Finite F]

theorem odd_card_sub_one [CharP F 2] : Odd (Nat.card F - 1) := by
  have := Fintype.ofFinite F
  obtain ⟨k, -, hk⟩ := FiniteField.card F 2
  rw [Nat.card_eq_fintype_card, hk]
  have h1 : 1 ≤ 2 ^ (k : ℕ) := Nat.one_le_two_pow
  exact Nat.Even.sub_odd h1 (Nat.even_pow.2 ⟨even_two, k.ne_zero⟩) odd_one

end

section

open scoped commutatorElement
variable {K : Type} [Field K] [Finite K] {p : ℕ} [hp : Fact p.Prime]

theorem charP_of_card_prime (hK : Nat.card K = p) : CharP K p := by
  have := Fintype.ofFinite K
  exact charP_of_card_eq_prime_pow (f := 1) (by rw [← Nat.card_eq_fintype_card, hK, pow_one])

end

section

open scoped commutatorElement
variable {P : Type*} [Group P]

theorem zpow_eq_pow_val {x : P} (hx : x ^ 3 = 1) (i : ℤ) : x ^ i = x ^ ((i : ZMod 3).val) := by
  have hx' : x ^ (3 : ℤ) = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast, hx]
  rw [zpow_eq_zpow_emod i hx', ← zpow_natCast, ZMod.val_intCast]
  norm_num

end

section

open scoped commutatorElement
variable {X : Type} [Group X]

theorem pow_val_add_eq {x : X} (hx : x ^ 3 = 1) (a b : ZMod 3) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ hx).symm

end

section

open scoped commutatorElement
variable {m : ℕ}

theorem single_add_single_eq_one {i k j : Fin m} (h : (Pi.single i (1 : ZMod 2) +
    Pi.single k (1 : ZMod 2) : Fin m → ZMod 2) j = 1) : j = i ∨ j = k := by
  by_contra hcon
  push Not at hcon
  simp [hcon.1, hcon.2] at h

end

section

open scoped commutatorElement Matrix
variable {K : Type} [Field K] [Finite K] {m : ℕ}

theorem charP_two_of_card_d4 (hK : Nat.card K = (2 ^ m) ^ 3) : CharP K 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Fintype.ofFinite K
  exact charP_of_card_eq_prime_pow (f := m * 3)
    (by rw [← Nat.card_eq_fintype_card, hK, ← pow_mul])

end

section

variable {F : Type} [Field F]

theorem omega_sq_add {ω : Fˣ} (hω : orderOf ω = 3) :
    (ω : F) ^ 2 + ω + 1 = 0 := by
  have h3 : (ω : F) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hω, pow_orderOf_eq_one, Units.val_one]
  have h1 : (ω : F) - 1 ≠ 0 := by
    intro h
    have : ω = 1 := Units.ext (sub_eq_zero.1 h)
    rw [this, orderOf_one] at hω
    omega
  have : ((ω : F) - 1) * ((ω : F) ^ 2 + ω + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.1 this).resolve_left h1

end

section

variable {F : Type} [Field F] [Finite F] {n : ℕ}

end

section

variable {K : Type} [Field K] [Finite K]

theorem NM_exists_root [CharP K 2] (hK : Nat.card K = 4) : ∃ ω : K, ω ^ 2 + ω + 1 = 0 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hK
  have hlt : ({0, 1} : Finset K).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, hK]
    exact lt_of_le_of_lt Finset.card_le_two (by norm_num)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨hc0, hc1⟩ := hc
  refine ⟨c, ?_⟩
  have h3 : c ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one c hc0
    rwa [hK] at this
  have hm : (c - 1) * (c ^ 2 + c + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.1 hm).resolve_left (sub_ne_zero.2 hc1)

theorem charP_two_of_card_two (hK : Nat.card K = 2) : CharP K 2 := by
  have : Fintype K := Fintype.ofFinite K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card, hK])

theorem exists_card_eq_two_pow_of_four_le [CharP K 2] (h4 : 4 ≤ Nat.card K) :
    ∃ f : ℕ, 2 ≤ f ∧ Nat.card K = 2 ^ f := by
  have := Fintype.ofFinite K
  obtain ⟨n, -, hn⟩ := FiniteField.card K 2
  refine ⟨n, ?_, by rw [Nat.card_eq_fintype_card, hn]⟩
  by_contra hlt
  have : (n : ℕ) = 1 := by have := n.pos; omega
  rw [Nat.card_eq_fintype_card, hn, this] at h4
  omega

theorem mem_zpowers_of_pow_three' {ζ : Kˣ} (hζ : orderOf ζ = 3) (h3 : 3 ∣ Nat.card K - 1)
    {y : Kˣ} (hy : y ^ 3 = 1) : y ∈ Subgroup.zpowers ζ := by
  have hle : Subgroup.zpowers ζ ≤ (powMonoidHom 3 : Kˣ →* Kˣ).ker := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, powMonoidHom_apply, ← hζ]
    exact pow_orderOf_eq_one ζ
  have hcard : Nat.card (powMonoidHom 3 : Kˣ →* Kˣ).ker ≤ Nat.card (Subgroup.zpowers ζ) := by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_eq_right h3,
      Nat.card_zpowers, hζ]
  have := Subgroup.eq_of_le_of_card_ge hle hcard
  rw [this, MonoidHom.mem_ker, powMonoidHom_apply]
  exact hy

end

section

variable {K : Type} [Field K] [Finite K] [CharP K 2]

theorem four_le_card_of_charP_two_ne_two (hK2 : Nat.card K ≠ 2) : 4 ≤ Nat.card K := by
  let : Fintype K := Fintype.ofFinite K
  have hEven : Nat.card K % 2 = 0 := by
    simpa only [Nat.card_eq_fintype_card] using
      FiniteField.even_card_of_char_two (ringChar.eq K 2)
  have hPos : 1 < Nat.card K := Finite.one_lt_card
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hEven
  have hk0 : 0 < k := by omega
  have hk1 : k ≠ 1 := by
    intro h
    apply hK2
    omega
  omega

theorem not_two_dvd_card_sub_one (n : ℕ) : ¬ 2 ∣ Nat.gcd n (Nat.card K - 1) := by
  intro h
  have h2 : 2 ∣ Nat.card K - 1 := h.trans (Nat.gcd_dvd_right _ _)
  have := Fintype.ofFinite K
  obtain ⟨f, hp, hf⟩ := FiniteField.card K 2
  have hK : Nat.card K = 2 ^ (f : ℕ) := by rw [← Nat.card_eq_fintype_card] at hf; exact hf
  have hf1 : 1 ≤ (f : ℕ) := f.pos
  have h2K : 2 ∣ Nat.card K := by rw [hK]; exact dvd_pow_self 2 (by omega)
  have hK1 : 1 ≤ Nat.card K := Nat.card_pos
  omega

end

section

variable {K : Type} [Field K] [Finite K] [CharP K 2] {p : ℕ}

omit [CharP K 2] in
theorem not_dvd_card_sub_one (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ∣ Nat.card K + 1) :
    ¬ p ∣ Nat.card K - 1 := by
  intro h
  have hq : 1 ≤ Nat.card K := Nat.card_pos
  have h2 : p ∣ (Nat.card K + 1) - (Nat.card K - 1) := Nat.dvd_sub hpq h
  have : (Nat.card K + 1) - (Nat.card K - 1) = 2 := by omega
  rw [this] at h2
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)

end

section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

end

section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

end

section

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

end

section

universe u

theorem actorAddEquiv_smul {A : Type} [AddCommGroup A] [Module (ZMod 3) A]
    {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    (ι : A ≃+ V) (c : ZMod 3) (x : A) : ι (c • x) = c • ι x := by
  have hc : c = ((c.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val c).symm
  rw [hc, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

theorem add_self8 (v : Fin 8 → ZMod 2) : v + v = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (v i)

theorem ae8c_e1_zmod2_ne : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide

theorem ae8e_zmod2_alg0 : ∀ a b : ZMod 2, b = a + (a + b) := by decide

theorem aux_irreducible : ∀ s : ZMod 3, s ^ 2 + 0 * s + 1 ≠ 0 := by decide

lemma aux_neg_one_not_isSquare_units : ¬ IsSquare (-1 : (ZMod 3)ˣ) := by decide

theorem aux_units_mul_self (u : (ZMod 3)ˣ) : u * u = 1 := by
  revert u
  decide

theorem bc_of_irred {K : Type} [Field K] (e : K ≃+* ZMod 2) {b c : K}
    (hpoly : ∀ s : K, s ^ 2 + b * s + c ≠ 0) : e b = 1 ∧ e c = 1 := by
  have hpoly' : ∀ t : ZMod 2, t ^ 2 + e b * t + e c ≠ 0 := by
    intro t h0
    apply hpoly (e.symm t)
    apply e.injective
    simpa using h0
  have h0 := hpoly' 0
  have h1 := hpoly' 1
  generalize e b = x at h0 h1 ⊢
  generalize e c = y at h0 h1 ⊢
  revert x y
  decide

theorem bit_sum (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    (if xor (xor (a0 && b0) (a1 && b1)) (xor (a2 && b2) (a3 && b3)) then 1 else 0 : ZMod 2) =
      (if a0 then 1 else 0) * (if b0 then 1 else 0) + (if a1 then 1 else 0) * (if b1 then 1 else 0)
      + (if a2 then 1 else 0) * (if b2 then 1 else 0)
      + (if a3 then 1 else 0) * (if b3 then 1 else 0) := by
  revert a0 a1 a2 a3 b0 b1 b2 b3
  decide +kernel

theorem c2slomqmw5_inv_pow_val {k : Type*} [Field k] {M : ℕ} [NeZero M] {u : k}
    (hu : u ^ M = 1) (_hne : u ≠ 0) (x : ZMod M) : (u⁻¹) ^ x.val = u ^ (-x).val := by
  have h1 : u ^ ((-x).val + x.val) = 1 := by
    have h2 : (((-x).val + x.val : ℕ) : ZMod M) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
    obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h2
    rw [hj, pow_mul, hu, one_pow]
  rw [pow_add] at h1
  rw [inv_pow]
  exact (eq_inv_of_mul_eq_one_left h1).symm

theorem cSideShape_sigma_inv :
    (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide

lemma card_nsmul_eq_self {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {n : ℕ} (hn : Odd n) (v : M) : n • v = v := by
  obtain ⟨m, rfl⟩ := hn
  have h2 : (2 : ℕ) • v = 0 := by
    calc (2 : ℕ) • v = (2 : ZMod 2) • v := (Nat.cast_smul_eq_nsmul (R := ZMod 2) 2 v).symm
      _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
  have h3 : ∀ k : ℕ, (2 * k : ℕ) • v = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, add_nsmul, ih, h2, add_zero]
  rw [add_nsmul, h3 m, one_nsmul, zero_add]

theorem card_sum_eq_zero : Nat.card {y : Fin 5 → ZMod 2 // ∑ i, y i = 0} = 16 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem cent1_two_ne_zero {F : Type} [Field F] [Finite F] {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hF : Nat.card F = p) : (2 : F) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype F := Fintype.ofFinite F
  have hFc : Fintype.card F = p ^ 1 := by rw [pow_one, ← Nat.card_eq_fintype_card, hF]
  let : CharP F p := charP_of_card_eq_prime_pow hFc
  intro h
  have h2 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff F p] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

lemma charP_two_D4 {K : Type} [Field K] [Finite K] {n : ℕ}
    (hK : Nat.card K = 2 ^ n) (hn : n ≠ 0) : CharP K 2 := by
  have h : Nat.card K • (1 : K) = 0 := card_nsmul_eq_zero'
  rw [hK, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at h
  exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero ((pow_eq_zero_iff hn).mp h)

theorem charTwo_of_natCard_eq_two_pow {K : Type} [Field K] {f : ℕ} (hK : Nat.card K = 2 ^ f) :
    CharP K 2 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; positivity)
  let := Fintype.ofFinite K
  exact charP_of_card_eq_prime_pow (p := 2) (f := f) (by rw [← Nat.card_eq_fintype_card, hK])

theorem chv_add_eq_zero_iff_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {w w' : V} :
    w + w' = 0 ↔ w' = w := by
  have h2 : ∀ v : V, v + v = 0 := fun v => by
    rw [← two_smul (ZMod 2) v]
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, zero_smul]
  constructor
  · intro h
    have := eq_neg_of_add_eq_zero_right h
    rw [this, neg_eq_iff_add_eq_zero.mpr (h2 w)]
  · intro h
    rw [h, h2]

theorem coprime_two_card_sub_one {K : Type} [Field K] [Finite K] [CharP K 2] :
    Nat.Coprime 2 (Nat.card K - 1) := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, -, hn⟩ := FiniteField.card K 2
  rw [Nat.card_eq_fintype_card, hn, Nat.coprime_two_left]
  have h2 : Even (2 ^ (n : ℕ)) := (Nat.even_pow' n.ne_zero).2 even_two
  exact Nat.Even.sub_odd Nat.one_le_two_pow h2 odd_one

theorem dagl_zmod_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ b = a := by
  revert a b; decide

theorem deqi_G_card_sumZero : Nat.card {v : Fin 7 → ZMod 2 // ∑ i, v i = 0} = 64 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

lemma det_stdDiagHom_sum (a : Fin 4 → ZMod 3) :
    (∑ j, (a j - ∑ k, a k)) = 0 := by
  decide +revert

lemma dkHH_cast_eq_of_mod_eq {x y : ℕ} (h : x % 3 = y % 3) :
    (x : ZMod 3) = (y : ZMod 3) := (ZMod.natCast_eq_natCast_iff' x y 3).mpr h

lemma dkHH_cast_eq_zero_of_mod_eq {m : ℕ} (h : m % 3 = 0) : (m : ZMod 3) = 0 := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast, h]
  decide

lemma dkHH_mod_eq_of_cast_eq {x y : ℕ} (h : (x : ZMod 3) = (y : ZMod 3)) :
    x % 3 = y % 3 := (ZMod.natCast_eq_natCast_iff' x y 3).mp h

theorem e6TwoLangComp_zmod_mul_val {n : ℕ} (v : Fin n → ZMod 3) (q : ℕ) (i : Fin n) :
    ((((v i).val : ℤ) * (q : ℤ) : ℤ) : ZMod 3) = ((q : ℕ) : ZMod 3) * v i := by
  push_cast
  rw [ZMod.natCast_zmod_val, mul_comm]

theorem e6TwoLangComp_zmod_sum_val {n : ℕ} (v : Fin n → ZMod 3) (γ : Fin n → ℤ) :
    ((∑ k, ((v k).val : ℤ) * γ k : ℤ) : ZMod 3) =
      ∑ k, ((γ k : ℤ) : ZMod 3) * v k := by
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [ZMod.natCast_zmod_val]
  exact mul_comm _ _

theorem e7Lift_two_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')

theorem e8f_map_one {V : Type*} [Group V] {F : V → ZMod 2}
    (hF : ∀ x y, F (x * y) = F x + F y) : F 1 = 0 := by
  have e : F 1 = F 1 + F 1 := by
    have h := hF 1 1
    rwa [mul_one] at h
  have key : ∀ t : ZMod 2, t = t + t → t = 0 := by decide
  exact key _ e

theorem e8f_symm {V : Type*} [Group V] {bf : V → V → ZMod 2}
    (hL : ∀ a a' b : V, bf (a * a') b = bf a b + bf a' b)
    (hR : ∀ a b b' : V, bf a (b * b') = bf a b + bf a b') (halt : ∀ a : V, bf a a = 0)
    (a b : V) : bf a b = bf b a := by
  have h := halt (a * b)
  simp only [hL, hR, halt, zero_add, add_zero] at h
  have key : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
  exact key _ _ h

theorem emod3_iff (z : ℤ) : (z % 3 == 0) = true ↔ ((z : ZMod 3) = 0) := by
  rw [beq_iff_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
  norm_num

theorem eq_of_ne_one_multiplicative {x y : Multiplicative (ZMod 2)} (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
  revert x y; decide

theorem eq_one_of_cube : ∀ y : ZMod 2, y ^ 3 = 1 → y = 1 := by decide

theorem eq_smul_single {n : ℕ} {x : Fin (n + 1) → ZMod 2}
    (h : ∀ k : Fin (n + 1), k ≠ 0 → x k = 0) : x = 0 ∨ x = Pi.single 0 1 := by
  have e : x = x 0 • Pi.single 0 1 := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp
    · rw [h i hi]
      simp [hi]
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (x 0) with h0 | h0
  · left
    rw [e, h0, zero_smul]
  · right
    rw [e, h0, one_smul]

theorem eq_zero_of_fixed_three_cycles (x : Fin 5 → ZMod 2) (hx : ∑ i, x i = 0)
    (h1 : ∀ i, x (((Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 5)) i) = x i)
    (h2 : ∀ i, x (((Equiv.swap 2 3 * Equiv.swap 3 4)⁻¹ : Equiv.Perm (Fin 5)) i) = x i) :
    x = 0 := by
  have key : ∀ y : Fin 5 → ZMod 2, ∑ i, y i = 0 →
      (∀ i, y (((Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 5)) i) = y i) →
      (∀ i, y (((Equiv.swap 2 3 * Equiv.swap 3 4)⁻¹ : Equiv.Perm (Fin 5)) i) = y i) →
      y = 0 := by decide
  exact key x hx h1 h2

theorem evenSp4_three_not_dvd_card (F : Type) [Field F] [Finite F] [CharP F 2] :
    ¬ 3 ∣ Nat.card F := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨m, -, hm⟩ := FiniteField.card F 2
  rw [Nat.card_eq_fintype_card, hm]
  intro h
  have h2 := Nat.prime_three.dvd_of_dvd_pow h
  norm_num at h2

theorem exc_ringChar_two {K : Type} [Field K] [Finite K] {n : ℕ}
    (hK : Nat.card K = 2 ^ n) : ringChar K = 2 := by
  have : Fintype K := Fintype.ofFinite K
  have : CharP K 2 := charP_of_card_eq_prime_pow (f := n) (by rwa [← Nat.card_eq_fintype_card])
  exact ringChar.eq K 2

theorem exists_card_eq_pow_ringChar {K : Type} [Field K] [Finite K] :
    ∃ f : ℕ, 1 ≤ f ∧ (ringChar K).Prime ∧ Nat.card K = ringChar K ^ f := by
  have := Fintype.ofFinite K
  obtain ⟨f, hℓ, hK⟩ := FiniteField.card K (ringChar K)
  exact ⟨f, f.pos, hℓ, by rw [Nat.card_eq_fintype_card, hK]⟩

theorem exists_hom_two_of_not_mem {E : Type} [CommGroup E] [Finite E] (hE : ∀ w : E, w ^ 2 = 1)
    {D : Subgroup E} {c : E} (hc : c ∉ D) :
    ∃ f : E →* Multiplicative (ZMod 2), (∀ d ∈ D, f d = 1) ∧ f c ≠ 1 := by
  let _ : Module (ZMod 2) (Additive E) := AddCommGroup.zmodModule (n := 2) fun x => by
    have := hE (Additive.toMul x)
    apply Additive.toMul.injective
    rw [toMul_nsmul, this, toMul_zero]
  let D' : Submodule (ZMod 2) (Additive E) :=
    { carrier := {x | Additive.toMul x ∈ D}
      add_mem' := fun ha hb => D.mul_mem ha hb
      zero_mem' := D.one_mem
      smul_mem' := fun r x hx => by
        fin_cases r
        · show Additive.toMul ((0 : ZMod 2) • x) ∈ D
          rw [zero_smul]
          exact D.one_mem
        · show Additive.toMul ((1 : ZMod 2) • x) ∈ D
          rw [one_smul]
          exact hx }
  have hc' : Submodule.Quotient.mk (p := D') (Additive.ofMul c) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact hc
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (ZMod 2) (Additive E ⧸ D'),
      φ (Submodule.Quotient.mk (Additive.ofMul c)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc' ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1 hall)
  let f : E →* Multiplicative (ZMod 2) :=
    { toFun := fun w => Multiplicative.ofAdd (φ (D'.mkQ (Additive.ofMul w)))
      map_one' := by
        show Multiplicative.ofAdd (φ (D'.mkQ 0)) = 1
        rw [map_zero, map_zero]
        rfl
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (φ (D'.mkQ (Additive.ofMul a + Additive.ofMul b))) = _
        rw [map_add, map_add, ofAdd_add] }
  refine ⟨f, fun d hd => ?_, fun h1 => hφ ?_⟩
  · have h0 : D'.mkQ (Additive.ofMul d) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hd
    show Multiplicative.ofAdd (φ (D'.mkQ (Additive.ofMul d))) = 1
    rw [h0, map_zero]
    rfl
  · have : Multiplicative.ofAdd (φ (D'.mkQ (Additive.ofMul c))) = 1 := h1
    exact this

theorem exists_ne_zero_sq_ne_one_charTwo {F : Type*} [Field F] [CharP F 2] [Finite F]
    (h : 4 ≤ Nat.card F) : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  have h1 : 1 < Nat.card Fˣ := by
    rw [Nat.card_units]
    omega
  obtain ⟨u, hu⟩ := @exists_ne Fˣ (Finite.one_lt_card_iff_nontrivial.1 h1) 1
  refine ⟨u, u.ne_zero, fun h2 => hu (Units.ext ?_)⟩
  apply frobenius_inj F 2
  simpa [frobenius_def] using h2

lemma exists_pow_two_eq {K : Type} [Field K] [Finite K] [CharP K 2] {q : ℕ}
    (hK : Nat.card K = q ^ 2) : ∃ f : ℕ, q = 2 ^ f := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hn, hcard⟩ := FiniteField.card (K := K) 2
  have hcard' : Nat.card K = 2 ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hcard
  have hq2 : q ^ 2 = 2 ^ (n : ℕ) := by rw [← hK, hcard']
  have hdvd : q ∣ 2 ^ (n : ℕ) := ⟨q, by rw [← pow_two, hq2]⟩
  obtain ⟨f, _, hf⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨f, hf⟩

theorem exists_ringEquiv_zmod_two {F : Type} [Field F] (hF : Nat.card F = 2) :
    Nonempty (F ≃+* ZMod 2) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; norm_num)
  have : Fintype F := Fintype.ofFinite F
  exact ⟨(ZMod.ringEquivOfPrime F Nat.prime_two (by rw [← Nat.card_eq_fintype_card, hF])).symm⟩

theorem exists_ringHom_of_dvd {F D : Type} [Field F] [Field D] [Finite F] [Finite D] [CharP F 2]
    [CharP D 2] {f d : ℕ} (hF : Nat.card F = 2 ^ f) (hD : Nat.card D = 2 ^ d) (hfd : f ∣ d) :
    Nonempty (F →+* D) := by
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  let _ : Algebra (ZMod 2) D := ZMod.algebra D 2
  have : Fintype F := Fintype.ofFinite F
  have : Fintype D := Fintype.ofFinite D
  have hfF : Module.finrank (ZMod 2) F = f := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [ZMod.card, Fintype.card_eq_nat_card, hF] at h
    exact (Nat.pow_right_injective le_rfl h).symm
  have hfD : Module.finrank (ZMod 2) D = d := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := D)
    rw [ZMod.card, Fintype.card_eq_nat_card, hD] at h
    exact (Nat.pow_right_injective le_rfl h).symm
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := F) (L := D)
    (by rw [hfF, hfD]; exact hfd)
  exact ⟨ι.toRingHom⟩

theorem exists_unit_orderOf_eq_lin {K : Type} [Field K] [Finite K] {f p : ℕ}
    (hK : Nat.card K = 2 ^ f) (hp : p.Prime) (hpq : p ∣ 2 ^ f - 1) : ∃ ω : Kˣ, orderOf ω = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hunits : Nat.card Kˣ = Nat.card K - 1 := by
    classical
    have := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have hdvd : p ∣ Nat.card Kˣ := by
    rw [hunits, hK]
    exact hpq
  exact exists_prime_orderOf_dvd_card' p hdvd

theorem f4Graph_exists_coord {L : Type} [Field L] {ω : Lˣ} (hω : orderOf ω = 3) {x : Lˣ}
    (hx : x ^ 3 = 1) : ∃ k : Fin 3, x = ω ^ (k : ℕ) := by
  have hprim : IsPrimitiveRoot (ω : L) 3 :=
    IsPrimitiveRoot.coe_units_iff.2 (hω ▸ IsPrimitiveRoot.orderOf ω)
  have hx' : (x : L) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]
  obtain ⟨k, hk, hkx⟩ := hprim.eq_pow_of_pow_eq_one hx'
  refine ⟨⟨k, hk⟩, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val]
  exact hkx.symm

lemma fk_two_nsmul_eq_neg (a : ZMod 3) : 2 • a = -a := by
  revert a
  decide

open Multiplicative in
theorem frame_pow_three {H : Type*} [Group H] (ι₁ : Multiplicative (Fin 4 → ZMod 3) →* H)
    (s : Fin 4 → ZMod 3) : ι₁ (ofAdd s) ^ 3 = 1 := by
  rw [← map_pow, ← ofAdd_nsmul]
  have h : (3 • s : Fin 4 → ZMod 3) = 0 := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  rw [h, ofAdd_zero, map_one]

lemma fun_add_self_eq_zero (v : Fin 7 → ZMod 2) : v + v = 0 := by
  funext i
  exact (by decide : ∀ x : ZMod 2, x + x = 0) (v i)

theorem g12_add_eq_one_of_ne : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide

lemma gbd_exists_ne_one_of_pow_prime {D K : Type} [Group D] [Field K] [Finite K]
    {p : ℕ} (hp : p.Prime) (hcard : p < Nat.card D) (φ : D →* Kˣ)
    (hpow : ∀ d : D, φ d ^ p = 1) :
    ∃ d : D, d ≠ 1 ∧ φ d = 1 := by
  classical
  have hDfin : Finite D := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype D := Fintype.ofFinite D
  let : Fintype K := Fintype.ofFinite K
  let : Fintype Kˣ := Fintype.ofFinite Kˣ
  have hTcard : Nat.card {x : Kˣ // x ^ p = 1} ≤ p := by
    calc Nat.card {x : Kˣ // x ^ p = 1}
        = Fintype.card {x : Kˣ // x ^ p = 1} := Nat.card_eq_fintype_card
      _ = (Finset.univ.filter (fun x : Kˣ => x ^ p = 1)).card :=
            Fintype.card_subtype _
      _ ≤ p := IsCyclic.card_pow_eq_one_le hp.pos
  by_contra hcon
  have hker : ∀ d : D, φ d = 1 → d = 1 := by
    intro d hd
    by_contra hne
    exact hcon ⟨d, hne, hd⟩
  let Φ : D → {x : Kˣ // x ^ p = 1} := fun d => ⟨φ d, hpow d⟩
  have hinj : Function.Injective Φ := by
    intro a b hab
    have hφ : φ a = φ b := congrArg Subtype.val hab
    have h1 : φ (a * b⁻¹) = 1 := by
      rw [map_mul, hφ]
      simp
    exact mul_inv_eq_one.mp (hker (a * b⁻¹) h1)
  have hle : Nat.card D ≤ Nat.card {x : Kˣ // x ^ p = 1} :=
    Nat.card_le_card_of_injective Φ hinj
  omega

theorem ggKGSpR_dvd_card_sub_one {K : Type} [Field K] {p : ℕ} {ζ : Kˣ}
    (hζo : orderOf ζ = p) : p ∣ Nat.card K - 1 := by
  have h : p ∣ Nat.card Kˣ := by rw [← hζo]; exact orderOf_dvd_natCard ζ
  rwa [Nat.card_units] at h

lemma ggQ2_DW_two_div (x : ZMod 3) (hx : x ≠ 0) : (2 : ZMod 3) / x = -x := by
  revert hx; revert x; decide +kernel

theorem ggQ2ad_four_ne : ((4 : ℤ) : ZMod 3) ≠ 0 := by decide

theorem ggQ2g_E7_two_ne : ((2 : ℤ) : ZMod 3) ≠ 0 := by decide

lemma ggQ2gs_int_eq_of_cast {a b : ℤ} (ha : a = -1 ∨ a = 0) (hb : b = -1 ∨ b = 0)
    (h : (a : ZMod 3) = (b : ZMod 3)) : a = b := by
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;>
    rw [h1, h2] at h ⊢ <;> simp_all

theorem ggQ2mcr_intCast_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {z : ℤ}
    (hz : z = -1 ∨ z = -2) : (z : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  have hdvd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h0
  have hnat : p ∣ z.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  rcases hz with rfl | rfl
  · exact hp.not_dvd_one (by simpa using hnat)
  · have h2 : p ∣ 2 := by simpa using hnat
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)

lemma ggQ2xA_natCast_eq_two {m : ℕ} (h : m % 3 = 2) : (m : ZMod 3) = 2 := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast, h]
  decide

lemma ggQ2xE7c_zmod3_val_mul (x y : ZMod 3) :
    (x * y).val = x.val * y.val % 3 := by
  fin_cases x <;> fin_cases y <;> decide

lemma ggQ2xE7c_zmod3_val_sub (x y : ZMod 3) :
    (x - y).val = (x.val + 3 - y.val) % 3 := by
  fin_cases x <;> fin_cases y <;> decide

lemma ggQ2xFN_alg (a : ZMod 3) (ha : a * a = 1) : 2 * a + a * (a * a) = 0 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination a * ha + a * h3

lemma ggQ2x_coord (a b p q : ZMod 3) :
    a - (2 * p * q) * b = a + (p * q) * b := by
  revert a b p q; decide

lemma ggQ2x_iso_scalar : ∀ r d p q : ZMod 3, d * d = 1 →
    r + d * p * q + d * q * (p + d * p * d) = r := by decide

lemma ggQ2x_mul_ne_neg_one (a b : ZMod 3) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (h : a * b ≠ -1) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exfalso; exact h (by decide)
  · exfalso; exact h (by decide)
  · rfl

lemma ggWAutD_iso_scalar : ∀ r d p q : ZMod 3, d * d = 1 →
    r + p * d * q + q * d * (p + p * d * d) = r := by decide

theorem hdRo7A3ReflAux_neg_two_eq_one : (-2 : ZMod 3) = 1 := by decide

lemma hdRo7CSmallAux_cc_sq {p : ℕ} [Fact p.Prime] {c : ZMod p}
    (h : c = 1 ∨ c = -1) : c * c = 1 := by
  rcases h with h | h <;> rw [h] <;> ring

lemma hdRo7DSmGenAux_two_mul_two : (2 : ZMod 3) * 2 = 1 := by decide

theorem hdRo7SUReduceVAux_neg_two_ne_zero : (-2 : ZMod 3) ≠ 0 := by decide

theorem inv_mul_mul_eq_pow_val {G : Type*} [Group G] {a b z : G} {β : ZMod 2}
    (hβ : a * b = b * a ↔ β = 0) (hc : a⁻¹ * b * a * b⁻¹ = 1 ∨ a⁻¹ * b * a * b⁻¹ = z) :
    a⁻¹ * b * a = z ^ β.val * b := by
  have h2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases h2 β with rfl | rfl
  · rw [ZMod.val_zero, pow_zero, one_mul, mul_assoc, ← hβ.2 rfl, inv_mul_cancel_left]
  · rw [ZMod.val_one, pow_one]
    rcases hc with h | h
    · have e : a⁻¹ * b * a = b := mul_inv_eq_one.1 h
      have hab : a * b = b * a :=
        calc a * b = a * (a⁻¹ * b * a) := by rw [e]
          _ = b * a := by rw [mul_assoc, mul_inv_cancel_left]
      exact absurd (hβ.1 hab) one_ne_zero
    · exact mul_inv_eq_iff_eq_mul.1 h

theorem isSquare_units_zmod3 (a : (ZMod 3)ˣ) : IsSquare a ↔ a = 1 := by
  revert a
  decide

theorem ite_decide_one (x : ZMod 2) : (if decide (x = 1) = true then (1 : ZMod 2) else 0) = x := by
  fin_cases x <;> rfl

theorem ite_eq_ite_iff (p r : Prop) [Decidable p] [Decidable r] :
    ((if p then (1 : ZMod 2) else 0) = if r then 1 else 0) ↔ (p ↔ r) := by
  by_cases hp : p <;> by_cases hr : r <;> simp [hp, hr]

theorem ite_mul_eq : ∀ t y : ZMod 2, (if t = 1 then y else 0) = t * y := by decide

theorem ite_one_zero_inj {p q : Prop} [Decidable p] [Decidable q]
    (h : (if p then (1 : ZMod 2) else 0) = if q then 1 else 0) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

theorem k1566l10b_zmod3_unit (u : ZMod 3) (hu : u ≠ 0) :
    ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧ u = (eps : ZMod 3) := by
  have h : u = 1 ∨ u = 2 := by revert hu; decide +revert
  rcases h with h | h
  · exact ⟨1, Or.inl rfl, by rw [h]; decide⟩
  · exact ⟨-1, Or.inr rfl, by rw [h]; decide⟩

theorem k90ufp_two_nsmul {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (w : V) :
    (2 : ℕ) • w = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2) 2 w, ZMod.natCast_self 2, zero_smul]

lemma kHK_cast_sub (p : ℕ) [Fact p.Prime] (x y : ℕ) :
    (((x + (p - y % p)) % p : ℕ) : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (le_of_lt (Nat.mod_lt y hp)),
    ZMod.natCast_self, ZMod.natCast_mod]
  ring

theorem klein_pow_two : ∀ p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), p ^ 2 = 1 := by
  decide

theorem l04fD5_two_mul_pred_sub {p N : ℕ} [Fact p.Prime] (hpN : p ∣ N) (hN : 2 ≤ N) :
    (2 : ZMod p) * ((N - 1 : ℕ) : ZMod p) - ((N - 2 : ℕ) : ZMod p) = 0 := by
  have hNcast : ((N : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p N).2 hpN
  have hcast : ((N : ℕ) : ZMod p) = 2 * ((N - 1 : ℕ) : ZMod p) - ((N - 2 : ℕ) : ZMod p) := by
    have h1 : ((N - 1 : ℕ) : ZMod p) = (N : ZMod p) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ N by omega)]; norm_num
    have h2 : ((N - 2 : ℕ) : ZMod p) = (N : ZMod p) - 2 := by
      rw [Nat.cast_sub (show 2 ≤ N by omega)]; norm_num
    rw [h1, h2]; ring
  rw [← hcast, hNcast]

lemma l05nS1_two_ne_zero {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    ((2 : ℤ) : ZMod p) ≠ 0 := by
  intro h
  have hdvd : (p : ℤ) ∣ (2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 : ℤ) p).mp h
  have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
  have h5 : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  omega

theorem levTwoS2b_intCast_ne_zero' {p : ℕ} [Fact p.Prime] {s : ℤ}
    (hs : s = 1 ∨ s = -1) : (s : ZMod p) ≠ 0 := by
  rcases hs with rfl | rfl
  · rw [Int.cast_one]; exact one_ne_zero
  · rw [Int.cast_neg, Int.cast_one]
    exact neg_ne_zero.mpr one_ne_zero

theorem list_sum_map_range (n : ℕ) (f : ℕ → ZMod 2) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

lemma lr7ep_mod3_neg_two_three {c c' : ℤ} {k : ℤ} (hc : (c : ZMod 3) = ((-1 : ℤ) : ZMod 3))
    (hc' : (c' : ZMod 3) = ((-1 : ℤ) : ZMod 3)) (h : c * c' = k) (hk : k = 2 ∨ k = 3) : False := by
  have hcc : ((c * c' : ℤ) : ZMod 3) = ((k : ℤ) : ZMod 3) := by rw [h]
  rw [Int.cast_mul, hc, hc'] at hcc
  rcases hk with rfl | rfl <;> exact absurd hcc (by decide)

lemma lr7ep_mod3_zero_two {c c' e : ℤ} (hc : (c : ZMod 3) = (e : ZMod 3))
    (hc' : (c' : ZMod 3) = (e : ZMod 3)) (h : c * c' = 2) (he : e = 0) : False := by
  have hcc : ((c * c' : ℤ) : ZMod 3) = ((2 : ℤ) : ZMod 3) := by rw [h]
  rw [Int.cast_mul, hc, hc', he] at hcc
  exact absurd hcc (by decide)

theorem m7_inv_self : ∀ q : ZMod 3, q ≠ 0 → q⁻¹ = q := by
  decide +kernel

theorem mul_self_two : ∀ a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), a * a = 1 := by
  decide

theorem mw_one_ne_zero {p : ℕ} [Fact p.Prime] : (1 : ZMod p) ≠ 0 := by
  intro h
  have hp1 : p = 1 := (ZMod.one_eq_zero_iff).mp h
  have hp2le : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

theorem natCard_eq_two_or_four_le (F : Type) [Field F] [Finite F] [CharP F 2] :
    Nat.card F = 2 ∨ 4 ≤ Nat.card F := by
  have := Fintype.ofFinite F
  obtain ⟨k, -, hk⟩ := FiniteField.card F 2
  rw [Nat.card_eq_fintype_card, hk]
  rcases Nat.lt_or_ge (k : ℕ) 2 with h | h
  · left
    have hk1 : (k : ℕ) = 1 := by have := k.pos; omega
    rw [hk1, pow_one]
  · right
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k : ℕ) := Nat.pow_le_pow_right (by norm_num) h

theorem natCast_ne_zero_of_card_two_pow {F : Type} [Field F] [Finite F] {f : ℕ}
    (hF : Nat.card F = 2 ^ f) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (p : F) ≠ 0 := by
  intro h
  have := Fintype.ofFinite F
  obtain ⟨m, hq, hcard⟩ := FiniteField.card F (ringChar F)
  rw [← Nat.card_eq_fintype_card] at hcard
  have hdvd : ringChar F ∣ p := (CharP.cast_eq_zero_iff F (ringChar F) p).1 h
  have hpe : ringChar F = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 hdvd
  rw [hpe, hF] at hcard
  have h2 : p ∣ 2 ^ f := by
    rw [hcard]
    exact dvd_pow_self p (by exact_mod_cast m.pos.ne')
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2))

theorem natCast_ne_zero_of_dvd_card_sub_one {K : Type*} [Field K] [Finite K] {p : ℕ}
    (hp : p.Prime) (h : p ∣ Nat.card K - 1) : (p : K) ≠ 0 := by
  intro h0
  have := Fintype.ofFinite K
  obtain ⟨n, hℓ, hn⟩ := FiniteField.card K (ringChar K)
  have hc : ringChar K ∣ p := (CharP.cast_eq_zero_iff K (ringChar K) p).mp h0
  have hpc : p = ringChar K := ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hc).symm
  have hdvd : p ∣ Nat.card K := by
    rw [Nat.card_eq_fintype_card, hn, hpc]
    exact dvd_pow_self _ n.ne_zero
  have h1 : p ∣ Nat.card K - (Nat.card K - 1) := Nat.dvd_sub hdvd h
  rw [Nat.sub_sub_self Nat.card_pos] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

theorem natCast_ne_zero_of_prime_ne {q n : ℕ} [Fact q.Prime] (hn : n.Prime) (hnq : n ≠ q) :
    (n : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hnq ((Nat.prime_dvd_prime_iff_eq Fact.out hn).mp h).symm

theorem natCast_ne_zero_three {n : ℕ} (h3 : n < 3) (h0 : n ≠ 0) :
    ((n : ℕ) : ZMod 3) ≠ 0 := by
  interval_cases n <;> first | exact absurd rfl h0 | decide

theorem natCast_ne_zero_zmod_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ZMod 2) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm

theorem natCast_zmod_two' (n : ℕ) : (n : ZMod 2) = if (n % 2 == 1) = true then 1 else 0 := by
  rw [← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem nine3_zmod3_add_one_ne (c : ZMod 3) : c + 1 ≠ c := by
  revert c; decide

theorem nine_le_card_of_ne_three {F : Type*} [Field F] [Finite F] [CharP F 3]
    (h : Nat.card F ≠ 3) : 9 ≤ Nat.card F := by
  have := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F 3
  rw [Nat.card_eq_fintype_card, hn] at h ⊢
  have hn2 : 2 ≤ (n : ℕ) := by
    by_contra hlt
    exact h (by rw [show (n : ℕ) = 1 by have := n.pos; omega, pow_one])
  calc 9 = 3 ^ 2 := by norm_num
    _ ≤ 3 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) hn2

theorem nonempty_mulEquiv_fin_zmod_two {E : Type*} [Group E] [Finite E]
    (hcomm : ∀ a b : E, a * b = b * a) (hE : ∀ x : E, x ^ 2 = 1) {n : ℕ}
    (hcard : Nat.card E = 2 ^ n) : Nonempty (E ≃* Multiplicative (Fin n → ZMod 2)) := by
  let _ : CommGroup E := { (inferInstance : Group E) with mul_comm := hcomm }
  have hA : ∀ x : Additive E, (2 : ℕ) • x = 0 := fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, hE]
    rfl
  let _ : Module (ZMod 2) (Additive E) := AddCommGroup.zmodModule hA
  let _ : Fintype (Additive E) := Fintype.ofFinite _
  have hfin : Module.finrank (ZMod 2) (Additive E) = n := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive E)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, ← Nat.card_congr Additive.ofMul, hcard] at h
    exact (Nat.pow_right_injective le_rfl h).symm
  exact ⟨AddEquiv.toMultiplicativeRight
    (Module.finBasisOfFinrankEq (ZMod 2) (Additive E) hfin).equivFun.toAddEquiv⟩

theorem nonempty_ringEquiv_zmod_three {K : Type} [Field K] [Finite K] (hK : Nat.card K = 3) :
    Nonempty (K ≃+* ZMod 3) := by
  have := Fintype.ofFinite K
  exact ⟨FiniteField.ringEquivOfCardEq (by rw [← Nat.card_eq_fintype_card, hK, ZMod.card])⟩

theorem ofAdd_one_pow (x : Multiplicative (ZMod 3)) :
    (Multiplicative.ofAdd (1 : ZMod 3)) ^ (Multiplicative.toAdd x).val = x := by
  rw [show (Multiplicative.ofAdd (1 : ZMod 3)) ^ (Multiplicative.toAdd x).val =
      Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ZMod 3)) from by
    induction (Multiplicative.toAdd x).val with
    | zero => simp
    | succ n ih => rw [pow_succ, ih]; simp]
  rw [ZMod.natCast_zmod_val]
  rfl

theorem ofAdd_one_pow_nat (e : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod 3)) ^ e = Multiplicative.ofAdd ((e : ZMod 3)) := by
  induction e with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← ofAdd_add, Nat.cast_succ]

theorem om9_exists_zeta {K : Type} [Field K] [Finite K] (hK : Nat.card K = 8) : ∃ ζ : Kˣ,
    orderOf ζ = 7 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have := Fintype.ofFinite K
  have hc : Nat.card Kˣ = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  exact exists_prime_orderOf_dvd_card' 7 (by rw [hc])

theorem omHirrZ : ∀ s : ZMod 2, s ^ 2 + 1 * s + 1 ≠ 0 := by decide

theorem om_charP_two_of_card_two (K : Type) [Field K] [Finite K] (hK : Nat.card K = 2) :
    CharP K 2 := by
  have := Fintype.ofFinite K
  have h := Nat.cast_card_eq_zero K
  rw [← Nat.card_eq_fintype_card, hK] at h
  exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by exact_mod_cast h)

theorem omegaComm_charP_two (F : Type) [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = 2 ^ q) : CharP F 2 := by
  let := Fintype.ofFinite F
  obtain ⟨p, hc, n, hp, hcard⟩ := FiniteField.card' F
  rw [← Nat.card_eq_fintype_card, hq] at hcard
  have hdvd : p ∣ 2 ^ q := by
    rw [hcard]
    exact dvd_pow_self p n.ne_zero
  have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hdvd)
  subst h2
  exact hc

theorem omf_zeta_pow_eq_iff {K : Type} [Field K] {p : ℕ} {ζ : Kˣ}
    (hζ : orderOf ζ = p) (m n : ℕ) :
    (ζ : K) ^ m = (ζ : K) ^ n ↔ (m : ZMod p) = n := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    pow_eq_pow_iff_modEq, hζ, ZMod.natCast_eq_natCast_iff]

lemma one_ne_neg_one' {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (1 : ZMod p) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    have := congrArg (fun x : ZMod p => x + 1) h
    simpa [one_add_one_eq_two] using this
  have hp : p.Prime := Fact.out
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  exact hp2 (le_antisymm hle hp.two_le)

theorem one_ne_ofAdd_one : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by
  decide

theorem orderOf_card_zmod_three_one {q : ℕ} (h : q % 3 = 1) :
    orderOf (q : ZMod 3) = 1 := by
  rw [← ZMod.natCast_mod, h]
  simp

theorem orderOf_natCast_three {q : ℕ} (hq : ¬ 3 ∣ q) :
    orderOf (q : ZMod 3) = 1 ∨ orderOf (q : ZMod 3) = 2 := by
  have h0 : (q : ZMod 3) ≠ 0 := fun h => hq ((ZMod.natCast_eq_zero_iff q 3).1 h)
  have h12 : (q : ZMod 3) = 1 ∨ (q : ZMod 3) = 2 := by
    generalize (q : ZMod 3) = x at h0 ⊢
    revert x
    decide
  rcases h12 with h | h
  · left
    rw [h]
    exact orderOf_one
  · right
    rw [h]
    exact orderOf_eq_prime (by decide) (by decide)

theorem orientCoeff_mul_self (x : ZMod 3) :
    (if x = -1 then (-1 : ZMod 3) else 1) * (if x = -1 then (-1 : ZMod 3) else 1) = 1 := by
  revert x
  decide

theorem orthU3_three_le_card {K : Type} [Field K] [Finite K]
    (hK2 : ringChar K ≠ 2) : 3 ≤ Nat.card K := by
  classical
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hℓ, hn⟩ := FiniteField.card K (ringChar K)
  rw [Nat.card_eq_fintype_card, hn]
  have h2 := hℓ.two_le
  calc 3 ≤ ringChar K := by omega
    _ ≤ ringChar K ^ (n : ℕ) := Nat.le_self_pow n.ne_zero _

theorem otc_zmod_three_nsmul (x : ZMod 3) : (3 : ℕ) • x = 0 := by
  revert x
  decide

theorem parity_cases : ∀ x y : Multiplicative (ZMod 2), x ≠ 1 → y ≠ 1 → x * y = 1 := by
  decide

theorem pcg_neg {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ b) :
    a * b = -1 := by
  revert a b
  decide

theorem pcg_orientCoeff {x : ZMod 3} (h : x ≠ 0) :
    (if x = -1 then (-1 : ZMod 3) else 1) = x := by
  revert x
  decide

theorem pdw_domain_pow_three (v : Multiplicative (Fin 4 → ZMod 3)) : v ^ 3 = 1 := by
  change (3 : ℕ) • (Multiplicative.toAdd v) = 0
  ext i
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

lemma pi_add_cancel (v w : Fin 8 → ZMod 2) : (v + w) + w = v := by
  funext i
  exact CharTwo.add_cancel_right (v i) (w i)

theorem pkF_sum_fin_ite {L n : ℕ} (hn : n ≤ L) (g : ℕ → ZMod 3) :
    (∑ l : Fin L, if l.val < n then g l.val else 0) = ∑ i ∈ Finset.range n, g i := by
  have h1 := Fin.sum_univ_eq_sum_range (fun i => if i < n then g i else 0) L
  rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

lemma plh_sq_unit {x : ZMod 3} (h : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases h with h | h <;> rw [h] <;> decide

lemma pow_add_zmod2 {G : Type} [Group G] {g : G} (hg : g ^ 2 = 1) (a b : ZMod 2) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  have h01a : a = 0 ∨ a = 1 := by revert a; decide
  have h01b : b = 0 ∨ b = 1 := by revert b; decide
  rcases h01a with rfl | rfl <;> rcases h01b with rfl | rfl
  · simp only [add_zero, ZMod.val_zero, pow_zero, mul_one]
  · simp only [zero_add, ZMod.val_zero, ZMod.val_one 2, pow_zero, pow_one, one_mul]
  · simp only [add_zero, ZMod.val_zero, ZMod.val_one 2, pow_zero, pow_one, mul_one]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_zero, pow_zero,
        ZMod.val_one 2, pow_one, ← pow_two, hg]

theorem pow_add_zmod3 {M : Type*} [Group M] (x : M) (hx : x ^ 3 = 1)
    (a b : ZMod 3) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  have hord : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one hx
  have hmod : a.val + b.val ≡ (a + b).val [MOD 3] := by
    rw [ZMod.val_add]
    exact (Nat.mod_modEq (a.val + b.val) 3).symm
  have hmod' : a.val + b.val ≡ (a + b).val [MOD orderOf x] :=
    Nat.ModEq.of_dvd hord hmod
  rw [← pow_add, pow_eq_pow_iff_modEq.mpr hmod']

theorem pow_three_eq_one_mult {n : ℕ} (a : Multiplicative (Fin n → ZMod 3)) : a ^ 3 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  funext i
  have h3 : (3 : ZMod 3) = 0 := by decide
  simp [nsmul_eq_mul, h3]

theorem pow_three_multiplicative_fin_three (a : Multiplicative (Fin 3 → ZMod 3)) : a ^ 3 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp only [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply]
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem pow_twelve_eq_one : ∀ w : Multiplicative (ZMod 4 × ZMod 3 × ZMod 3), w ^ 12 = 1 := by
  decide

theorem pow_two_eq_one6 (a : Multiplicative (Fin 6 → ZMod 2)) : a ^ 2 = 1 := by
  revert a
  decide

theorem pow_val_add_ch611 {K : Type*} [Monoid K] {g : K} (hg : g ^ 2 = 1) (x y : ZMod 2) :
    g ^ (x + y).val = g ^ x.val * g ^ y.val := by
  fin_cases x <;> fin_cases y
  · show g ^ 0 = g ^ 0 * g ^ 0
    simp
  · show g ^ 1 = g ^ 0 * g ^ 1
    simp
  · show g ^ 1 = g ^ 1 * g ^ 0
    simp
  · show g ^ 0 = g ^ 1 * g ^ 1
    rw [← pow_add, hg, pow_zero]

lemma pow_val_eq_iff {F : Type} [Field F] {ζ : Fˣ}
    (hζ : orderOf ζ = 3) (a b : ZMod 3) : ζ ^ a.val = ζ ^ b.val ↔ a = b := by
  rw [pow_eq_pow_iff_modEq, hζ]
  constructor
  · intro h
    apply ZMod.val_injective 3
    have hmod : a.val % 3 = b.val % 3 := h
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at hmod
  · rintro rfl
    rfl

theorem q8Frattini_sq : ∀ a : Multiplicative (ZMod 2 × ZMod 2), a ^ 2 = 1 := by decide

theorem q_one_ne : (1 : ZMod 2) ≠ 0 := by decide

theorem quat_sq_sub_sq : ∀ a b : ZMod 3, a ^ 2 - b ^ 2 = -1 → a = 0 ∧ (b = 1 ∨ b = -1) := by
  decide

theorem ringChar_eq_two_of_card_four {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 4) : ringChar K = 2 := by
  have : Fintype K := Fintype.ofFinite K
  have : CharP K 2 := charP_of_card_eq_prime_pow (f := 2)
    (by rw [← Nat.card_eq_fintype_card, hK]; norm_num)
  exact ringChar.eq K 2

theorem ringChar_eq_two_of_card_two {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2) :
    ringChar K = 2 := by
  have : Fintype K := Fintype.ofFinite K
  have : CharP K 2 := charP_of_card_eq_prime_pow (f := 1) (by
    rw [← Nat.card_eq_fintype_card]; simpa using hK)
  exact ringChar.eq K 2

theorem ringChar_ne_two_of_card_eq_nine {K : Type} [Field K]
    (hK : Nat.card K = 9) : ringChar K ≠ 2 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card K (ringChar K)
  have h9 : Fintype.card K = 9 := by rw [← Nat.card_eq_fintype_card, hK]
  rw [h9] at hcard
  have hpow : ringChar K ^ (n : ℕ) = 3 ^ 2 := by rw [← hcard]; norm_num
  have hdvd : ringChar K ∣ 3 ^ 2 := by
    rw [← hpow]
    exact dvd_pow_self _ n.pos.ne'
  have hdvd3 : ringChar K ∣ 3 := hprime.dvd_of_dvd_pow hdvd
  have hp3 : ringChar K = 3 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).1 hdvd3
  omega

theorem ringChar_zmod3_ne_two : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  norm_num

theorem rk1_four_le_card {F : Type} [Field F] [Finite F] [CharP F 2]
    (h6 : Nat.card F * (Nat.card F ^ 2 - 1) ≠ 6) : 4 ≤ Nat.card F := by
  have := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  rw [Nat.card_eq_fintype_card, hn] at h6 ⊢
  rcases Nat.lt_or_ge (n : ℕ) 2 with h | h
  · have hn1 : (n : ℕ) = 1 := by have := n.pos; omega
    rw [hn1] at h6
    norm_num at h6
  · calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) h

theorem s15k_tab_field_two {K : Type} [Field K] [Finite K] (hcard : Nat.card K = 2 ^ 1) :
    Nonempty (K ≃+* ZMod 2) := by
  have hK2 : Nat.card K = 2 := by simpa using hcard
  have : Fintype K := Fintype.ofFinite K
  have hK' : Fintype.card K = 2 := by rwa [← Nat.card_eq_fintype_card]
  exact ⟨(ZMod.ringEquivOfPrime K Nat.prime_two hK').symm⟩

theorem s16k_field_two {K : Type} [Field K] [Finite K] (hcard : Nat.card K = 2) :
    Nonempty (K ≃+* ZMod 2) := by
  have : Fintype K := Fintype.ofFinite K
  have hK' : Fintype.card K = 2 := by rwa [← Nat.card_eq_fintype_card]
  exact ⟨(ZMod.ringEquivOfPrime K Nat.prime_two hK').symm⟩

theorem sec11_vec_eq_of_add_eq_zero {x y : Fin 6 → ZMod 2} (h : x + y = 0) : x = y := by
  have key : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  funext i
  exact key _ _ (congrFun h i)

theorem sec4I_sum_single (l : Fin 7) :
    ∑ i, (Pi.single l (1 : ZMod 2) : Fin 7 → ZMod 2) i = 1 := by
  rw [Finset.sum_pi_single']
  simp

lemma sec5c3q_neg_sub_self {V : Type} [AddCommGroup V] [Module (ZMod 3) V] (x : V) : -x - x = x := by
  have h : (-1 : ZMod 3) + (-1 : ZMod 3) = 1 := by decide
  calc -x - x = (-1 : ZMod 3) • x + (-1 : ZMod 3) • x := by rw [sub_eq_add_neg, neg_one_smul]
    _ = ((-1 : ZMod 3) + (-1 : ZMod 3)) • x := by rw [add_smul]
    _ = (1 : ZMod 3) • x := by rw [h]
    _ = x := by rw [one_smul]

theorem sec5c_sum_add (v w : Fin 6 → ZMod 2) : ∑ j, (v + w) j = ∑ j, v j + ∑ j, w j := by
  simp [Finset.sum_add_distrib]

theorem sec7l78_pair_even :
    ∀ a b : Fin 5, ∑ i, (Pi.single a 1 + Pi.single b 1 : Fin 5 → ZMod 2) i = 0 := by
  decide +kernel

theorem single_eq_single_of_ne_zero {k : ℕ} {i j : Fin k} {a b : ZMod 3}
    (ha : a ≠ 0)
    (h : Pi.single (M := fun _ => ZMod 3) i a =
      Pi.single (M := fun _ => ZMod 3) j b) : i = j ∧ a = b := by
  have hi := congrFun h i
  rw [Pi.single_eq_same, Pi.single_apply] at hi
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl] at hi
    exact ⟨rfl, hi⟩
  · rw [ite_eq_right hij] at hi
    exact absurd hi ha

theorem sk_card_eq_two_of_lt_four {F : Type} [Field F] [Finite F] [CharP F 2]
    (hF : Nat.card F < 4) : Nat.card F = 2 := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨n, _hnprime, hncard⟩ := FiniteField.card F 2
  have hcard : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hnle : (n : ℕ) ≤ 1 := by
    by_contra hle
    have h2 : 2 ≤ (n : ℕ) := by omega
    have h4 : 4 ≤ 2 ^ (n : ℕ) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) h2
    omega
  have hn1 : (n : ℕ) = 1 := by
    have := n.pos
    omega
  rw [hcard, hncard, hn1]
  norm_num

lemma slAut_one_add (y : ZMod 2) : 1 + y + 1 = y := by
  revert y
  decide

theorem sq_eq_one_pi {n : ℕ} (x : Multiplicative (Fin n → ZMod 2)) : x ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  funext i
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem sq_eq_self_of_charTwo_zmod (x : ZMod 2) : x ^ 2 = x := by
  revert x
  decide

theorem sq_rho (a : Multiplicative (Fin 4 → ZMod 2)) : a ^ 2 = 1 := by
  revert a
  decide

theorem sub_eq_add_two_mul : ∀ x y : ZMod 3, x - y = x + 2 * y := by decide

theorem sub_two_mul_self (x : ZMod 3) : x - 2 * x = 2 * x := by
  revert x
  decide

lemma three_ne_zero_of_five_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp h
  have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  omega

theorem three_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h3
  have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h3
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp this)

theorem two_ne_zero_z3 : (2 : ZMod 3) ≠ 0 := by decide

theorem two_nsmul_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    (2 : ℕ) • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
  have h : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h, zero_smul]

theorem two_smul_eq_neg {V : Type} [AddCommGroup V] [Module (ZMod 3) V] (x : V) :
    (2 : ZMod 3) • x = -x := by
  have h : (2 : ZMod 3) = -1 := by decide
  rw [h, neg_smul, one_smul]

theorem u3odd_exists_unit {K : Type} [Field K] [Finite K] {q : ℕ}
    (hq : 2 ≤ q) (hK : Nat.card K = q ^ 2) : ∃ l : Kˣ, orderOf l = q + 1 := by
  have hcard : Nat.card Kˣ = (q + 1) * (q - 1) := by
    rw [Nat.card_units, hK, ← Nat.sq_sub_sq, one_pow]
  obtain ⟨μ, hμ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hdvd : q - 1 ∣ orderOf μ := by
    rw [hμ, hcard]
    exact dvd_mul_left _ _
  refine ⟨μ ^ (q - 1), ?_⟩
  rw [orderOf_pow_of_dvd (by omega) hdvd, hμ, hcard, Nat.mul_div_cancel _ (by omega)]

theorem u5t_exists_orderOf {K : Type} [Field K] [Finite K] {d : ℕ} (hd : d ∣ Nat.card Kˣ) :
    ∃ g : Kˣ, orderOf g = d := by
  have : IsCyclic Kˣ := inferInstance
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hN : orderOf γ = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hγ
  obtain ⟨m, hm⟩ := hd
  have hpos : 0 < Nat.card Kˣ := Nat.card_pos
  have hm0 : m ≠ 0 := by
    intro h
    rw [hm, h] at hpos
    simp at hpos
  refine ⟨γ ^ m, ?_⟩
  rw [orderOf_pow_of_dvd hm0 (by rw [hN, hm]; exact dvd_mul_left _ _), hN, hm]
  exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)

theorem unitri_line_key : ∀ x0 y0 : ZMod 2, x0 + (x0 + y0) = y0 := by decide

theorem val_nsmul_eq_smul {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (c : ZMod 2) (v : V) :
    c.val • v = c • v := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val]

theorem val_nsmul_one (y : ZMod 2) : (y.val : ℕ) • (1 : ZMod 2) = y := by
  revert y
  decide

theorem val_one_or_two {a : ZMod 3} (ha : a ≠ 0) : a.val = 1 ∨ a.val = 2 := by
  fin_cases a
  · exact absurd rfl ha
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem val_zero3 : (0 : ZMod 3).val = 0 := rfl

theorem vec_cancel : ∀ y e : Fin 3 → ZMod 2, y + e + y = e := by
  decide +kernel

theorem w16g_sum_two {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ZMod 3)
    {i j : ι} (hij : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → g k = 0) :
    ∑ k, g k = g i + g j := by
  have h1 : (∑ k, g k) = ∑ k ∈ ({i, j} : Finset ι), g k :=
    (Finset.sum_subset (s₁ := ({i, j} : Finset ι)) (s₂ := Finset.univ)
      (Finset.subset_univ _) (by
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        push Not at hk
        exact h k hk.1 hk.2)).symm
  rw [h1, Finset.sum_pair hij]

lemma w_pow_val_add {Ω : Type*} [Field Ω] {ζ : Ω} (hζ3 : ζ ^ 3 = 1) (i j : ZMod 3) :
    ζ ^ (i + j).val = ζ ^ i.val * ζ ^ j.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod (i.val + j.val) hζ3, pow_add]

theorem wreath_zmod_three_cube : ∀ a : Multiplicative (ZMod 3), a * a * a = 1 := by
  decide

theorem z2_eq_of_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide

theorem z2_mul_of_ne_one {g h : Multiplicative (ZMod 2)} (hg : g ≠ 1) (hh : h ≠ 1) :
    g * h = 1 := by
  revert g h
  decide

theorem zcocycle (p t r : ZMod 2) : p + t = r + t + (p + r) := by
  revert p t r
  decide

theorem zmod2_add_one : ∀ c : ZMod 2, c ≠ 0 → c + 1 = 0 := by
  decide

theorem zmod2_cancel : ∀ a b : ZMod 2, a = b + (a + b) := by decide

theorem zmod2_eq_add_of_add_add : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b := by
  decide

theorem zmod2_eq_of_ne {a b : ZMod 2} (h : a ≠ 0 ↔ b ≠ 0) : a = b := by
  revert a b
  decide

theorem zmod2_eq_one_of_eq (c : ZMod 2) (h : (1 : ZMod 2) = 1 + 1 + c) : c = 1 := by
  revert c
  decide

theorem zmod2_ne_add_one (a : ZMod 2) : a ≠ a + 1 := by
  revert a; decide

theorem zmod2_ne_zero_iff : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by decide

theorem zmod2_sub_eq_one : ∀ p q : ZMod 2, p ≠ q → q - p = 1 := by decide

theorem zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

theorem zmod3_cube_eq_one {y : ZMod 3} (h : y ^ 3 = 1) : y = 1 := by
  revert h
  revert y
  decide

theorem zmod3_eq_one_or_two : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = 2 := by decide

theorem zmod3_four_pow_three_eq_one : ∀ x : Multiplicative (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3),
    x ^ 3 = 1 := by decide

theorem zmod3_pow11_eq_one : ∀ x : ZMod 3, x ^ 11 = 1 → x = 1 := by decide

theorem zmod3_pow5_eq_one : ∀ x : ZMod 3, x ^ 5 = 1 → x = 1 := by decide

theorem zmod3_pow_eq_one : ∀ x : ZMod 3, x ^ 13 = 1 → x = 1 := by decide

lemma zmod3_two_mul_eq_two (x : ZMod 3) (h : 2 * x = 2) : x = 1 := by
  revert x; decide

theorem zmod3_two_ne_one : (2 : ZMod 3) ≠ 1 := by decide

lemma zmod_add_self : ∀ c : ZMod 3, c + c = -c := by
  decide +kernel

lemma zmod_entry_diag : ∀ x : ZMod 3, 1 - x - x + 1 = x - 1 := by
  decide +kernel

lemma zmod_entry_off : ∀ x : ZMod 3, -x - x = x := by
  decide +kernel

theorem zmod_key1 : ∀ A B F : ZMod 2, A + B + F + A + B = F := by decide

lemma zmod_mul_eq_self : ∀ a x : ZMod 3, a * x = x → x ≠ 0 → a = 1 := by
  decide +kernel

lemma zmod_mul_three : ∀ a : ZMod 3, a * 3 = 0 := by decide

theorem zmod_sq_of_ne : ∀ c : ZMod 3, c ≠ 0 → c ^ 2 = 1 := by decide

theorem zmod_three_eq_one_or_two {c : ZMod 3} (hc : c ≠ 0) : c = 1 ∨ c = 2 := by
  revert c hc
  decide

theorem zmod_three_eq_zero_of_add_self : ∀ x : ZMod 3, x + x = 0 → x = 0 := by decide

theorem zmod_three_val_add (i j : ZMod 3) :
    ((i + j).val : ℤ) ≡ (i.val : ℤ) + (j.val : ℤ) [ZMOD 3] := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 3).mp ?_
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem zmod_two_add_add_add_add : ∀ c t t' : ZMod 2, c + t + t' + t + t' = c := by
  decide

theorem zmod_two_add_self_thrice (a : ZMod 2) : a + a + a = a := by revert a; decide

theorem zmod_two_decomp_identity : ∀ s t : ZMod 2, s + (t + s) = t := by decide

theorem zmod_two_eq_ite : ∀ x : ZMod 2, x = if x = 1 then 1 else 0 := by decide

theorem zmod_two_eq_of_iff {a b : ZMod 2} (h : a = 0 ↔ b = 0) : a = b := by
  revert a b; decide

theorem zmod_two_eq_one_of_mul_eq_one {a b : ZMod 2} (h : a * b = 1) : a = 1 := by
  revert a b h
  decide

theorem zmod_two_mul_add_mul : ∀ u v : ZMod 2, u * v + v * u = 0 := by decide

theorem zmod_two_no_root (b c : ZMod 2) (h : ∀ s : ZMod 2, s ^ 2 + b * s + c ≠ 0) :
    b = 1 ∧ c = 1 := by
  revert b c
  decide

theorem zpow_eq_one_iff_three_dvd {Ω : Type} [Field Ω] {ω : Ωˣ} (hω : orderOf ω = 3)
    (k : ℤ) : ω ^ k = 1 ↔ (3 : ℤ) ∣ k := by
  rw [← orderOf_dvd_iff_zpow_eq_one, hω]
  norm_num

theorem zpowers_pow_five {L : Type} [Field L] {ζ : Lˣ} (hζ : orderOf ζ = 5) {x : Lˣ}
    (hx : x ∈ Subgroup.zpowers ζ) : x ^ 5 = 1 := by
  have hcard : Nat.card (Subgroup.zpowers ζ) = 5 := by rw [Nat.card_zpowers, hζ]
  have h := pow_card_eq_one' (G := Subgroup.zpowers ζ) (x := ⟨x, hx⟩)
  rw [hcard] at h
  simpa using congrArg Subtype.val h

theorem zswap (p q r t : ZMod 2) (h : p + q = r + t) : p + r = q + t := by
  revert p q r t
  decide

theorem zval_add (x y : ZMod 2) : (x + y).val = x.val ^^^ y.val := by revert x y; decide

section

open Finset
variable {K : Type*} [Field K] [Finite K] [CharP K 2]

theorem natCard_units_cast_eq_one : ((Nat.card Kˣ : ℕ) : K) = 1 := by
  classical
  let : Fintype K := Fintype.ofFinite K
  have hq : ((Nat.card K : ℕ) : K) = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero K
  have h1 : 1 ≤ Nat.card K := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  rw [Nat.card_units, Nat.cast_sub h1, hq, zero_sub, CharTwo.neg_eq, Nat.cast_one]

omit [CharP K 2] in
theorem units_pow_val_intCast (x : Kˣ) (m : ℤ) :
    x ^ ((m : ZMod (Nat.card Kˣ)).val) = x ^ m := by
  have hdec : ((m : ZMod (Nat.card Kˣ)).val : ℤ) + (Nat.card Kˣ : ℤ) *
      (m / (Nat.card Kˣ : ℤ)) = m := by
    rw [show ((m : ZMod (Nat.card Kˣ)).val : ℤ) = m % (Nat.card Kˣ : ℤ) from
      ZMod.val_intCast m]
    exact Int.emod_add_mul_ediv m (Nat.card Kˣ)
  rw [← zpow_natCast]
  conv_rhs => rw [← hdec]
  rw [zpow_add, zpow_mul, show x ^ (Nat.card Kˣ : ℤ) = 1 from by
    rw [zpow_natCast, pow_card_eq_one'], one_zpow, mul_one]

end

section

open Matrix
variable {K : Type} [Field K]

theorem ringChar_ne_two_of_card_five [Finite K] (hK : Nat.card K = 5) :
    ringChar K ≠ 2 := by
  intro h
  have : Fintype K := Fintype.ofFinite K
  have h5 : (5 : K) = 0 := by
    have h := Nat.cast_card_eq_zero K
    rw [Fintype.card_eq_nat_card, hK] at h
    exact_mod_cast h
  have h2 : (2 : K) = 0 := by
    have := ringChar.Nat.cast_ringChar (R := K)
    rw [h] at this
    exact_mod_cast this
  have h1 : (1 : K) = 0 := by linear_combination h5 - 2 * h2
  exact one_ne_zero h1

theorem spFlag_card_eq_two_or_four_le [Finite K] [CharP K 2] : Nat.card K = 2 ∨ 4 ≤ Nat.card K := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨m, -, hm⟩ := FiniteField.card (K := K) 2
  rw [Nat.card_eq_fintype_card, hm]
  have hm1 : 1 ≤ (m : ℕ) := m.pos
  rcases Nat.eq_or_lt_of_le hm1 with h | h
  · left
    rw [← h]
    simp
  · right
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m : ℕ) := Nat.pow_le_pow_right (by norm_num) h

end

section

open Matrix
variable {K : Type} [Field K] [CharP K 2] [Finite K]

theorem exists_card_eq_two_pow_of_charTwo : ∃ f : ℕ, 1 ≤ f ∧ Nat.card K = 2 ^ f := by
  have := Fintype.ofFinite K
  obtain ⟨f, hp, hf⟩ := FiniteField.card K 2
  exact ⟨f, f.pos, by rw [← Nat.card_eq_fintype_card] at hf; exact hf⟩

end

section

open Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
theorem q2Omega_irreducible_one_one (hK : Nat.card K = 2) :
    ∀ s : K, s ^ 2 + (1 : K) * s + 1 ≠ 0 := by
  have h01 : ∀ c : K, c = 0 ∨ c = 1 := by
    intro c
    by_cases hc : c = 0
    · exact Or.inl hc
    · obtain ⟨y, hy0, hyuniq⟩ := (Nat.card_eq_two_iff' (x := (0 : K))).mp hK
      have hy : y = 1 := (hyuniq 1 one_ne_zero).symm
      exact Or.inr ((hyuniq c hc).trans hy)
  intro s
  rcases h01 s with rfl | rfl
  · norm_num
  · rw [one_pow, mul_one]
    rw [show (1 : K) + 1 + 1 = 1 by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]]
    exact one_ne_zero

end

section

open Matrix
variable {K : Type} [Field K] [Finite K] {ℓ : ℕ} [CharP K ℓ] {c : Kˣ}

end

section

open Matrix
variable {K : Type} [Field K] {p : ℕ}

theorem eq_of_pow_val_eq [NeZero p] {ζ : Kˣ} (hζ : orderOf ζ = p) {a b : ZMod p}
    (h : ζ ^ a.val = ζ ^ b.val) : a = b := by
  rw [pow_eq_pow_iff_modEq, hζ] at h
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

theorem zeta_pow_eq_one {ζ : Kˣ} (hζ : orderOf ζ = p) : ζ ^ p = 1 :=
  hζ ▸ pow_orderOf_eq_one ζ

end

section

open Matrix
variable {p : ℕ} [hp : Fact p.Prime] {W : Type*} [Group W]

theorem nonempty_mulEquiv_of_elementary [Finite W] (hcomm : ∀ a b : W, a * b = b * a)
    (hpow : ∀ a : W, a ^ p = 1) {n : ℕ} (hcard : Nat.card W = p ^ n) :
    Nonempty (W ≃* Multiplicative (Fin n → ZMod p)) := by
  let _ : CommGroup W := { (inferInstance : Group W) with mul_comm := hcomm }
  let _ : Module (ZMod p) (Additive W) := AddCommGroup.zmodModule (n := p) fun x => by
    rw [← ofMul_toMul x, ← ofMul_pow, hpow, ofMul_one]
  have hF : Module.Finite (ZMod p) (Additive W) := Module.Finite.of_finite
  have hFr : Module.Free (ZMod p) (Additive W) := Module.Free.of_divisionRing _ _
  have h := @Module.natCard_eq_pow_finrank (ZMod p) (Additive W) _ _ _ hF
  have hfin : Module.finrank (ZMod p) (Additive W) =
      Module.finrank (ZMod p) (Fin n → ZMod p) := by
    rw [Nat.card_zmod] at h
    rw [Module.finrank_fin_fun]
    exact Nat.pow_right_injective hp.out.two_le (h.symm.trans hcard)
  exact ⟨AddEquiv.toMultiplicativeRight
    (@LinearEquiv.ofFinrankEq (ZMod p) (Additive W) (Fin n → ZMod p) _ _ _ hFr _ _ _ _ hF _
      hfin).toAddEquiv⟩

end

section

open Matrix Subgroup
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem units_eq_one_of_pow_eq_one {r : ℕ} (hr : r.Prime) (hrK1 : ¬ r ∣ Nat.card K - 1) {u : Kˣ}
    (hu : u ^ r = 1) : u = 1 := by
  have hcop : Nat.Coprime r (Nat.card Kˣ) := by
    rw [Nat.card_units]
    exact (Nat.Prime.coprime_iff_not_dvd hr).2 hrK1
  have h1 : orderOf u ∣ r := orderOf_dvd_of_pow_eq_one hu
  have h2 : orderOf u ∣ Nat.card Kˣ := orderOf_dvd_natCard u
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)

end

section

open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem add_self_add (x y : V) : x + (x + y) = y := by
  rw [← add_assoc, ZModModule.add_self, zero_add]

end

section

open Multiplicative
variable {F : Type} [Field F] [Finite F] [CharP F 2]

theorem odd_card_add_one : Odd (Nat.card F + 1) := by
  have : Fintype F := Fintype.ofFinite F
  have hmod : Nat.card F % 2 = 0 := by
    have h := FiniteField.even_card_of_char_two (F := F) (ringChar.eq F 2)
    rwa [Nat.card_eq_fintype_card]
  exact (Nat.even_iff.mpr hmod).add_one

end

section

open Polynomial
variable {g : ℕ} {K : Type} [Field K]

theorem charP_two_kglSpC [Finite K] (hK : Nat.card K = 2 ^ g) : CharP K 2 := by
  have := Fintype.ofFinite K
  exact charP_of_card_eq_prime_pow (p := 2) (f := g) (by rw [Fintype.card_eq_nat_card, hK])

end

section

open Polynomial
variable {nf : ℕ} {K : Type} [Field K] [Finite K]

lemma cenUA_charP (hK : Nat.card K = (2 ^ nf) ^ 2) : CharP K 2 := by
  have : Fintype K := Fintype.ofFinite K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine charP_of_card_eq_prime_pow (f := 2 * nf) ?_
  rw [← Nat.card_eq_fintype_card, hK, ← pow_mul, mul_comm]

end

section

open Subgroup
variable {K : Type} [Field K] [Finite K] [CharP K 2]

end

section

open Subgroup
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

end

section

open Subgroup Matrix
variable {F : Type} [Field F]

theorem orderOf_neg_one_units (h2 : (2 : F) ≠ 0) : orderOf (-1 : Fˣ) = 2 := by
  refine orderOf_eq_prime (by rw [neg_one_sq]) fun h => h2 ?_
  have h1 := congrArg Units.val h
  rw [Units.val_neg, Units.val_one] at h1
  linear_combination -h1

end

section

open scoped Matrix
variable {L : Type} [Field L] [Finite L] {ℓ : ℕ} {f : ℕ} {p : ℕ}

omit [Finite L] in
theorem qsPSU_zeta_pow (hpq1 : p ∣ ℓ ^ f + 1) {ζ : Lˣ} (hζ : orderOf ζ = p) :
    ∀ x ∈ Subgroup.zpowers ζ, x ^ (ℓ ^ f + 1) = 1 := fun x hx => by
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact (orderOf_dvd_of_mem_zpowers hx).trans (by rw [hζ]; exact hpq1)

end

section

open scoped Matrix commutatorElement
variable {m : ℕ}

theorem exists_ne_zero_ne_pair (hm : 2 ≤ m) (s : Fin m → ZMod 2) :
    ∃ r₀ : Fin m → ZMod 2, r₀ ≠ 0 ∧ r₀ ≠ s := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have he0 : (Pi.single i0 (1 : ZMod 2) : Fin m → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h i0
    simp at this
  have he1 : (Pi.single i1 (1 : ZMod 2) : Fin m → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h i1
    simp at this
  have he01 : (Pi.single i0 (1 : ZMod 2) : Fin m → ZMod 2) ≠ Pi.single i1 1 := by
    intro h
    have := congrFun h i0
    simp [h01] at this
  by_cases hs : s = Pi.single i0 1
  · exact ⟨Pi.single i1 1, he1, fun h => he01 (hs ▸ h.symm)⟩
  · exact ⟨Pi.single i0 1, he0, fun h => hs h.symm⟩

end

section

open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K]

end

section

open scoped MatrixGroups Matrix
variable {F : Type*} [Field F]

theorem card_F_even [Finite F] [CharP F 2] : Even (Nat.card F) := by
  have := Fintype.ofFinite F
  rw [Nat.even_iff, ← Fintype.card_eq_nat_card]
  exact FiniteField.even_card_of_char_two (ringChar.eq F 2)

end

section

open scoped Pointwise
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

end

section

open scoped Pointwise
variable {X : Type*} [Group X]

end

section

open scoped commutatorElement
variable {K : Type} [Field K]

theorem three_dvd_card_sub_or_add [Finite K] [CharP K 2] :
    3 ∣ Nat.card K - 1 ∨ 3 ∣ Nat.card K + 1 := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨m, -, hcard⟩ := FiniteField.card K 2
  have hq : Nat.card K = 2 ^ (m : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have h3q : ¬ 3 ∣ Nat.card K := by
    rw [hq]
    intro h
    have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
    norm_num at h32
  have hq2 : 2 ≤ Nat.card K := by
    rw [hq]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m : ℕ) := Nat.pow_le_pow_right (by norm_num) m.pos
  have hmod : Nat.card K % 3 ≠ 0 := fun h => h3q (Nat.dvd_iff_mod_eq_zero.mpr h)
  omega

end

section

open scoped commutatorElement
variable {K : Type} [Field K] [CharP K 2]

set_option linter.unusedSectionVars false in
theorem exists_ne_zero_one_of_four_le_card [Finite K] (hK : 4 ≤ Nat.card K) :
    ∃ s : K, s ≠ 0 ∧ s ≠ 1 := by
  classical
  by_contra h
  have h' : ∀ s : K, s = 0 ∨ s = 1 := fun s => by
    by_cases h0 : s = 0
    · exact Or.inl h0
    · by_cases h1 : s = 1
      · exact Or.inr h1
      · exact absurd ⟨s, h0, h1⟩ h
  have hfin := Fintype.ofFinite K
  have h2 : Nat.card K ≤ 2 := by
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card K ≤ Finset.card ({0, 1} : Finset K) :=
          Finset.card_le_card fun x _ => by simpa using h' x
      _ ≤ 2 := Finset.card_le_two
  omega

end

section

open scoped commutatorElement
variable {K : Type} [Field K] [Finite K] [CharP K 2]

end

section

open scoped commutatorElement
variable {n : ℕ}

end

section

open scoped commutatorElement
variable {Ω : Type} [Field Ω]

theorem zeta_pow_val_intCast {u : Ωˣ} (hu : u ^ 3 = 1) (m : ℤ) :
    u ^ ((m : ZMod 3).val) = u ^ m := by
  rw [← zpow_natCast, ZMod.val_intCast]
  exact (zpow_eq_zpow_emod' m hu).symm

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

open scoped Classical in
theorem ite_mul_of_card_two {Z : Subgroup G} (hZ : Nat.card ↥Z = 2) {a b : G} (ha : a ∈ Z) (hb : b ∈ Z) :
    (if a * b = 1 then (0 : ZMod 2) else 1) = (if a = 1 then 0 else 1) + (if b = 1 then 0 else 1) := by
  by_cases ha1 : a = 1
  · simp [ha1]
  by_cases hb1 : b = 1
  · simp [hb1]
  have hab : a = b := by
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : ↥Z)).1 hZ
    have h1 : (⟨a, ha⟩ : ↥Z) = y := hy _ (fun h => ha1 (congrArg Subtype.val h))
    have h2 : (⟨b, hb⟩ : ↥Z) = y := hy _ (fun h => hb1 (congrArg Subtype.val h))
    exact congrArg Subtype.val (h1.trans h2.symm)
  have hsq : a * a = 1 := by
    have h := pow_card_eq_one' (G := ↥Z) (x := ⟨a, ha⟩)
    rw [hZ, pow_two] at h
    exact congrArg Subtype.val h
  rw [← hab]
  simp [ha1, hsq]
  decide

end

section

variable {F : Type u} [Field F]

theorem char_two_of_card [Finite F] {n : ℕ} (hcard : Nat.card F = 2 ^ n) : CharP F 2 := by
  let : Fintype F := Fintype.ofFinite F
  exact charP_of_card_eq_prime_pow (by simpa only [Fintype.card_eq_nat_card] using hcard)

end

section

variable {K : Type} [Field K] [Finite K] [CharP K 2]

theorem sq_add_add_one_ne_zero_omP {n : ℕ} (hK : Nat.card K = 2 ^ n)
    (h3 : 3 ∣ 2 ^ n + 1) (s : K) : s ^ 2 + 1 * s + 1 ≠ 0 := by
  intro hs
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hs2 : s ^ 2 = s + 1 := by linear_combination hs - (s + 1) * h2
  have hs3 : s ^ 3 = 1 := by linear_combination (s + 1) * hs2 + s * h2
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ n = 3 * k + 2 := ⟨(2 ^ n + 1) / 3 - 1, by omega⟩
  have := Fintype.ofFinite K
  have hF : s ^ (3 * k + 2) = s := by
    have h := FiniteField.pow_card s
    rwa [Fintype.card_eq_nat_card, hK, hk] at h
  rw [pow_add, pow_mul, hs3, one_pow, one_mul] at hF
  exact one_ne_zero (by linear_combination hF - hs2 : (1 : K) = 0)

end

section

variable {K : Type} [Field K] {ω : Kˣ}

set_option linter.unusedSectionVars false in
theorem e6PW_pow_val_add (h3 : ω ^ 3 = 1) (a b : ZMod 3) :
    ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ h3).symm

end

section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem char2_eq_of_add_eq_zero {x y : V} (h : x + y = 0) : x = y := by
  have := eq_neg_of_add_eq_zero_left h
  rw [this, ZModModule.neg_eq_self]

end

section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
theorem sub_sub_self_sub_self (v u : V) : v - u - (u - v) = 0 := by
  rw [sub_eq_add_neg (v - u) (u - v), neg_sub]
  exact ZModModule.add_self _

end

section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

end

section

variable {W : Type*} [CommGroup W] [Module (ZMod 2) (Additive W)]

theorem mul_self_eq_one_of_zmod_two (v : W) : v * v = 1 := by
  have h : (2 : ZMod 2) • Additive.ofMul v = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  rw [two_smul] at h
  have h' : Additive.ofMul (v * v) = 0 := h
  exact ofMul_eq_zero.1 h'

end

section

variable {p : ℕ} [Fact p.Prime]

theorem two_ne_zero_of_sq_eq_add_one {α : ZMod p} (hα : α ^ 2 = α + 1) :
    (2 : ZMod p) ≠ 0 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (by decide +revert : ∀ x : ZMod 2, x ^ 2 ≠ x + 1) α hα
  exact ZMod.prime_ne_zero p 2 hp2

end

section

variable {q : ℕ} [Fact q.Prime]

lemma exists_root_zmod (h1 : q % 3 = 1) : ∃ ω : ZMod q, ω ^ 2 + ω + 1 = 0 := by
  have h3 : 3 ∣ Fintype.card (ZMod q)ˣ := by
    rw [ZMod.card_units]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hu3 : (u : ZMod q) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hu1 : (u : ZMod q) ≠ 1 := by
    intro h
    rw [Units.val_eq_one.mp h, orderOf_one] at hu
    norm_num at hu
  refine ⟨u, ?_⟩
  have h : ((u : ZMod q) - 1) * ((u : ZMod q) ^ 2 + u + 1) = 0 := by linear_combination hu3
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hu1)

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem add_self_pi (x : ι → ZMod 2) : x + x = 0 := by
  ext i
  simp [CharTwo.add_self_eq_zero]

end

end

end CFSG

end

namespace CFSG.KC.G2Three.Sec1
open scoped Matrix
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.A312S.pow_val_add_of_mul_self {x : G} (hx : x * x = 1) (a b : ZMod 2) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [show ZMod.val (1 : ZMod 2) = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from rfl, hx]

end CFSG.KC.G2Three.Sec1

namespace CFSG.LargeExtraspecial.OrthoF2
open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

public theorem _root_.CFSG.Quasithin.RonanF95.TwoInv.add_self_End (x : Module.End (ZMod 2) V) : x + x = 0 :=
  LinearMap.ext fun v => by rw [LinearMap.add_apply, f2_add_self, LinearMap.zero_apply]

end CFSG.LargeExtraspecial.OrthoF2

namespace CFSG.AGLEmbeddingD2.McLaughlin.L5Three
open Module
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem vec_add_self_aux (a : ZMod 2) (v : V) : a • v + a • v = 0 := by
  rw [← add_smul, two_add_self, zero_smul]

end CFSG.AGLEmbeddingD2.McLaughlin.L5Three

namespace CFSG.OddStandard.SmallF3.Omega

public lemma fk_fr_eq_one_of_isSquare_units {a : (ZMod 3)ˣ} (ha : IsSquare a) : a = 1 := by
  obtain ⟨b, rfl⟩ := ha
  rcases units_three b with h | h <;> rw [h] <;> decide

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.GF2Type.Smith1979.W4As
open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

public theorem eq_span_pair_of_finrank_two [FiniteDimensional (ZMod 2) V] {P : Submodule (ZMod 2) V}
    (hP : finrank (ZMod 2) P = 2) {a b : V} (ha : a ∈ P) (hb : b ∈ P) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (hab : a ≠ b) : P = Submodule.span (ZMod 2) {a, b} := by
  have hli : LinearIndependent (ZMod 2) ![a, b] := by
    rw [LinearIndependent.pair_iff' ha0]
    intro c hc
    rcases zmod2_cases c with rfl | rfl
    · exact hb0 (by simpa using hc.symm)
    · exact hab (by simpa using hc)
  have hspan : Submodule.span (ZMod 2) {a, b} ≤ P := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  refine (Submodule.eq_of_le_of_finrank_eq hspan ?_).symm
  rw [hP]
  have h2 := finrank_span_eq_card hli
  rw [Matrix.range_cons_cons_empty] at h2
  simpa using h2

end CFSG.GF2Type.Smith1979.W4As

namespace CFSG.ComponentClassification.OutcomeLocal
open Module
open Submodule
variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [FiniteDimensional (ZMod 2) M]

public theorem finrank_sup_span_of_notMem {X : Submodule (ZMod 2) M} {c : M} (hc : c ∉ X) :
    finrank (ZMod 2) (X ⊔ span (ZMod 2) {c} : Submodule (ZMod 2) M) = finrank (ZMod 2) X + 1 := by
  have hc0 : c ≠ 0 := fun h => hc (h ▸ X.zero_mem)
  have hinf : X ⊓ span (ZMod 2) {c} = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvX, hvc⟩
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hvc
    rcases zmod2_cases r with rfl | rfl
    · rw [zero_smul]
      exact zero_mem _
    · rw [one_smul] at hvX
      exact absurd hvX hc
  have h := finrank_sup_add_finrank_inf_eq X (span (ZMod 2) {c})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hc0] at h
  exact h

end CFSG.ComponentClassification.OutcomeLocal

namespace CFSG.OddStandard.SmallF3.Omega

public lemma zmod2_add_add_add_add_self {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (a b c : A) : (((a + b) + c) + b) + c = a := by
  calc (((a + b) + c) + b) + c
      = ((a + b) + c) + (b + c) := add_assoc _ _ _
    _ = ((a + b) + c) + (c + b) := by rw [add_comm b c]
    _ = (a + b) + b := ZModModule.add_add_add_cancel (a + b) c b
    _ = a := add_add_self a b

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.StandardType
variable {p : ℕ} [Fact p.Prime]

public lemma inv_two_mul_two (hp2 : p ≠ 2) : (2 : ZMod p)⁻¹ * 2 = 1 :=
  inv_mul_cancel₀ (two_ne_zero_of_ne_two hp2)

end CFSG.StandardType

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16k_minus_bc_eq_one {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2)
    {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) : b = 1 ∧ c = 1 := by
  obtain ⟨e⟩ := s16k_field_two hK
  obtain ⟨hb, hc⟩ := bc_of_irred e hirr
  refine ⟨?_, ?_⟩
  · rw [← e.symm_apply_apply b, hb]
    exact map_one e.symm
  · rw [← e.symm_apply_apply c, hc]
    exact map_one e.symm

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
variable {G : Type*} [Group G]

public theorem mul_mul_comm_aux {a x t u c : G} (hx : x * t = t * x * c) (ha : a * t = t * a * u)
    (hu : Commute u x) : a * x * t = t * (a * x) * (u * c) := by
  calc a * x * t = a * (t * x * c) := by rw [mul_assoc, hx]
    _ = a * t * x * c := by simp only [mul_assoc]
    _ = t * a * (u * x) * c := by rw [ha]; simp only [mul_assoc]
    _ = t * (a * x) * (u * c) := by rw [hu.eq]; simp only [mul_assoc]

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

namespace CFSG.GF2Type.Widths1112.Co2Module
variable {S : Type*} [Ring S] [Algebra (ZMod 2) S]

public theorem add_self_eq_zero_of_algebra (s : S) : s + s = 0 := f2_add_self s

end CFSG.GF2Type.Widths1112.Co2Module

namespace CFSG.GF2Type.Widths1112.Co2Module
variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

public theorem nsmul_eq_zero_of_even {n : ℕ} (hn : Even n) (x : M) : n • x = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [add_nsmul, ← nsmul_add, f2_add_self, nsmul_zero]

end CFSG.GF2Type.Widths1112.Co2Module

namespace CFSG.StandardType

public theorem l05nTn_rankOne {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] {f f' : Module.Dual (ZMod p) V} {x x' : V}
    (hf : f x = 2) (_hf' : f' x' = 2) (h : ∀ v, f v • x = f' v • x') :
    ∃ c : (ZMod p)ˣ, x' = (c : ZMod p) • x ∧ f' = (↑(c⁻¹) : ZMod p) • f := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ne_two hp2
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx, map_zero] at hf
    exact h2 hf.symm
  have hfx : f' x ≠ 0 := by
    intro h0
    have h1 := h x
    rw [hf, h0, zero_smul] at h1
    exact hx0 ((smul_eq_zero.mp h1).resolve_left h2)
  have hc0 : 2 * (f' x)⁻¹ ≠ 0 := mul_ne_zero h2 (inv_ne_zero hfx)
  have hxc : x' = (2 * (f' x)⁻¹) • x := by
    have h1 := h x
    rw [hf] at h1
    have h2' : (f' x)⁻¹ • ((2 : ZMod p) • x) = x' := by
      calc (f' x)⁻¹ • ((2 : ZMod p) • x) = (f' x)⁻¹ • (f' x • x') :=
            congrArg ((f' x)⁻¹ • ·) h1
        _ = ((f' x)⁻¹ * f' x) • x' := smul_smul (f' x)⁻¹ (f' x) x'
        _ = (1 : ZMod p) • x' := by rw [inv_mul_cancel₀ hfx]
        _ = x' := one_smul _ _
    calc x' = (f' x)⁻¹ • ((2 : ZMod p) • x) := h2'.symm
      _ = ((f' x)⁻¹ * 2) • x := smul_smul (f' x)⁻¹ (2 : ZMod p) x
      _ = (2 * (f' x)⁻¹) • x := by rw [mul_comm]
  refine ⟨Units.mk0 (2 * (f' x)⁻¹) hc0, hxc, ?_⟩
  apply LinearMap.ext
  intro v
  have h1' : f v • x = (f' v * (2 * (f' x)⁻¹)) • x := by
    rw [h v, hxc]
    exact smul_smul (f' v) (2 * (f' x)⁻¹) x
  have hzero : (f v - f' v * (2 * (f' x)⁻¹)) • x = 0 := by
    rw [sub_smul, h1', sub_self]
  have hcoe : f v - f' v * (2 * (f' x)⁻¹) = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hx0
  have hfv : f' v * (2 * (f' x)⁻¹) = f v := (sub_eq_zero.mp hcoe).symm
  change f' v = (2 * (f' x)⁻¹)⁻¹ * f v
  calc f' v = (f' v * (2 * (f' x)⁻¹)) * (2 * (f' x)⁻¹)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hc0, mul_one]
    _ = f v * (2 * (f' x)⁻¹)⁻¹ := by rw [hfv]
    _ = (2 * (f' x)⁻¹)⁻¹ * f v := by rw [mul_comm]

end CFSG.StandardType

namespace CFSG.Monster.Code

public theorem word_mul_self (d : Fin 24 → ZMod 2) : d * d = d := by
  funext i
  simp only [Pi.mul_apply]
  rcases CFSG.zmod2_cases (d i) with h | h <;> rw [h] <;> rfl

end CFSG.Monster.Code

namespace CFSG.Quasithin.RonanF95.TwoInv
open Module
variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]

omit [Finite E] in
public theorem eq_of_add_eq_zero_End {u v : Module.End (ZMod 2) E} (h : u + v = 0) : u = v := by
  calc u = u + (v + v) := by rw [add_self_End v, add_zero]
    _ = (u + v) + v := by rw [add_assoc]
    _ = v := by rw [h, zero_add]

end CFSG.Quasithin.RonanF95.TwoInv

namespace CFSG.Quasithin.H13.VolI

public theorem zmod2_neg {ι : Type*} (m : ι → ZMod 2) : -m = m :=
  funext fun i => ZMod.neg_eq_self_mod_two (m i)

end CFSG.Quasithin.H13.VolI

namespace CFSG.LargeExtraspecial.S12InspSp

public theorem eq_of_add_eq_zero_vec {ι : Type} {x z : ι → ZMod 2} (h : x + z = 0) : x = z := by
  calc x = x + (z + z) := by rw [add_self_pi, add_zero]
    _ = (x + z) + z := by rw [add_assoc]
    _ = z := by rw [h, zero_add]

end CFSG.LargeExtraspecial.S12InspSp
