module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas
public import TauCeti.GroupTheory.DerivedCentralQuotient

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.GroupAction.Iwasawa`

Lemmas about notions from `Mathlib.GroupTheory.GroupAction.Iwasawa` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem center_eq_bot_of_card_not_prime {Y : Type} [Group Y] [Finite Y] [IsSimpleGroup Y]
    (hp : ¬ (Nat.card Y).Prime) : Subgroup.center Y = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Y) with h | h
  · exact h
  · exfalso
    let _ : CommGroup Y :=
      { ‹Group Y› with
        mul_comm := fun a b => (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b) a) }
    exact hp IsSimpleGroup.prime_card

theorem commutator_eq_top_of_simple_card {Q : Type*} [Group Q] [IsSimpleGroup Q]
    (hp : ¬ (Nat.card Q).Prime) : commutator Q = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator Q) with h | h
  · exfalso
    have hc : Subgroup.center Q = ⊤ := (commutator_eq_bot_iff_center_eq_top Q).1 h
    have : IsMulCommutative Q := Subgroup.center_eq_top_iff.1 hc
    exact hp (Group.is_simple_iff_prime_card.1 inferInstance)
  · exact h

theorem exists_noncomm_of_simple_not_prime {S : Type} [Group S] [IsSimpleGroup S]
    (h : ¬ (Nat.card S).Prime) : ∃ a b : S, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  have : IsMulCommutative S := ⟨⟨hcon⟩⟩
  exact h (Group.is_simple_iff_prime_card.mp inferInstance)

theorem exists_noncomm_of_simple_of_not_prime {L : Type*} [Group L] [IsSimpleGroup L]
    (hL : ¬ (Nat.card L).Prime) : ∃ a b : L, a * b ≠ b * a := by
  by_contra h
  push Not at h
  let _ : CommGroup L := { (inferInstance : Group L) with mul_comm := h }
  exact hL (IsSimpleGroup.prime_card (α := L))

theorem exists_noncomm_of_simple_sq_dvd {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ Nat.card G) : ∃ a b : G, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  have : IsMulCommutative G := ⟨⟨fun a b => hcon a b⟩⟩
  have hprime : (Nat.card G).Prime := Group.is_simple_iff_prime_card.mp inferInstance
  have hpd : p ∣ Nat.card G := (dvd_pow_self p (by norm_num)).trans h
  rcases (Nat.dvd_prime hprime).1 hpd with h1 | h1
  · exact hp.one_lt.ne' h1
  · rw [← h1] at h
    have h2 := Nat.le_of_dvd hp.pos h
    have h3 := hp.two_le
    nlinarith

theorem exists_odd_prime_dvd_card {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnonab : ∃ a b : S, a * b ≠ b * a) : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ Nat.card S := by
  by_contra hno
  have hpow : ∃ k : ℕ, Nat.card S = 2 ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {r} hr hrd => by
      by_contra hr2
      exact hno ⟨r, hr, hr2, hrd⟩⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2grp : IsPGroup 2 S := by
    obtain ⟨k, hk⟩ := hpow
    exact IsPGroup.of_card (n := k) hk
  have := h2grp.isNilpotent
  obtain ⟨a, b, hab⟩ := hnonab
  exact hab (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance a b)

theorem nonab_of_simple {T : Type} [Group T] [Finite T] (hs : IsSimpleGroup T)
    (hc : ¬ (Nat.card T).Prime) : ∃ a b : T, a * b ≠ b * a := by
  by_contra h
  push Not at h
  let : CommGroup T := { (inferInstance : Group T) with mul_comm := h }
  exact hc IsSimpleGroup.prime_card

section

theorem k335bas_not_isMulCommutative_of_simple {G : Type*} [Group G] [IsSimpleGroup G]
    (h : ¬ (Nat.card G).Prime) : ¬ IsMulCommutative G := fun hc =>
  h ((@Group.is_simple_iff_prime_card G _ hc).1 inferInstance)

theorem nonabelian_of_simple_of_sq_dvd {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {q : ℕ} (hq : q.Prime) (h : q ^ 2 ∣ Nat.card G) : ∃ a b : G, a * b ≠ b * a := by
  by_contra hcomm
  push Not at hcomm
  have : IsMulCommutative G := ⟨⟨hcomm⟩⟩
  have hpr : (Nat.card G).Prime := Group.is_simple_iff_prime_card.mp inferInstance
  rcases hpr.eq_one_or_self_of_dvd q ((dvd_pow_self q two_ne_zero).trans h) with h1 | h1
  · exact hq.one_lt.ne' h1
  · rw [h1] at h
    have h2 := Nat.le_of_dvd hpr.pos h
    have h3 := hpr.two_le
    nlinarith

theorem s16e_two_center_bot_of_simple {X : Type} [Group X] (hS : IsSimpleGroup X)
    (hnp : ¬ (Nat.card X).Prime) : Subgroup.center X = ⊥ := by
  have := hS
  apply TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative
  intro hc
  have := hc
  exact hnp (Group.is_simple_iff_prime_card.mp hS)

theorem w183fourbig_nonab_of_simple_of_card {X : Type} [Group X] (hs : IsSimpleGroup X)
    {n : ℕ} (hcard : Nat.card X = n) (hn : ¬ n.Prime) : ∃ a b : X, a * b ≠ b * a := by
  by_contra hnab
  have hcomm : IsMulCommutative X := IsMulCommutative.of_comm (fun a b => by
    by_contra hab
    exact hnab ⟨a, b, hab⟩)
  let : IsMulCommutative X := hcomm
  have hp : (Nat.card X).Prime := CommGroup.is_simple_iff_prime_card.mp hs
  rw [hcard] at hp
  exact hn hp

end

end CFSG

end

namespace CFSG.Sporadic.HNOddCore

public theorem sub_perfect_of_simple {G : Type*} [Group G] {S : Subgroup G} (hs : IsSimpleGroup S)
    (h : ¬ (Nat.card S).Prime) : ⁅S, S⁆ = S := by
  have := hs
  have h1 := commutator_eq_top_of_simple_card (Q := S) h
  have e := congrArg (Subgroup.map S.subtype) h1
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at e
  exact e

end CFSG.Sporadic.HNOddCore
