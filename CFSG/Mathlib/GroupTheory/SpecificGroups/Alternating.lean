module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.NormNum.Prime
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Alternating_2
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.IndexNormal

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.SpecificGroups.Alternating`

Lemmas about notions from `Mathlib.GroupTheory.SpecificGroups.Alternating` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Subgroup in
theorem a11_center : center (alternatingGroup (Fin 11)) = ⊥ := by
  have : IsSimpleGroup (alternatingGroup (Fin 11)) := alternatingGroup.isSimpleGroup (by simp)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center (alternatingGroup (Fin 11))) with h | h
  · exact h
  · exfalso
    let u : alternatingGroup (Fin 11) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.sign_swap (by decide)]
      rfl⟩
    let v : alternatingGroup (Fin 11) := ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.sign_swap (by decide)]
      rfl⟩
    have hu : u ∈ center (alternatingGroup (Fin 11)) := h ▸ Subgroup.mem_top u
    have huv : v * u = u * v := Subgroup.mem_center_iff.mp hu v
    have hne : (v * u : alternatingGroup (Fin 11)) ≠ u * v := by
      intro heq
      have := congrArg (fun g : alternatingGroup (Fin 11) => (g : Equiv.Perm (Fin 11)) 0) heq
      revert this
      decide
    exact hne huv

theorem a4_card_sq : Nat.card {x : alternatingGroup (Fin 4) // x ^ 2 = 1} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem a4_mul_sq : ∀ x y : alternatingGroup (Fin 4), x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1 := by
  decide +kernel

theorem a4_no_four : ∀ y : alternatingGroup (Fin 4), y ^ 4 = 1 → y ^ 2 = 1 := by
  decide

theorem a5Center_map {S T : Type*} [Group S] [Group T] (e : S ≃* T) {J : Subgroup S}
    (hA5 : Nonempty ((↥J ⧸ Subgroup.center ↥J) ≃* alternatingGroup (Fin 5))) :
    Nonempty ((↥(J.map (e : S →* T)) ⧸ Subgroup.center ↥(J.map (e : S →* T))) ≃*
      alternatingGroup (Fin 5)) := by
  obtain ⟨f⟩ := hA5
  exact ⟨(QuotientGroup.congr _ _ (J.equivMapOfInjective (e : S →* T) e.injective)
    (Subgroup.map_center_eq _)).symm.trans f⟩

theorem a6aut_pow_four (g : alternatingGroup (Fin 6)) (h : g ^ 8 = 1) : g ^ 4 = 1 := by
  have h1 : (g : Equiv.Perm (Fin 6)) ^ 8 = 1 := by
    have := congrArg Subtype.val h
    simpa using this
  have h2 : orderOf (g : Equiv.Perm (Fin 6)) ∣ 8 := orderOf_dvd_of_pow_eq_one h1
  rw [← Equiv.Perm.lcm_cycleType] at h2
  have h3 : (g : Equiv.Perm (Fin 6)).cycleType.lcm ∣ 4 := by
    rw [Multiset.lcm_dvd]
    intro b hb
    have hb8 : b ∣ 8 := (Multiset.dvd_lcm hb).trans h2
    have hb6 : b ≤ 6 := by
      have := (Multiset.le_sum_of_mem hb).trans
        (Equiv.Perm.sum_cycleType_le (g : Equiv.Perm (Fin 6)))
      simpa using this
    interval_cases b <;> revert hb8 <;> decide
  rw [Equiv.Perm.lcm_cycleType] at h3
  apply Subtype.ext
  simpa using orderOf_dvd_iff_pow_eq_one.mp h3

open Equiv MulAction in
theorem a7_sub_smul {K : Subgroup (alternatingGroup (Fin 7))} (k : K) (x : Fin 7) :
    k • x = ((k : alternatingGroup (Fin 7)) : Perm (Fin 7)) x := rfl

theorem alt3_comm {x y : Equiv.Perm (Fin 3)} (hx : x ∈ alternatingGroup (Fin 3))
    (hy : y ∈ alternatingGroup (Fin 3)) : x * y = y * x := by
  have key : ∀ x y : Equiv.Perm (Fin 3), Equiv.Perm.sign x = 1 → Equiv.Perm.sign y = 1 →
      x * y = y * x := by decide
  exact key x y (Equiv.Perm.mem_alternatingGroup.mp hx) (Equiv.Perm.mem_alternatingGroup.mp hy)

theorem alt4_pow : ∀ g : alternatingGroup (Fin 4), g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide

theorem alt5_center_trivial {H : Type*} [Group H] (e : H ≃* alternatingGroup (Fin 5)) {h : H}
    (hh : ∀ h' : H, h * h' = h' * h) : h = 1 := by
  have hmem : e h ∈ Subgroup.center (alternatingGroup (Fin 5)) := by
    rw [Subgroup.mem_center_iff]
    intro x
    obtain ⟨h', rfl⟩ := e.surjective x
    rw [← map_mul, ← map_mul, ← hh h']
  rw [alternatingGroup.center_eq_bot (by simp)] at hmem
  exact e.injective (by simpa using hmem)

theorem alt6_two_transitive {i j a b : Fin 6} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ σ ∈ alternatingGroup (Fin 6), σ i = a ∧ σ j = b := by
  have h4 : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 6)) (Fin 6) 4 := by
    have h := alternatingGroup.isMultiplyPretransitive (Fin 6)
    simpa using h
  have h2 : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 6)) (Fin 6) 2 :=
    MulAction.isMultiplyPretransitive_of_le (G := alternatingGroup (Fin 6)) (α := Fin 6)
      (m := 2) (n := 4) (by norm_num) (by simp)
  obtain ⟨g, hg1, hg2⟩ := (MulAction.is_two_pretransitive_iff.mp h2) hij hab
  exact ⟨g, g.2, hg1, hg2⟩

theorem alt7_nonab : ∃ a b : alternatingGroup (Fin 7), a * b ≠ b * a :=
  ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    by decide⟩

theorem alt8_nonabelian :
    ∃ a b : alternatingGroup (Fin 8), a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  have : IsMulCommutative (alternatingGroup (Fin 8)) := ⟨⟨fun a b => hcon a b⟩⟩
  have h8 := (alternatingGroup.isMulCommutative_iff_card_le_three (α := Fin 8)).mp this
  simp at h8

theorem alt_five_orders : ∀ z : alternatingGroup (Fin 5), z ^ 2 = 1 ∨ z ^ 3 = 1 ∨ z ^ 5 = 1 := by
  decide +kernel

theorem alt_four_center : ∀ g : alternatingGroup (Fin 4),
    (∀ l : alternatingGroup (Fin 4), g * l = l * g) → g = 1 := by decide

theorem alternatingFour_index_ne_two (M : Subgroup (alternatingGroup (Fin 4))) :
    M.index ≠ 2 := by
  classical
  intro hM
  have hsub' : Subgroup.closure {σ : Equiv.Perm (Fin 4) | σ.IsThreeCycle} ≤
      M.map (alternatingGroup (Fin 4)).subtype := by
    rw [Subgroup.closure_le]
    intro σ hσ
    have hσA : σ ∈ alternatingGroup (Fin 4) := Equiv.Perm.IsThreeCycle.mem_alternatingGroup hσ
    refine ⟨⟨σ, hσA⟩, ?_, rfl⟩
    have h3 : (⟨σ, hσA⟩ : alternatingGroup (Fin 4)) ^ 3 = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow, ← Equiv.Perm.IsThreeCycle.orderOf hσ, pow_orderOf_eq_one]
      rfl
    have hsq := Subgroup.sq_mem_of_index_two hM ((⟨σ, hσA⟩ : alternatingGroup (Fin 4)) ^ 2)
    rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, h3, one_mul] at hsq
    exact hsq
  have hsub : (alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))) ≤
      M.map (alternatingGroup (Fin 4)).subtype := by
    rw [Equiv.Perm.closure_three_cycles_eq_alternating] at hsub'
    exact hsub'
  have htop : M = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hyx⟩ := hsub x.2
    have : y = x := Subtype.ext hyx
    exact this ▸ hy
  rw [htop, Subgroup.index_top] at hM
  exact absurd hM (by norm_num)

set_option maxRecDepth 100000 in
theorem alternatingGroup_five_center : ∀ g : ↥(alternatingGroup (Fin 5)),
    (∀ h : ↥(alternatingGroup (Fin 5)), g * h = h * g) → g = 1 := by
  decide +kernel

theorem alternatingGroup_five_pow_six :
    ∀ g : alternatingGroup (Fin 5), g ^ 6 = 1 → g ^ 2 = 1 ∨ g ^ 3 = 1 := by
  decide +kernel

theorem alternatingGroup_nonabelian {n : ℕ} (hn : 4 ≤ n) :
    ∃ a b : alternatingGroup (Fin n), a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  have : IsMulCommutative (alternatingGroup (Fin n)) := ⟨⟨fun a b => hcon a b⟩⟩
  have h := (alternatingGroup.isMulCommutative_iff_card_le_three (α := Fin n)).mp this
  simp at h
  omega

theorem alternatingSeven_eq_one_of_commute {σ : alternatingGroup (Fin 7)}
    (h : ∀ τ : alternatingGroup (Fin 7), σ * τ = τ * σ) : σ = 1 := by
  have hs : IsSimpleGroup (alternatingGroup (Fin 7)) := alternatingGroup.isSimpleGroup (by norm_num)
  have hσ : σ ∈ Subgroup.center (alternatingGroup (Fin 7)) :=
    Subgroup.mem_center_iff.mpr fun τ => (h τ).symm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (alternatingGroup (Fin 7)))
    with hb | ht
  · rw [hb] at hσ
    exact Subgroup.mem_bot.mp hσ
  · exfalso
    set u : alternatingGroup (Fin 7) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    set v : alternatingGroup (Fin 7) :=
      ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    have huv := Subgroup.mem_center_iff.mp (ht ▸ Subgroup.mem_top u) v
    have := congrArg Subtype.val huv
    revert this
    decide

theorem alternating_five_inversion :
    ∀ g : alternatingGroup (Fin 5), g ^ 3 = 1 →
      ∃ h : alternatingGroup (Fin 5), h * g * h⁻¹ = g⁻¹ := by
  decide +kernel

theorem alternating_four_no_inv :
    ∀ a b : alternatingGroup (Fin 4), a ^ 3 = 1 → a ≠ 1 → b * a * b⁻¹ ≠ a⁻¹ := by
  decide

theorem card_alt7 : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  rfl

theorem card_alt8 : Nat.card (alternatingGroup (Fin 8)) = 20160 := by
  rw [Nat.card_eq_fintype_card, card_alternatingGroup]
  decide

theorem card_alt9 : Nat.card (alternatingGroup (Fin 9)) = 181440 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem card_alt_six : Nat.card ↥(alternatingGroup (Fin 6)) = 2 ^ 3 * 45 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

theorem card_alt_ten : Nat.card (alternatingGroup (Fin 10)) = 1814400 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  rfl

theorem card_alternatingGroup_eleven : Nat.card (alternatingGroup (Fin 11)) = 19958400 := by
  rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
  norm_num [Nat.factorial]

theorem card_alternatingGroup_fin_five : Nat.card ↥(alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

theorem card_alternatingGroup_four : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem card_centralizer_dvd_alt {n : ℕ} (t : alternatingGroup (Fin n)) :
    Nat.card (Subgroup.centralizer {t}) ∣
      Nat.card (Subgroup.centralizer {((t : alternatingGroup (Fin n)) : Equiv.Perm (Fin n))}) := by
  rw [← Subgroup.card_map_of_injective (f := (alternatingGroup (Fin n)).subtype)
    (fun a b h => Subtype.ext h)]
  apply Subgroup.card_dvd_of_le
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x * t = t * x := Subgroup.mem_centralizer_singleton_iff.1 hx
  rw [Subgroup.mem_centralizer_singleton_iff]
  have h := congrArg (fun y : alternatingGroup (Fin n) => (y : Equiv.Perm (Fin n))) hx'
  exact h

theorem card_eq_sixty {G : Type} [Group G] {B : Subgroup G}
    (e : ↥B ≃* alternatingGroup (Fin 5)) : Nat.card ↥B = 60 := by
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  rfl

theorem card_six {X : Type*} [Group X] (e : X ≃* alternatingGroup (Fin 6)) :
    Nat.card X = 360 := by
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem card_three_torsion_alternating :
    (Finset.univ.filter fun x : alternatingGroup (Fin 4) => x ^ 3 = 1).card = 9 := by
  decide +kernel

theorem center_alt7 : Subgroup.center (alternatingGroup (Fin 7)) = ⊥ :=
  alternatingGroup.center_eq_bot (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num)

open Equiv in
open Equiv.Perm in
open Subgroup in
theorem center_alt8_eq_bot : Subgroup.center (alternatingGroup (Fin 8)) = ⊥ := by
  have hs : IsSimpleGroup (alternatingGroup (Fin 8)) :=
    alternatingGroup.isSimpleGroup (by simp)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (alternatingGroup (Fin 8)))
    with h | h
  · exact h
  · exfalso
    have hm1 : (swap (0 : Fin 8) 1 * swap 1 2) ∈ alternatingGroup (Fin 8) := by
      rw [mem_alternatingGroup, Perm.sign_mul, sign_swap (by decide), sign_swap (by decide)]
      norm_num
    have hm2 : (swap (0 : Fin 8) 1 * swap 1 3) ∈ alternatingGroup (Fin 8) := by
      rw [mem_alternatingGroup, Perm.sign_mul, sign_swap (by decide), sign_swap (by decide)]
      norm_num
    have hnc : (swap (0 : Fin 8) 1 * swap 1 2) * (swap 0 1 * swap 1 3) ≠
        (swap (0 : Fin 8) 1 * swap 1 3) * (swap 0 1 * swap 1 2) := by decide
    have ha : (⟨_, hm1⟩ : alternatingGroup (Fin 8)) ∈ Subgroup.center (alternatingGroup (Fin 8)) :=
      h ▸ Subgroup.mem_top _
    have hc := (Subgroup.mem_center_iff.1 ha) ⟨_, hm2⟩
    have hc' : (swap (0 : Fin 8) 1 * swap 1 3) * (swap 0 1 * swap 1 2) =
        (swap (0 : Fin 8) 1 * swap 1 2) * (swap 0 1 * swap 1 3) := congrArg Subtype.val hc
    exact hnc hc'.symm

theorem center_alt_bot {n : ℕ} (hn : 4 ≤ n) :
    Subgroup.center (alternatingGroup (Fin n)) = ⊥ :=
  alternatingGroup.center_eq_bot (by simpa using hn)

theorem center_alt_five : Subgroup.center (alternatingGroup (Fin 5)) = ⊥ := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (alternatingGroup (Fin 5)))
    with h | h
  · exact h
  · exfalso
    have hc : commutator (alternatingGroup (Fin 5)) = ⊥ := by
      rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro x _
      rw [Subgroup.mem_centralizer_iff]
      intro y _
      have hy : y ∈ Subgroup.center (alternatingGroup (Fin 5)) := by
        rw [h]; exact Subgroup.mem_top y
      exact (Subgroup.mem_center_iff.1 hy x).symm
    rw [commutator_alternatingGroup_eq_top (α := Fin 5) (by simp)] at hc
    exact top_ne_bot hc

theorem center_alternatingGroup_six : Subgroup.center (alternatingGroup (Fin 6)) = ⊥ :=
  alternatingGroup.center_eq_bot (by simp)

theorem center_eq_bot_of_equiv_A7 {X : Type*} [Group X] (e : X ≃* alternatingGroup (Fin 7)) :
    Subgroup.center X = ⊥ := by
  have h := alternatingGroup.center_eq_bot (α := Fin 7) (by simp)
  rw [eq_bot_iff]
  intro z hz
  have : e z ∈ Subgroup.center (alternatingGroup (Fin 7)) := by
    rw [Subgroup.mem_center_iff] at hz ⊢
    intro g
    obtain ⟨g, rfl⟩ := e.surjective g
    rw [← map_mul, ← map_mul, hz g]
  rw [h, Subgroup.mem_bot] at this
  rw [Subgroup.mem_bot, ← map_eq_one_iff e e.injective]
  exact this

theorem center_eq_bot_of_equiv_alt6 {Y : Type} [Group Y] (e : Y ≃* alternatingGroup (Fin 6)) :
    Subgroup.center Y = ⊥ := by
  have h := Subgroup.map_center_eq e
  rw [alternatingGroup.center_eq_bot (by simp)] at h
  exact (Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp h

theorem center_eq_bot_of_mulEquiv_alt_seven {X : Type} [Group X]
    (e : X ≃* alternatingGroup (Fin 7)) : Subgroup.center X = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hc : e x ∈ Subgroup.center (alternatingGroup (Fin 7)) := by
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx y]
  rw [alternatingGroup.center_eq_bot (by norm_num : 4 ≤ Nat.card (Fin 7)),
    Subgroup.mem_bot] at hc
  exact Subgroup.mem_bot.mpr (e.injective (hc.trans (map_one e).symm))

theorem centralizer_alt_six (σ : Equiv.Perm (Fin 6))
    (h : ∀ a ∈ alternatingGroup (Fin 6), σ * a = a * σ) : σ = 1 := by
  refine Equiv.ext fun x => ?_
  by_contra hx
  have hx' : σ x ≠ x := hx
  obtain ⟨p, q, hpq, hpx, hpy, hqx, hqy⟩ : ∃ p q : Fin 6, p ≠ q ∧ p ≠ x ∧ p ≠ σ x ∧ q ≠ x ∧
      q ≠ σ x := by
    have : ∀ x y : Fin 6, ∃ p q : Fin 6, p ≠ q ∧ p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y := by decide
    exact this x (σ x)
  set a : Equiv.Perm (Fin 6) := Equiv.swap x p * Equiv.swap p q with ha
  have ha6 : a ∈ alternatingGroup (Fin 6) := by
    rw [Equiv.Perm.mem_alternatingGroup, ha, map_mul, Equiv.Perm.sign_swap (Ne.symm hpx),
      Equiv.Perm.sign_swap hpq]
    decide
  have hax : a x = p := by
    rw [ha, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hpx) (Ne.symm hqx),
      Equiv.swap_apply_left]
  have hay : a (σ x) = σ x := by
    rw [ha, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hpy) (Ne.symm hqy),
      Equiv.swap_apply_of_ne_of_ne hx' (Ne.symm hpy)]
  have hc := congrArg (fun f : Equiv.Perm (Fin 6) => f x) (h a ha6)
  simp only [Equiv.Perm.mul_apply, hax, hay] at hc
  exact hpx (σ.injective hc)

theorem commutator_alt_five : commutator ↥(alternatingGroup (Fin 5)) = ⊤ :=
  commutator_alternatingGroup_eq_top (α := Fin 5) (by simp)

theorem commutator_alt_six : commutator (alternatingGroup (Fin 6)) = ⊤ :=
  commutator_alternatingGroup_eq_top (by simp)

theorem commutator_eq_top_of_alt_five {H : Type*} [Group H] (e : H ≃* alternatingGroup (Fin 5)) :
    commutator H = ⊤ := by
  have hrange : e.toMonoidHom.range = ⊤ := e.range_eq_top
  have h : (commutator H).map e.toMonoidHom = ⊤ := by
    rw [map_commutator_eq, hrange, ← commutator_def,
      commutator_alternatingGroup_eq_top (α := Fin 5) (by simp)]
  refine Subgroup.map_injective (f := e.toMonoidHom) e.injective ?_
  rw [h, Subgroup.map_top, hrange]

theorem commutator_equiv_alternating {Ω : Type*} [Group Ω] {M : Subgroup Ω} {n : ℕ}
    (hn : 5 ≤ n) (e : ↥M ≃* Equiv.Perm (Fin n)) :
    Nonempty (↥⁅M, M⁆ ≃* ↥(alternatingGroup (Fin n))) := by
  have hA : commutator (Equiv.Perm (Fin n)) = alternatingGroup (Fin n) :=
    alternatingGroup.commutator_perm_eq (by simpa using hn)
  have hmap : (commutator ↥M).map e.toMonoidHom = alternatingGroup (Fin n) := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top,
      MonoidHom.range_eq_top.2 e.surjective, ← commutator_def, hA]
  have h1 : (commutator ↥M).map M.subtype = ⁅M, M⁆ := Subgroup.map_subtype_commutator M
  exact ⟨((MulEquiv.subgroupCongr h1.symm).trans
    (Subgroup.equivMapOfInjective _ M.subtype M.subtype_injective).symm).trans
      ((Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).trans
        (MulEquiv.subgroupCongr hmap))⟩

theorem commute_altFour : ∀ a b : alternatingGroup (Fin 4), a * a = 1 → b * b = 1 →
    a * b = b * a := by
  decide

theorem commute_coe {α : Type*} [Fintype α] [DecidableEq α] {g h : alternatingGroup α}
    (hgh : Commute g h) : Commute (g : Equiv.Perm α) (h : Equiv.Perm α) :=
  congrArg Subtype.val hgh.eq

open Equiv Equiv.Perm in
theorem cycleType_eq_of_orderOf_eq_two {t : alternatingGroup (Fin 7)} (ht : orderOf t = 2) :
    (t : Perm (Fin 7)).cycleType = Multiset.replicate 2 2 := by
  have ht' : orderOf (t : Perm (Fin 7)) = 2 := by rw [Subgroup.orderOf_coe, ht]
  obtain ⟨n, hn⟩ := cycleType_prime_order (ht'.symm ▸ Nat.prime_two)
  rw [ht'] at hn
  have hsum := sum_cycleType_le (t : Perm (Fin 7))
  have hsign : sign (t : Perm (Fin 7)) = 1 := mem_alternatingGroup.mp t.2
  rw [sign_of_cycleType, hn] at hsign
  rw [hn] at hsum
  simp only [Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul,
    Fintype.card_fin] at hsum hsign
  have hn2 : n ≤ 2 := by omega
  interval_cases n
  · exact absurd hsign (by decide)
  · exact hn
  · exact absurd hsign (by decide)

theorem eight_dvd_card_alternating_seven : 8 ∣ Nat.card (alternatingGroup (Fin 7)) := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

theorem eq_alt_or_top {H : Subgroup (Equiv.Perm (Fin 6))}
    (hH : alternatingGroup (Fin 6) ≤ H) : H = alternatingGroup (Fin 6) ∨ H = ⊤ := by
  have hdvd := Subgroup.index_dvd_of_le hH
  rw [alternatingGroup.index_eq_two] at hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact Or.inr (Subgroup.index_eq_one.mp h1)
  · left
    have e1 := Subgroup.card_mul_index H
    have e2 := Subgroup.card_mul_index (alternatingGroup (Fin 6))
    rw [h2] at e1
    rw [alternatingGroup.index_eq_two] at e2
    exact (Subgroup.eq_of_le_of_card_ge hH (by omega)).symm

theorem eq_alternatingGroup_of_card {R : Subgroup (Equiv.Perm (Fin 6))}
    (hR : Nat.card R = 360) : R = alternatingGroup (Fin 6) := by
  have hf : (6 : ℕ).factorial = 720 := rfl
  have hidx : R.index = 2 := by
    have h := R.card_mul_index
    have h6 : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
      rw [Nat.card_perm, Nat.card_fin, hf]
    rw [h6, hR] at h
    omega
  have : R.Normal := by
    rw [Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx]
    infer_instance
  have hsq : ∀ x : Equiv.Perm (Fin 6), x ^ 2 ∈ R := by
    intro x
    have h : (x : Equiv.Perm (Fin 6) ⧸ R) ^ Nat.card (Equiv.Perm (Fin 6) ⧸ R) = 1 :=
      pow_card_eq_one'
    have hcard2 : Nat.card (Equiv.Perm (Fin 6) ⧸ R) = 2 := hidx
    rw [hcard2] at h
    have hx2 : ((x ^ 2 : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 6) ⧸ R) = 1 := by
      rw [QuotientGroup.mk_pow]
      exact h
    exact (QuotientGroup.eq_one_iff (x ^ 2)).mp hx2
  have hcyc : ∀ c : Equiv.Perm (Fin 6), c.IsThreeCycle → c ∈ R := by
    intro c hc
    have h3 : c ^ 3 = 1 := by
      have := pow_orderOf_eq_one c
      rwa [Equiv.Perm.IsThreeCycle.orderOf hc] at this
    have h4 : (c ^ 2) ^ 2 = c := by
      calc (c ^ 2) ^ 2 = c ^ 3 * c := by group
        _ = c := by rw [h3, one_mul]
    rw [← h4]
    exact hsq (c ^ 2)
  have hle : alternatingGroup (Fin 6) ≤ R := by
    rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro c hc
    exact hcyc c hc
  have hA : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    rfl
  exact (Subgroup.eq_of_le_of_card_ge hle (hR.trans hA.symm).le).symm

theorem eq_alternatingGroup_of_card_sixty {H : Subgroup (Equiv.Perm (Fin 5))} (h : Nat.card H = 60) :
    H = alternatingGroup (Fin 5) := by
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  have h1 := Subgroup.index_mul_card H
  rw [Nat.card_perm, h] at h1
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have h5 : (5 : ℕ).factorial = 120 := by decide
  rw [h5] at h1
  omega

open scoped Pointwise in
open Equiv Equiv.Perm Subgroup in
theorem eq_alternating_or_eq_top {F : Subgroup (Perm (Fin 7))}
    (hF : alternatingGroup (Fin 7) ≤ F) : F = alternatingGroup (Fin 7) ∨ F = ⊤ := by
  have h := Subgroup.index_dvd_of_le hF
  rw [alternatingGroup.index_eq_two] at h
  rcases (Nat.dvd_prime Nat.prime_two).1 h with h1 | h2
  · exact Or.inr (Subgroup.index_eq_one.1 h1)
  · exact Or.inl (Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2)

open Equiv Equiv.Perm Subgroup in
theorem eq_one_of_comm_alternatingGroup {g : Perm (Fin 8)}
    (h : ∀ a ∈ alternatingGroup (Fin 8), g * a = a * g) : g = 1 := by
  have hsupp : ∀ c ∈ alternatingGroup (Fin 8), ∀ w ∈ c.supportFinset, g w ∈ c.supportFinset := by
    intro c hc w hw
    have h1 : g * c * g⁻¹ = c := by rw [h c hc, mul_inv_cancel_right]
    have h2 := Equiv.Perm.supportFinset_conj (σ := g) (τ := c)
    rw [h1] at h2
    have h3 : g w ∈ c.supportFinset.map g.toEmbedding := Finset.mem_map_of_mem _ hw
    rw [← h2] at h3
    exact h3
  have h3cyc : ∀ x y z : Fin 8, x ≠ y → y ≠ z → x ≠ z → (swap x y * swap y z) ∈
      alternatingGroup (Fin 8) := by
    intro x y z hxy hyz hxz
    rw [mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.sign_swap hyz]
    decide
  have hfin : ∀ x w : Fin 8, w ∈ ({x, x + 1, x + 2} : Finset (Fin 8)) →
      w ∈ ({x, x + 3, x + 4} : Finset (Fin 8)) → w = x := by decide
  have hnd1 : ∀ x : Fin 8, List.Nodup [x, x + 1, x + 2] := by decide
  have hnd2 : ∀ x : Fin 8, List.Nodup [x, x + 3, x + 4] := by decide
  have hne : ∀ x : Fin 8, x ≠ x + 1 ∧ x + 1 ≠ x + 2 ∧ x ≠ x + 2 ∧ x ≠ x + 3 ∧ x + 3 ≠ x + 4 ∧
      x ≠ x + 4 := by decide
  refine Equiv.ext (fun x => ?_)
  have hx1 : g x ∈ (swap x (x + 1) * swap (x + 1) (x + 2)).supportFinset := by
    refine hsupp _ (h3cyc _ _ _ (hne x).1 (hne x).2.1 (hne x).2.2.1) x ?_
    rw [Equiv.Perm.supportFinset_swap_mul_swap (hnd1 x)]
    simp
  have hx2 : g x ∈ (swap x (x + 3) * swap (x + 3) (x + 4)).supportFinset := by
    refine hsupp _ (h3cyc _ _ _ (hne x).2.2.2.1 (hne x).2.2.2.2.1 (hne x).2.2.2.2.2) x ?_
    rw [Equiv.Perm.supportFinset_swap_mul_swap (hnd2 x)]
    simp
  rw [Equiv.Perm.supportFinset_swap_mul_swap (hnd1 x)] at hx1
  rw [Equiv.Perm.supportFinset_swap_mul_swap (hnd2 x)] at hx2
  exact hfin x _ hx1 hx2

open Equiv in
open Equiv.Perm in
theorem eq_one_of_commute_alt {n : ℕ} (h4 : 4 ≤ n) {π : Perm (Fin n)}
    (h : ∀ σ ∈ alternatingGroup (Fin n), π * σ = σ * π) : π = 1 := by
  classical
  refine Equiv.ext fun i => ?_
  rw [Equiv.Perm.one_apply]
  by_contra hne
  set j := π i with hj
  have hji : j ≠ i := hne
  have hcard : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have h2 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hcard' : ({i, j, k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have h2 : ({i, j, k} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard'
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  have hjk : j ≠ k := fun h => hk.2 h.symm
  have hkl : k ≠ l := fun h => hl.2.2 h.symm
  have hjl : j ≠ l := fun h => hl.2.1 h.symm
  have hτ : Equiv.swap j k * Equiv.swap k l ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hjk,
      Equiv.Perm.sign_swap hkl]
    decide
  have h1 := congrArg (fun f : Equiv.Perm (Fin n) => f i) (h _ hτ)
  simp only [Equiv.Perm.mul_apply] at h1
  have hτi : Equiv.swap k l i = i := Equiv.swap_apply_of_ne_of_ne (fun h => hk.1 h.symm)
    (fun h => hl.1 h.symm)
  have hτi' : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne (Ne.symm hji)
    (fun h => hk.1 h.symm)
  rw [hτi, hτi', ← hj] at h1
  have hτj : Equiv.swap j k (Equiv.swap k l j) = k := by
    rw [Equiv.swap_apply_of_ne_of_ne hjk hjl, Equiv.swap_apply_left]
  rw [hτj] at h1
  exact hjk h1

theorem eq_one_of_commute_alternatingGroup {n : ℕ} (hn : 5 ≤ n) {σ : Equiv.Perm (Fin n)}
    (h : ∀ a ∈ alternatingGroup (Fin n), σ * a = a * σ) : σ = 1 := by
  classical
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra hcon
    push Not at hcon
    exact hne (Equiv.ext hcon)
  set j := σ i with hj
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) := by
    have hc : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_two (a := i) (b := j)
      omega
    obtain ⟨e, -, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨e, he⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin n, l ∉ ({i, j, k, σ k} : Finset (Fin n)) := by
    have hc : ({i, j, k, σ k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h1 : ({i, j, k, σ k} : Finset (Fin n)).card ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine (Nat.succ_le_succ (Finset.card_insert_le _ _)).trans ?_
        refine (Nat.succ_le_succ (Nat.succ_le_succ (Finset.card_le_two))).trans ?_
        exact le_rfl
      omega
    obtain ⟨e, -, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨e, he⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
  obtain ⟨hki, hkj⟩ := hk
  obtain ⟨hli, hlj, hlk, hlσ⟩ := hl
  have hij : i ≠ j := fun h' => hi h'.symm
  set a : Equiv.Perm (Fin n) := Equiv.swap i k * Equiv.swap j l with ha
  have ha_mem : a ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, ha, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Ne.symm hki),
      Equiv.Perm.sign_swap (Ne.symm hlj)]
    decide
  have hc := h a ha_mem
  have h1 : σ (a i) = a (σ i) := by
    have := congrArg (fun f : Equiv.Perm (Fin n) => f i) hc
    simpa using this
  have hai : a i = k := by
    have e1 : Equiv.swap j l i = i := Equiv.swap_apply_of_ne_of_ne hij (Ne.symm hli)
    rw [ha, Equiv.Perm.mul_apply, e1, Equiv.swap_apply_left]
  have haj : a j = l := by
    have e1 : Equiv.swap j l j = l := Equiv.swap_apply_left j l
    rw [ha, Equiv.Perm.mul_apply, e1, Equiv.swap_apply_of_ne_of_ne hli hlk]
  rw [hai, ← hj, haj] at h1
  exact hlσ h1.symm

theorem eq_one_of_forall_commute : ∀ σ : Equiv.Perm (Fin 4),
    (∀ a : alternatingGroup (Fin 4), σ * a = a * σ) → σ = 1 := by
  decide

open scoped commutatorElement in
open Subgroup in
theorem eq_one_of_forall_commute_alternatingGroup_six {σ : alternatingGroup (Fin 6)}
    (h : ∀ τ, σ * τ = τ * σ) : σ = 1 := by
  have hs : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  have hσ : σ ∈ center (alternatingGroup (Fin 6)) := mem_center_iff.mpr fun τ => (h τ).symm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center (alternatingGroup (Fin 6))) with hc | hc
  · rwa [hc, mem_bot] at hσ
  · exfalso
    let a : alternatingGroup (Fin 6) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    let b : alternatingGroup (Fin 6) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    have ha : a ∈ center (alternatingGroup (Fin 6)) := hc ▸ mem_top a
    exact absurd (mem_center_iff.mp ha b) (by decide)

theorem eq_top_of_alt_le_of_odd {N : ℕ} {K : Subgroup (Equiv.Perm (Fin N))}
    (hK : alternatingGroup (Fin N) ≤ K) {t : Equiv.Perm (Fin N)} (ht : t ∈ K)
    (hts : Equiv.Perm.sign t = -1) : K = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg
  · exact hK (Equiv.Perm.mem_alternatingGroup.2 hg)
  · have h1 : g * t ∈ K := hK (Equiv.Perm.mem_alternatingGroup.2 (by
      rw [map_mul, hg, hts]
      decide))
    have := K.mul_mem h1 (K.inv_mem ht)
    rwa [mul_inv_cancel_right] at this

open Equiv Equiv.Perm in
theorem eq_top_of_alt_odd {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {H : Subgroup (Perm Ω)}
    (hA : alternatingGroup Ω ≤ H) {t : Perm Ω} (ht : t ∈ H) (hs : sign t = -1) : H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  by_cases hg : sign g = 1
  · exact hA (mem_alternatingGroup.2 hg)
  · have hg' : sign g = -1 := by
      rcases Int.units_eq_one_or (sign g) with h | h
      · exact absurd h hg
      · exact h
    have h1 : g * t ∈ alternatingGroup Ω := by
      rw [mem_alternatingGroup, map_mul, hg', hs]; rfl
    have h2 : g = (g * t) * t⁻¹ := by group
    rw [h2]
    exact H.mul_mem (hA h1) (H.inv_mem ht)

theorem even_natCard_alternatingGroup_six : Even (Nat.card ↥(alternatingGroup (Fin 6))) := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem exists_alt_apply (i j : Fin 5) : ∃ σ ∈ alternatingGroup (Fin 5), σ i = j := by
  revert i j
  simp only [Equiv.Perm.mem_alternatingGroup]
  decide +kernel

theorem exists_alt_map {k : ℕ} (hk : 3 ≤ k) (p₀ p : Fin k) :
    ∃ σ ∈ alternatingGroup (Fin k), σ p₀ = p := by
  by_cases hp : p = p₀
  · exact ⟨1, Subgroup.one_mem _, by rw [hp]; rfl⟩
  obtain ⟨q, hq₀, hqp⟩ : ∃ q : Fin k, q ≠ p₀ ∧ q ≠ p := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (Fin k)) ⊆ {p₀, p} := fun q _ => by
      by_cases hq : q = p₀
      · simp [hq]
      · simp [h q hq]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_insert_le p₀ ({p} : Finset (Fin k))
    rw [Finset.card_singleton] at h2
    omega
  refine ⟨Equiv.swap p₀ q * Equiv.swap p₀ p, ?_, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Ne.symm hq₀),
      Equiv.Perm.sign_swap (Ne.symm hp)]
    rfl
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp (Ne.symm hqp)]

theorem exists_alt_two_trans {Q : Type*} [Fintype Q] [DecidableEq Q] (hQ : 4 ≤ Fintype.card Q)
    {p q p' q' : Q} (hpq : p ≠ q) (hpq' : p' ≠ q') :
    ∃ σ ∈ alternatingGroup Q, σ p = p' ∧ σ q = q' := by
  have h2t : MulAction.IsMultiplyPretransitive (alternatingGroup Q) Q 2 := by
    have : MulAction.IsMultiplyPretransitive (alternatingGroup Q) Q (Nat.card Q - 2) :=
      alternatingGroup.isMultiplyPretransitive Q
    have hsub : 2 ≤ Nat.card Q - 2 := by
      rw [Nat.card_eq_fintype_card]
      omega
    exact MulAction.isMultiplyPretransitive_of_le (m := 2) (n := Nat.card Q - 2) hsub
      (Nat.sub_le _ _)
  obtain ⟨g, hgp, hgq⟩ := MulAction.is_two_pretransitive_iff.mp h2t hpq hpq'
  exact ⟨g, g.2, by simpa only [MulAction.subgroup_smul_def, Equiv.Perm.smul_def] using hgp,
    by simpa only [MulAction.subgroup_smul_def, Equiv.Perm.smul_def] using hgq⟩

open Equiv in
open Equiv.Perm in
theorem exists_injective_pi_alt {k m n : ℕ} (h : k * m ≤ n) :
    ∃ φ : (Fin k → alternatingGroup (Fin m)) →* alternatingGroup (Fin n), Function.Injective φ := by
  classical
  let ψ : (Fin k → Perm (Fin m)) →* Perm (Fin k × Fin m) :=
    { toFun := fun σ => Equiv.prodCongrRight σ
      map_one' := Equiv.ext fun _ => rfl
      map_mul' := fun _ _ => Equiv.ext fun _ => rfl }
  have hψ : Function.Injective ψ := fun σ τ hστ => funext fun a => Equiv.ext fun b => by
    have := congrArg (fun f : Perm (Fin k × Fin m) => (f (a, b)).2) hστ
    simpa [ψ] using this
  obtain ⟨ι⟩ : Nonempty (Fin k × Fin m ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let χ : (Fin k → alternatingGroup (Fin m)) →* Perm (Fin n) :=
    (viaEmbeddingHom ι).comp (ψ.comp ((alternatingGroup (Fin m)).subtype.compLeft (Fin k)))
  have hχ : ∀ x, χ x ∈ alternatingGroup (Fin n) := fun x => by
    rw [mem_alternatingGroup]
    simp only [χ, MonoidHom.comp_apply, viaEmbeddingHom_apply, viaEmbedding, sign_extendDomain]
    change sign (Equiv.prodCongrRight _) = 1
    rw [sign_prodCongrRight]
    exact Finset.prod_eq_one fun i _ => (x i).2
  refine ⟨χ.codRestrict _ hχ, (MonoidHom.injective_codRestrict _ _ _).mpr ?_⟩
  refine (viaEmbeddingHom_injective ι).comp (hψ.comp fun x y hxy => funext fun i => ?_)
  exact Subtype.ext (congrFun hxy i)

theorem exists_noncomm_alt9 : ∃ a b : alternatingGroup (Fin 9), a * b ≠ b * a := by
  refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 0 2, ?_⟩, ⟨Equiv.swap 0 1 * Equiv.swap 0 3, ?_⟩, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · intro h
    have := congrArg Subtype.val h
    revert this
    decide

theorem exists_orderOf_eq_four_alternating_six : ∃ x : ↥(alternatingGroup (Fin 6)), orderOf x = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 4 5
  have hσ : σ ∈ alternatingGroup (Fin 6) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
  refine ⟨⟨σ, hσ⟩, ?_⟩
  rw [Subgroup.orderOf_mk]
  have h1 : ¬ σ ^ 2 ^ 1 = 1 := by decide
  have h2 : σ ^ 2 ^ (1 + 1) = 1 := by decide
  exact orderOf_eq_prime_pow h1 h2

theorem exists_orderOf_five_alternatingGroup_five : ∃ x : alternatingGroup (Fin 5), orderOf x = 5 := by
  refine ⟨⟨finRotate 5,
    Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 2)⟩, ?_⟩
  simp only [Subgroup.orderOf_mk]
  rw [(isCycle_finRotate_of_le (n := 5) (by norm_num : 2 ≤ 5)).orderOf,
    supportFinset_finRotate_of_le (n := 5) (by norm_num : 2 ≤ 5)]
  simp

theorem exists_orderOf_five_alternating_six : ∃ a : alternatingGroup (Fin 6), orderOf a = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, by
    rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ?_⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem exists_orderOf_three_alt {m : ℕ} (hm : 3 ≤ m) :
    ∃ g : alternatingGroup (Fin m), orderOf g = 3 := by
  set a : Fin m := ⟨0, by omega⟩
  set b : Fin m := ⟨1, by omega⟩
  set c : Fin m := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have h : (Equiv.swap a b * Equiv.swap a c).IsThreeCycle :=
    Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc
  exact ⟨⟨_, h.mem_alternatingGroup⟩, by rw [Subgroup.orderOf_mk]; exact h.orderOf⟩

theorem exists_order_three_alt5 : ∃ c : alternatingGroup (Fin 5), orderOf c = 3 := by
  let c : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
  refine ⟨c, ?_⟩
  apply orderOf_eq_prime
  · apply Subtype.ext
    show (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) ^ 3 = 1
    decide
  · intro h
    have := congrArg Subtype.val h
    revert this
    decide

theorem finRotate_three_mem : finRotate 3 ∈ alternatingGroup (Fin 3) := by
  rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]
  decide

theorem fld_card_alt_le {S : Type} [Group S] {n : ℕ} (hn : n = 5 ∨ n = 6 ∨ n = 8)
    (e : S ≃* alternatingGroup (Fin n)) : Nat.card S ≤ 20160 := by
  rw [Nat.card_congr e.toEquiv]
  rcases hn with rfl | rfl | rfl <;>
    · rw [nat_card_alternatingGroup]
      norm_num [Nat.factorial]

open Equiv in
theorem gens_mem : swap (0 : Fin 6) 1 * swap 1 2 ∈ alternatingGroup (Fin 6) ∧
    swap (1 : Fin 6) 2 * swap 2 3 ∈ alternatingGroup (Fin 6) ∧
    swap (2 : Fin 6) 3 * swap 3 4 ∈ alternatingGroup (Fin 6) ∧
    swap (3 : Fin 6) 4 * swap 4 5 ∈ alternatingGroup (Fin 6) := by
  simp only [Perm.mem_alternatingGroup]
  decide

theorem le_alternatingGroup_of_perfect {n : ℕ} {W : Subgroup (Equiv.Perm (Fin n))}
    (hW : ⁅W, W⁆ = W) : W ≤ alternatingGroup (Fin n) := by
  rw [← hW]
  exact (Subgroup.commutator_mono le_top le_top).trans alternatingGroup.commutator_perm_le

theorem lka_card_of_alt5 {K : Type} [Group K] (e : K ≃* alternatingGroup (Fin 5)) : Nat.card K = 60 := by
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup]
  norm_num [Nat.factorial]

theorem map_alternatingGroup_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    (alternatingGroup α).map e.permCongrHom.toMonoidHom = alternatingGroup β := by
  refine le_antisymm ?_ ?_
  · rintro σ ⟨τ, hτ, hτσ⟩
    rw [← hτσ]
    have hτ' : Equiv.Perm.sign τ = 1 := hτ
    show Equiv.Perm.sign (e.permCongr τ) = 1
    simpa using hτ'
  · intro σ hσ
    refine ⟨e.symm.permCongr σ, ?_, ?_⟩
    · have hσ' : Equiv.Perm.sign σ = 1 := hσ
      show Equiv.Perm.sign (e.symm.permCongr σ) = 1
      simpa using hσ'
    · ext x
      simp [Equiv.permCongr_apply]

theorem map_conj_alternatingGroup {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (alternatingGroup (Fin N)).map (MulAut.conj π).toMonoidHom = alternatingGroup (Fin N) := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact (alternatingGroup.normal (α := Fin N)).conj_mem g hg π
  · intro g hg
    refine ⟨π⁻¹ * g * π, ?_, ?_⟩
    · have := (alternatingGroup.normal (α := Fin N)).conj_mem g hg π⁻¹
      rwa [inv_inv] at this
    · simp [MulAut.conj_apply, mul_assoc]

theorem mem_alt_c1 :
    (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide

open Equiv in
open Equiv.Perm in
theorem mem_alt_c2 : (swap 2 3 * swap 3 4 : Perm (Fin 5)) ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide

theorem mem_alt_of_pow_three {N : ℕ} {g : Equiv.Perm (Fin N)} (h : g ^ 3 = 1) :
    g ∈ alternatingGroup (Fin N) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  have h1 : Equiv.Perm.sign g ^ 3 = 1 := by
    rw [← map_pow, h, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h2 | h2
  · exact h2
  · rw [h2] at h1
    exact absurd h1 (by decide)

theorem mem_alternatingGroup_of_pow_three {σ : Equiv.Perm (Fin 5)} (h3 : σ ^ 3 = 1) :
    σ ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  have h := congrArg Equiv.Perm.sign h3
  rw [map_pow, map_one] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · exact h1
  · rw [h1] at h
    exact absurd h (by decide)

theorem nonempty_center_quot_of_alt {X : Type*} [Group X] {m : ℕ} (hm : 4 ≤ m)
    (e : X ≃* alternatingGroup (Fin m)) :
    Nonempty (X ⧸ Subgroup.center X ≃* alternatingGroup (Fin m)) := by
  have hc : Subgroup.center (alternatingGroup (Fin m)) = ⊥ :=
    alternatingGroup.center_eq_bot (by simpa using hm)
  have hmap : (Subgroup.center X).map e.toMonoidHom = Subgroup.center (alternatingGroup (Fin m)) :=
    Subgroup.map_center_eq e
  exact ⟨(QuotientGroup.congr _ _ e hmap).trans
    ((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot)⟩

theorem nontrivial_alt {n : ℕ} (hn : 3 ≤ n) : Nontrivial (alternatingGroup (Fin n)) :=
  alternatingGroup.nontrivial_of_three_le_card (by simpa using hn)

theorem normal_perfect_eq_alt8 {K : Subgroup (Equiv.Perm (Fin 8))} (hn : K.Normal)
    (hperf : commutator ↥K = ⊤) (hbot : K ≠ ⊥) : K = alternatingGroup (Fin 8) := by
  have hle : K ≤ alternatingGroup (Fin 8) := by
    intro k hk
    have hker := Group.Abelianization.commutator_le_ker
      ((Equiv.Perm.sign : Equiv.Perm (Fin 8) →* ℤˣ).comp K.subtype)
    have hmem : (⟨k, hk⟩ : ↥K) ∈ commutator ↥K := by rw [hperf]; trivial
    have := hker hmem
    simpa [Equiv.Perm.mem_alternatingGroup] using this
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 8)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hKn : (K.subgroupOf (alternatingGroup (Fin 8))).Normal := hn.subgroupOf _
  rcases hsimple.eq_bot_or_eq_top_of_normal (K.subgroupOf (alternatingGroup (Fin 8))) with h | h
  · exfalso
    apply hbot
    rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hle hx⟩ : ↥(alternatingGroup (Fin 8))) ∈ K.subgroupOf (alternatingGroup (Fin 8)) := hx
    rw [h, Subgroup.mem_bot] at this
    have := congrArg Subtype.val this
    simpa using this
  · exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp h)

theorem not_dvd_card_alt {n : ℕ} (h5 : 5 ≤ n) (h8 : n ≤ 8) :
    ¬ 27 ∣ Nat.card (alternatingGroup (Fin n)) := by
  interval_cases n <;> rw [nat_card_alternatingGroup] <;>
    simp [Nat.card_eq_fintype_card, Nat.factorial]

theorem not_dvd_card_alt7 : ¬ 27 ∣ Nat.card (alternatingGroup (Fin 7)) := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

theorem not_dvd_card_alt_prod {p : ℕ} (hp : p.Prime) :
    ¬ p ^ 3 ∣ Nat.card (alternatingGroup (Fin p) × alternatingGroup (Fin p)) := by
  intro h
  rw [Nat.card_prod] at h
  have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.2 hp.two_le
  have h2a := two_mul_nat_card_alternatingGroup (α := Fin p)
  rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin p)), Fintype.card_perm,
    Fintype.card_fin] at h2a
  set a := Nat.card (alternatingGroup (Fin p)) with ha
  have h3 : p ^ 3 ∣ p.factorial * p.factorial := by
    rw [← h2a]
    exact h.trans ⟨4, by ring⟩
  have hfac : p.factorial = p * (p - 1).factorial := (Nat.mul_factorial_pred hp.pos.ne').symm
  rw [hfac] at h3
  have h3' : p ^ 2 * p ∣ p ^ 2 * ((p - 1).factorial * (p - 1).factorial) := by
    calc p ^ 2 * p = p ^ 3 := by ring
      _ ∣ p * (p - 1).factorial * (p * (p - 1).factorial) := h3
      _ = p ^ 2 * ((p - 1).factorial * (p - 1).factorial) := by ring
  have h4 : p ∣ (p - 1).factorial * (p - 1).factorial := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) h3'
  rcases (Nat.Prime.dvd_mul hp).1 h4 with h5 | h5 <;>
    · have := (hp.dvd_factorial).1 h5
      have := hp.pos
      omega

theorem perm3_mem_alternating_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ alternatingGroup (Fin 3) ↔ σ ^ 3 = 1 := by
  rw [Equiv.Perm.mem_alternatingGroup]
  revert σ
  decide

theorem perm5_eq_one_of_centralizes :
    ∀ σ : Equiv.Perm (Fin 5), (∀ g : alternatingGroup (Fin 5),
      σ * (g : Equiv.Perm (Fin 5)) = (g : Equiv.Perm (Fin 5)) * σ) → σ = 1 := by
  decide +kernel

theorem perm_eq_one_of_comm_alt (σ : Equiv.Perm (Fin 8))
    (h : ∀ τ ∈ alternatingGroup (Fin 8), σ * τ = τ * σ) : σ = 1 := by
  refine Equiv.ext fun i => ?_
  show σ i = i
  by_contra hne'
  have hfin : ∃ a b : Fin 8, a ≠ b ∧ a ≠ i ∧ a ≠ σ i ∧ b ≠ i ∧ b ≠ σ i := by
    have key : ∀ i j : Fin 8, ∃ a b : Fin 8, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j := by decide
    exact key i (σ i)
  obtain ⟨a, b, hab, hai, haj, hbi, hbj⟩ := hfin
  let c : Equiv.Perm (Fin 8) := Equiv.swap i a * Equiv.swap a b
  have hc : c ∈ alternatingGroup (Fin 8) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hai.symm,
      Equiv.Perm.sign_swap hab]
    rfl
  have h1 := congrArg (fun p : Equiv.Perm (Fin 8) => p i) (h c hc)
  simp only [Equiv.Perm.mul_apply] at h1
  have hci : c i = a := by
    show Equiv.swap i a (Equiv.swap a b i) = a
    rw [Equiv.swap_apply_of_ne_of_ne hai.symm hbi.symm, Equiv.swap_apply_left]
  have hcj : c (σ i) = σ i := by
    show Equiv.swap i a (Equiv.swap a b (σ i)) = σ i
    rw [Equiv.swap_apply_of_ne_of_ne haj.symm hbj.symm,
      Equiv.swap_apply_of_ne_of_ne hne' haj.symm]
  have h2 : (σ * c) i = (c * σ) i := h1
  simp only [Equiv.Perm.mul_apply, hci, hcj] at h2
  exact hai (σ.injective h2)

open Equiv Subgroup in
set_option linter.unusedSectionVars false in
theorem perm_five_central (n : Perm (Fin 5))
    (h : ∀ a ∈ alternatingGroup (Fin 5), n * a = a * n) : n = 1 := by
  have key : ∀ n : Perm (Fin 5), n * (swap 0 1 * swap 1 2) = (swap 0 1 * swap 1 2) * n →
      n * (finRotate 5) = (finRotate 5) * n → n = 1 := by decide +kernel
  exact key n (h _ (Perm.mem_alternatingGroup.2 (by decide +kernel)))
    (h _ (Perm.mem_alternatingGroup.2 (by decide +kernel)))

theorem perm_mem_alternatingGroup_of_pow_three {π : Equiv.Perm (Fin 6)} (h : π ^ 3 = 1) :
    π ∈ alternatingGroup (Fin 6) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  have h3 := congrArg Equiv.Perm.sign h
  rw [map_pow, map_one] at h3
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1
  · exact h1
  · rw [h1] at h3
    exact absurd h3 (by decide)

theorem qsAlt_prime_dvd_card {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ Nat.card (alternatingGroup (Fin p)) := by
  have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp.two_le
  have h3 : 2 ≤ p - 1 := by have := hp.two_le; omega
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  apply Nat.dvd_div_of_mul_dvd
  rw [← Nat.mul_factorial_pred hp.ne_zero, mul_comm 2 p]
  exact Nat.mul_dvd_mul_left p (Nat.dvd_factorial two_pos h3)

theorem range_eq_or_top {X : Subgroup (Equiv.Perm (Fin 5))}
    (h : alternatingGroup (Fin 5) ≤ X) : X = alternatingGroup (Fin 5) ∨ X = ⊤ := by
  have h2 : (alternatingGroup (Fin 5)).index = 2 := alternatingGroup.index_eq_two
  have key := Subgroup.relIndex_mul_index h
  rw [h2] at key
  have hd : X.index ∣ 2 := ⟨(alternatingGroup (Fin 5)).relIndex X, by rw [← key, mul_comm]⟩
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h1
  · exact Or.inr (Subgroup.index_eq_one.1 h1)
  · rw [h1] at key
    have h3 : (alternatingGroup (Fin 5)).relIndex X = 1 := by omega
    exact Or.inl (le_antisymm (Subgroup.relIndex_eq_one.1 h3) h)

theorem sec4F_exists_alt (i j : Fin 7) : ∃ σ ∈ alternatingGroup (Fin 7), σ i = j := by
  by_cases hij : i = j
  · exact ⟨1, one_mem _, by simp [hij]⟩
  · have hex : ∀ i j : Fin 7, ∃ k l : Fin 7, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
      decide +kernel
    obtain ⟨k, l, hki, hkj, hli, hlj, hkl⟩ := hex i j
    refine ⟨Equiv.swap i j * Equiv.swap k l, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij,
        Equiv.Perm.sign_swap hkl]
      decide
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki.symm hli.symm,
        Equiv.swap_apply_left]

open scoped commutatorElement in
open Equiv in
open Equiv.Perm in
open Subgroup in
theorem sign_eq_neg_one_of_not_mem {σ : Perm (Fin 7)} (h : σ ∉ alternatingGroup (Fin 7)) :
    Equiv.Perm.sign σ = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · exact absurd (Equiv.Perm.mem_alternatingGroup.2 h1) h
  · exact h1

theorem sign_two_swaps {n : ℕ} (a b c d : Fin n) (h₁ : a ≠ b) (h₂ : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ∈ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h₁,
    Equiv.Perm.sign_swap h₂]
  decide

set_option maxRecDepth 100000 in
theorem sq_eq_one_of_pow_four_alternating_five : ∀ g : ↥(alternatingGroup (Fin 5)), g ^ 4 = 1 → g ^ 2 = 1 := by
  decide +kernel

open Equiv in
open Equiv.Perm in
open Subgroup in
theorem swap_mul_swap_mem {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    swap a b * swap c d ∈ alternatingGroup (Fin n) := by
  rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hab, Perm.sign_swap hcd]
  rfl

open Equiv in
set_option maxRecDepth 100000 in
theorem swap_mul_swap_mem_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α] {a b c d : α} (hab : a ≠ b)
    (hcd : c ≠ d) : swap a b * swap c d ∈ alternatingGroup α := by
  rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hab, Perm.sign_swap hcd]
  rfl

theorem three_dvd_card_alternating (n : ℕ) (hn : 3 ≤ n) :
    3 ∣ Nat.card (alternatingGroup (Fin n)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm,
      Fintype.card_fin]
  have h3 : 3 ∣ n.factorial := Nat.dvd_factorial (by norm_num) hn
  rw [← h] at h3
  exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h3

theorem three_dvd_card_alternatingGroup {n : ℕ} (hn : 3 ≤ n) : 3 ∣ Nat.card (alternatingGroup (Fin n)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h1 := two_mul_nat_card_alternatingGroup (α := Fin n)
  rw [Nat.card_perm, Nat.card_fin] at h1
  have h3 : 3 ∣ n.factorial := Nat.dvd_factorial (by norm_num) hn
  rw [← h1] at h3
  exact (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h3)

theorem two_dvd_card_alternatingGroup_six : 2 ∣ Nat.card (alternatingGroup (Fin 6)) := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

section

open Equiv Equiv.Perm
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem involution_cycle_data {σ : Perm Ω} (h : σ * σ = 1) :
    σ.supportFinset.card = 2 * σ.cycleType.card ∧ sign σ = (-1) ^ σ.cycleType.card := by
  have h2 : σ ^ 2 = 1 := by rw [sq]; exact h
  have hct : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
    Equiv.Perm.cycleType_of_pow_prime_eq_one h2
  have hsum : σ.supportFinset.card = 2 * σ.cycleType.card := by
    rw [← Equiv.Perm.sum_cycleType]
    conv_lhs => rw [hct]
    simp [mul_comm]
  refine ⟨hsum, ?_⟩
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, hsum, show 2 * σ.cycleType.card +
    σ.cycleType.card = σ.cycleType.card * 2 + σ.cycleType.card by ring, pow_add, pow_mul',
    neg_one_sq, one_pow, one_mul]

end

section

open Subgroup Equiv
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {n : ℕ}

omit [Finite G] in
theorem comm_of_perm_comm (e : L ≃* alternatingGroup (Fin n)) {x w : G} (hx : x ∈ L) (hw : w ∈ L)
    (hxw : ((e ⟨x, hx⟩ : alternatingGroup (Fin n)) : Perm (Fin n)) *
      ((e ⟨w, hw⟩ : alternatingGroup (Fin n)) : Perm (Fin n)) =
        ((e ⟨w, hw⟩ : alternatingGroup (Fin n)) : Perm (Fin n)) *
          ((e ⟨x, hx⟩ : alternatingGroup (Fin n)) : Perm (Fin n))) : x * w = w * x := by
  have h1 : e (⟨x, hx⟩ * ⟨w, hw⟩) = e (⟨w, hw⟩ * ⟨x, hx⟩) := by
    rw [map_mul, map_mul]
    exact Subtype.ext hxw
  exact congrArg Subtype.val (e.injective h1)

end

section

open Subgroup Equiv
variable {G : Type} [Group G] {L : Subgroup G} {n : ℕ} (e : L ≃* alternatingGroup (Fin n))

theorem orderOf_perm_of_mem {y : G} (hy : y ∈ L) (hy2 : orderOf y = 2) :
    orderOf ((e ⟨y, hy⟩ : alternatingGroup (Fin n)) : Perm (Fin n)) = 2 := by
  rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, Subgroup.orderOf_mk, hy2]

end

section

open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_of_iso (e : G ≃* alternatingGroup (Fin 7)) :
    Nat.card G = 2520 := by
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_eq_fintype_card]
  decide

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type*} [Group X] {K : Subgroup X}

theorem card_of_alt5 (e : ↥K ≃* alternatingGroup (Fin 5)) : Nat.card ↥K = 60 := by
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup]
  decide

end

section

variable {m : ℕ}

theorem exists_alt_pair (hm : 4 ≤ m) {a b i j : Fin m} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ ∈ alternatingGroup (Fin m), σ a = i ∧ σ b = j := by
  have h1 := alternatingGroup.isMultiplyPretransitive (Fin m)
  have hcard : Nat.card (Fin m) = m := by simp
  rw [hcard] at h1
  have h2 : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin m)) (Fin m) 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := m - 2) (by omega) (by omega)
  obtain ⟨g, hga, hgb⟩ := (MulAction.is_two_pretransitive_iff.1 h2) hab hij
  exact ⟨(g : Equiv.Perm (Fin m)), g.2, hga, hgb⟩

end

section

variable {n : ℕ}

theorem center_alt_eq_bot (hn : 5 ≤ n) : Subgroup.center (alternatingGroup (Fin n)) = ⊥ :=
  alternatingGroup.center_eq_bot (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)

end

section

theorem A5_invol_conj :
    ∀ g g' : alternatingGroup (Fin 5), g ^ 2 = 1 → g ≠ 1 → g' ^ 2 = 1 → g' ≠ 1 →
      ∃ c : alternatingGroup (Fin 5), c * g * c⁻¹ = g' := by
  decide +kernel

theorem M0_conjNormal_val (σ : Equiv.Perm (Fin 8)) (h : alternatingGroup (Fin 8)) :
    ((MulAut.conjNormal σ h : alternatingGroup (Fin 8)) : Equiv.Perm (Fin 8)) =
      σ * (h : Equiv.Perm (Fin 8)) * σ⁻¹ := by
  simp [MulAut.conjNormal_apply]

theorem a4_gen_odd : ∀ g : alternatingGroup (Fin 4),
    ∃ a b : alternatingGroup (Fin 4), a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ g = a * b := by
  decide

lemma a5_involution_conj :
    ∀ x y : alternatingGroup (Fin 5), x * x = 1 → x ≠ 1 → y * y = 1 → y ≠ 1 →
      ∃ g : alternatingGroup (Fin 5), g * x * g⁻¹ = y := by
  decide +kernel

lemma a5ob_conj_inv :
    ∀ x : alternatingGroup (Fin 5), ∃ y, y * x * y⁻¹ = x⁻¹ := by
  decide +kernel

theorem alt5_perfect : ⁅alternatingGroup (Fin 5), alternatingGroup (Fin 5)⁆ =
    alternatingGroup (Fin 5) :=
  commutator_alternatingGroup_eq_self (by simp)

theorem alt8_order_six : ∃ x : alternatingGroup (Fin 8), orderOf x = 6 := by
  refine ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 3 4 * Equiv.swap 5 6), ?_⟩, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup]
    decide
  · rw [Subgroup.orderOf_mk, orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, ?_⟩
    intro m hm hm0
    interval_cases m <;> decide

theorem alternatingGroup_five_central_eq_one :
    ∀ g : alternatingGroup (Fin 5), (∀ h : alternatingGroup (Fin 5), h * g = g * h) → g = 1 := by
  decide +kernel

theorem alternatingGroup_six_not_comm_kz3b : ¬ (∀ a b : alternatingGroup (Fin 6), a * b = b * a) := fun h => by
  have := (alternatingGroup.isMulCommutative_iff_card_le_three (α := Fin 6)).1 ⟨⟨h⟩⟩
  simp at this

theorem alternating_four_involutions_comm : ∀ a b : alternatingGroup (Fin 4), a ^ 2 = 1 →
    b ^ 2 = 1 → a * b = b * a := by
  decide

theorem burnsideI22P46_perm5_normal (M : Subgroup (Equiv.Perm (Fin 5))) [M.Normal] :
    M = ⊥ ∨ alternatingGroup (Fin 5) ≤ M := by
  by_cases h : M = ⊥
  · exact Or.inl h
  · exact Or.inr (Equiv.Perm.alternatingGroup_le_of_normal (by simp)
      ((Subgroup.nontrivial_iff_ne_bot M).2 h))

theorem cSideShape_card_centralizer_one_a5 :
    Nat.card ↥(Subgroup.centralizer ({1} : Set (alternatingGroup (Fin 5)))) = 60 := by
  have htop : Subgroup.centralizer ({1} : Set (alternatingGroup (Fin 5))) = ⊤ := by
    rw [Subgroup.centralizer_eq_top_iff_subset]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Subgroup.mem_center_iff.mpr fun g => by simp
  rw [htop, Subgroup.card_top, nat_card_alternatingGroup, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  norm_num

theorem card_A8_factorization :
    (Nat.card (alternatingGroup (Fin 8))).factorization 2 = 6 := by
  have h1 : Nat.card (alternatingGroup (Fin 8)) = 20160 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup]
    simp [Nat.factorial]
  rw [h1, Nat.factorization_def _ Nat.prime_two]
  have h2 : (20160 : ℕ) = 2 ^ 6 * 315 := by norm_num
  rw [h2, Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_prime_pow]
  have h3 : multiplicity 2 315 = 0 :=
    multiplicity_eq_zero_of_not_dvd (by norm_num)
  omega

theorem card_alternating_ne {n : ℕ} (h5 : 5 ≤ n) (h8 : n ≤ 8) :
    Nat.card ↥(alternatingGroup (Fin n)) ≠ 1080 := by
  interval_cases n <;> rw [nat_card_alternatingGroup, Nat.card_fin] <;> decide

theorem card_eq_60_of_alt5 {X : Type} [Group X] (h : Nonempty (X ≃* alternatingGroup (Fin 5))) :
    Nat.card X = 60 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
  rfl

theorem card_eq_of_altSix {X : Type} [Group X]
    (h : Nonempty (X ≃* alternatingGroup (Fin 6))) : Nat.card X = 360 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
  norm_num

theorem card_hat6 {Q : Type} [Group Q] [Finite Q] (hZ3 : Nat.card (Subgroup.center Q) = 3)
    (e : Q ⧸ Subgroup.center Q ≃* alternatingGroup (Fin 6)) : Nat.card Q = 1080 := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center Q), hZ3,
    Nat.card_congr e.toEquiv, nat_card_alternatingGroup]
  norm_num [Nat.factorial]

open scoped Matrix in
open Equiv in
theorem card_le_sixty_of_lt {K : Subgroup (Perm (Fin 6))}
    (hK : K ≤ alternatingGroup (Fin 6)) (hne : K ≠ alternatingGroup (Fin 6)) :
    Nat.card K ≤ 60 := by
  have hs : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  have hcard : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  set K' := K.subgroupOf (alternatingGroup (Fin 6))
  have hK' : K' ≠ ⊤ := fun h => hne (le_antisymm hK (Subgroup.subgroupOf_eq_top.1 h))
  have hcore : K'.normalCore = ⊥ := by
    rcases K'.normalCore_normal.eq_bot_or_eq_top with h | h
    · exact h
    · exact absurd (top_le_iff.1 (h ▸ K'.normalCore_le)) hK'
  have h1 := K'.index_normalCore_le_factorial_index
  rw [hcore, Subgroup.index_bot, hcard] at h1
  have h2 := K'.index_mul_card
  rw [hcard, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK).toEquiv] at h2
  by_contra hlt
  have h5 : K'.index ≤ 5 := by
    by_contra h6
    have := Nat.mul_le_mul (show 6 ≤ K'.index by omega) (show 61 ≤ Nat.card K by omega)
    omega
  have h120 := Nat.factorial_le h5
  have : (5 : ℕ).factorial = 120 := rfl
  omega

theorem card_of_equiv_alt8 {S : Type} [Group S] (e : S ≃* alternatingGroup (Fin 8)) :
    Nat.card S = 20160 := by
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  rfl

open Equiv in
theorem cbp_exists_comm_involutions (m : ℕ) (hm : 6 ≤ m) :
    ∃ a₁ a₂ : alternatingGroup (Fin m), a₁ ^ 2 = 1 ∧ a₂ ^ 2 = 1 ∧ a₁ ≠ 1 ∧ a₂ ≠ 1 ∧
      a₁ ≠ a₂ ∧ a₁ * a₂ = a₂ * a₁ := by
  classical
  let f : Fin 6 ≃ Set.range (Fin.castLEEmb hm) :=
    Equiv.ofInjective (Fin.castLEEmb hm) (Fin.castLEEmb hm).injective
  let Φ : Perm (Fin 6) →* Perm (Fin m) := Equiv.Perm.extendDomainHom f
  have hΦ : Function.Injective Φ := Equiv.Perm.extendDomainHom_injective f
  have hsign : ∀ σ : Perm (Fin 6), Perm.sign (Φ σ) = Perm.sign σ := fun σ =>
    Equiv.Perm.sign_extendDomain σ f
  let σ₁ : Perm (Fin 6) := swap 0 1 * swap 2 3
  let σ₂ : Perm (Fin 6) := swap 0 1 * swap 4 5
  have hs₁ : Perm.sign σ₁ = 1 := by
    rw [map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; decide
  have hs₂ : Perm.sign σ₂ = 1 := by
    rw [map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]; decide
  have m₁ : Φ σ₁ ∈ alternatingGroup (Fin m) := Perm.mem_alternatingGroup.2 ((hsign σ₁).trans hs₁)
  have m₂ : Φ σ₂ ∈ alternatingGroup (Fin m) := Perm.mem_alternatingGroup.2 ((hsign σ₂).trans hs₂)
  have c₁ : σ₁ ^ 2 = 1 := by decide
  have c₂ : σ₂ ^ 2 = 1 := by decide
  have c₃ : σ₁ ≠ 1 := by decide
  have c₄ : σ₂ ≠ 1 := by decide
  have c₅ : σ₁ ≠ σ₂ := by decide
  have c₆ : σ₁ * σ₂ = σ₂ * σ₁ := by decide
  refine ⟨⟨Φ σ₁, m₁⟩, ⟨Φ σ₂, m₂⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext (by show Φ σ₁ ^ 2 = 1; rw [← map_pow, c₁, map_one])
  · exact Subtype.ext (by show Φ σ₂ ^ 2 = 1; rw [← map_pow, c₂, map_one])
  · exact fun h => c₃ (hΦ ((congrArg Subtype.val h).trans (map_one Φ).symm))
  · exact fun h => c₄ (hΦ ((congrArg Subtype.val h).trans (map_one Φ).symm))
  · exact fun h => c₅ (hΦ (congrArg Subtype.val h))
  · exact Subtype.ext (by simp only [Subgroup.coe_mul]; rw [← map_mul, ← map_mul, c₆])

theorem cbtExists_alt_perm {m : ℕ} (hm : 7 ≤ m) {F : Finset (Fin m)} (hF : F.card ≤ 3)
    {i j : Fin m} (hi : i ∉ F) (hj : j ∉ F) :
    ∃ σ : alternatingGroup (Fin m), (∀ f ∈ F, (σ : Equiv.Perm (Fin m)) f = f) ∧
      (σ : Equiv.Perm (Fin m)) i = j := by
  classical
  by_cases hij : i = j
  · exact ⟨1, fun f _ => rfl, hij⟩
  have hcard : 1 < (insert i (insert j F))ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have h1 := Finset.card_insert_le i (insert j F)
    have h2 := Finset.card_insert_le j F
    omega
  obtain ⟨l, hl, n, hn, hln⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hl hn
  refine ⟨⟨Equiv.swap i j * Equiv.swap l n, ?_⟩, fun f hf => ?_, ?_⟩
  · simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, hij, hln]
  · have hfi : f ≠ i := fun h => hi (h ▸ hf)
    have hfj : f ≠ j := fun h => hj (h ▸ hf)
    have hfl : f ≠ l := fun h => hl.2.2 (h ▸ hf)
    have hfn : f ≠ n := fun h => hn.2.2 (h ▸ hf)
    show (Equiv.swap i j) ((Equiv.swap l n) f) = f
    rw [Equiv.swap_apply_of_ne_of_ne hfl hfn, Equiv.swap_apply_of_ne_of_ne hfi hfj]
  · show (Equiv.swap i j) ((Equiv.swap l n) i) = j
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hl.1) (Ne.symm hn.1), Equiv.swap_apply_left]

theorem center_eq_bot_of_equiv_alt8' {X : Type*} [Group X]
    (e : X ≃* alternatingGroup (Fin 8)) : Subgroup.center X = ⊥ := by
  have hZ : (Subgroup.center X).map (e : X →* alternatingGroup (Fin 8)) = ⊥ := by
    rw [Subgroup.map_center_eq e]
    exact alternatingGroup.center_eq_bot (by simp)
  exact (Subgroup.map_eq_bot_iff_of_injective (Subgroup.center X) e.injective).mp hZ

lemma center_eq_bot_of_mulEquiv_alternatingGroup {G : Type*} [Group G] {L : Subgroup G}
    (e : ↥L ≃* ↥(alternatingGroup (Fin 5))) : Subgroup.center ↥L = ⊥ := by
  have hmap : Subgroup.map e.toMonoidHom (Subgroup.center ↥L) =
      Subgroup.center ↥(alternatingGroup (Fin 5)) := Subgroup.map_center_eq e
  rw [alternatingGroup.center_eq_bot (α := Fin 5) (by norm_num)] at hmap
  exact (Subgroup.map_eq_bot_iff_of_injective (Subgroup.center ↥L) e.injective).mp hmap

theorem commutator_eq_top_of_equiv_alt7 {G : Type*} [Group G]
    (e : G ≃* alternatingGroup (Fin 7)) : commutator G = ⊤ := by
  have : Group.IsPerfect (alternatingGroup (Fin 7)) :=
    Group.isPerfect_def.mpr (commutator_alternatingGroup_eq_top (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num))
  exact (Group.IsPerfect.ofSurjective (f := (e.symm : alternatingGroup (Fin 7) →* G))
    e.symm.surjective).commutator_eq_top

theorem even_card_alternatingGroup {n : ℕ} (hn : 4 ≤ n) :
    Even (Nat.card (alternatingGroup (Fin n))) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h2 : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
  rw [even_iff_two_dvd]
  have h4 : 4 ∣ n.factorial := Nat.dvd_factorial (by norm_num) hn
  rw [← h2] at h4
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) (by simpa using h4)

theorem exists_isThreeCycle {m : ℕ} (hm : 3 ≤ m) :
    ∃ τ : alternatingGroup (Fin m), (τ : Equiv.Perm (Fin m)).IsThreeCycle := by
  have h3 : (Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ *
      Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨2, by omega⟩).IsThreeCycle :=
    Equiv.Perm.isThreeCycle_swap_mul_swap_same (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
  exact ⟨⟨_, h3.mem_alternatingGroup⟩, h3⟩

theorem exists_two_trans : ∀ γ δ γ' δ' : Fin 5, γ ≠ δ → γ' ≠ δ' →
    ∃ g : alternatingGroup (Fin 5), (g : Equiv.Perm (Fin 5)) γ = γ' ∧
      (g : Equiv.Perm (Fin 5)) δ = δ' := by
  decide +kernel

theorem isConj_orderOf_eq {x y : alternatingGroup (Fin 5)} (h : IsConj x y) :
    orderOf x = orderOf y := by
  obtain ⟨c, hc⟩ := h
  exact SemiconjBy.orderOf_eq (c : alternatingGroup (Fin 5)) hc

lemma mem_alt_mul_swap (a b c d : Fin 8) (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ∈ alternatingGroup (Fin 8) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab,
    Equiv.Perm.sign_swap hcd]
  decide

lemma mem_alt_mul_swap_four (a b c d e f g h : Fin 8)
    (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f) (hgh : g ≠ h) :
    Equiv.swap a b * Equiv.swap c d * Equiv.swap e f * Equiv.swap g h ∈
      alternatingGroup (Fin 8) := by
  simp only [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab,
    Equiv.Perm.sign_swap hcd, Equiv.Perm.sign_swap hef, Equiv.Perm.sign_swap hgh]
  decide

open Equiv in
theorem mem_alternatingGroup_of_pow_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {g : Perm α} {n : ℕ} (hn : Odd n) (h : g ^ n = 1) : g ∈ alternatingGroup α := by
  rw [Perm.mem_alternatingGroup]
  have h1 : Perm.sign g ^ n = 1 := by rw [← map_pow, h, map_one]
  rcases Int.units_eq_one_or (Perm.sign g) with h2 | h2
  · exact h2
  · rw [h2, hn.neg_one_pow] at h1
    exact absurd h1 (by decide)

theorem not_isMulCommutative_five :
    ¬ IsMulCommutative (alternatingGroup (Fin 5)) := by
  rw [alternatingGroup.isMulCommutative_iff_card_le_three, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  norm_num

lemma orderOf_le_five_alternating_five (x : alternatingGroup (Fin 5)) : orderOf x ≤ 5 := by
  have h : ∀ y : alternatingGroup (Fin 5),
      y ^ 1 = 1 ∨ y ^ 2 = 1 ∨ y ^ 3 = 1 ∨ y ^ 4 = 1 ∨ y ^ 5 = 1 := by
    decide +kernel
  rcases h x with h1 | h2 | h3 | h4 | h5
  · exact (orderOf_le_of_pow_eq_one (by norm_num) h1).trans (by norm_num)
  · exact (orderOf_le_of_pow_eq_one (by norm_num) h2).trans (by norm_num)
  · exact (orderOf_le_of_pow_eq_one (by norm_num) h3).trans (by norm_num)
  · exact (orderOf_le_of_pow_eq_one (by norm_num) h4).trans (by norm_num)
  · exact orderOf_le_of_pow_eq_one (by norm_num) h5

theorem pow_eq_one_cases : ∀ σ : alternatingGroup (Fin 5),
    σ = 1 ∨ σ ^ 2 = 1 ∨ σ ^ 3 = 1 ∨ σ ^ 5 = 1 := by
  decide +kernel

theorem r1d_seven_dvd : 7 ∣ Nat.card (alternatingGroup (Fin 7)) := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem rckIIp_card_range_of_alt_eight {X : Type} [Group X] {G : Type} [Group G] (π : G →* X)
    (hA8 : Nonempty ((↥π.range ⧸ Subgroup.center ↥π.range) ≃* alternatingGroup (Fin 8))) :
    Nat.card ↥π.range = 20160 * Nat.card (Subgroup.center ↥π.range) := by
  obtain ⟨eA⟩ := hA8
  have hA8card : Nat.card (alternatingGroup (Fin 8)) = 20160 := by
    have h := two_mul_nat_card_alternatingGroup (α := Fin 8)
    rw [Nat.card_perm, Nat.card_fin] at h
    have h8 : (8 : ℕ).factorial = 40320 := by decide
    omega
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center ↥π.range)
  rw [Nat.card_congr eA.toEquiv, hA8card] at h
  exact h

theorem s16c11_altEight_card :
    Nat.card (alternatingGroup (Fin 8)) = 2 ^ 6 * 315 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem sign_eq_of_mul_self {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    (h : σ * σ = 1) :
    Equiv.Perm.sign σ = (-1) ^ ((Nat.card α - Nat.card (Function.fixedPoints σ)) / 2) := by
  classical
  have h2 : σ ^ 2 = 1 := by rw [sq, h]
  have hct : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 :=
    Multiset.eq_replicate_card.2 ((Equiv.Perm.pow_prime_eq_one_iff (p := 2)).1 h2)
  rw [Equiv.Perm.sign_of_cycleType_eq_replicate (by norm_num) hct, ite_eq_right (by decide),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

open Equiv Equiv.Perm Subgroup in
theorem sq_mem_alternatingGroup' {β : Type} [Fintype β] [DecidableEq β] (x : Perm β) :
    x ^ 2 ∈ alternatingGroup β :=
  mem_alternatingGroup.mpr (by rw [map_pow]; exact Int.units_sq _)

theorem subsingleton_alt_of_le_two {m : ℕ} (hm : m ≤ 2) :
    Subsingleton ↥(alternatingGroup (Fin m)) := by
  have key : ∀ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ = 1 → σ = 1 := by
    interval_cases m <;> decide
  exact ⟨fun a b => Subtype.ext ((key _ (Equiv.Perm.mem_alternatingGroup.1 a.2)).trans
    (key _ (Equiv.Perm.mem_alternatingGroup.1 b.2)).symm)⟩

theorem three_cycle_mem : (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2) ∈ alternatingGroup (Fin 6) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide

theorem three_dvd_card_alternatingGroup_six : 3 ∣ Nat.card (alternatingGroup (Fin 6)) := by
  rw [Nat.card_eq_fintype_card, card_alternatingGroup]
  norm_num [Nat.factorial]

section

open Equiv Equiv.Perm
variable {Δ : Type*} [Fintype Δ] [DecidableEq Δ]

theorem map_alternatingGroup_permCongrHom {Δ' : Type*} [Fintype Δ'] [DecidableEq Δ']
    (e : Δ ≃ Δ') :
    (alternatingGroup Δ).map (permCongrHom e : Perm Δ →* Perm Δ') = alternatingGroup Δ' := by
  ext g
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [mem_alternatingGroup] at hf ⊢
    exact (sign_permCongr e f).trans hf
  · intro hg
    refine ⟨e.symm.permCongr g, ?_, ?_⟩
    · rw [mem_alternatingGroup] at hg ⊢
      exact (sign_permCongr e.symm g).trans hg
    · ext x
      simp [permCongrHom, permCongr_apply]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma sec127_card_alt5 {H : Subgroup G}
    (h : Nonempty (↥H ≃* alternatingGroup (Fin 5))) : Nat.card ↥H = 60 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
  norm_num

end

section

variable {G : Type} [Group G] [Finite G]

omit [Group G] [Finite G] in
theorem card_alt_small' {n : ℕ} (hn : n < 2) : Nat.card (alternatingGroup (Fin n)) = 1 := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
  have : Subsingleton (alternatingGroup (Fin n)) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_of_subsingleton 1

end

section

variable {k : ℕ}

end

end

end CFSG

end

namespace CFSG.Quasithin.H13.U3.GC137

public theorem isAlt6_central_quotient {Q : Type} [Group Q] (e : Q ≃* alternatingGroup (Fin 6)) :
    Nonempty ((Q ⧸ Subgroup.center Q) ≃* alternatingGroup (Fin 6)) := by
  have hc := center_eq_bot_of_equiv_alt6 e
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hc).trans (QuotientGroup.quotientBot.trans e)⟩

end CFSG.Quasithin.H13.U3.GC137

namespace CFSG.SeitzReduction.SporadicRefine
open CFSG
open Subgroup

public theorem card_quotient_center_alt_seven {Y : Type} [Group Y]
    (e : Y ≃* alternatingGroup (Fin 7)) : Nat.card (Y ⧸ center Y) = 2520 := by
  have hz : center Y = ⊥ := center_eq_bot_of_mulEquiv_alt (by norm_num) e
  rw [Nat.card_congr
    ((QuotientGroup.quotientMulEquivOfEq hz).trans QuotientGroup.quotientBot).toEquiv]
  exact card_of_iso e

end CFSG.SeitzReduction.SporadicRefine
