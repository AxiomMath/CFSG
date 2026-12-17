module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.NormNum.Prime
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.List.Nat.Range
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.SetTheory.Cardinal.Finite`

Lemmas about notions from `Mathlib.SetTheory.Cardinal.Finite` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem burnsideF48t_u52_card_pts : Nat.card {p : Fin 462 | (p : ℕ) < 165} = 165 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  decide +kernel

theorem burnsideF48t_u52e_card_lns : Nat.card {p : Fin 462 | 165 ≤ (p : ℕ)} = 297 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  decide +kernel

theorem card_E4 : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem card_V3 : Nat.card (Fin 3 → ZMod 3) = 3 ^ 3 := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem card_coord (p k : ℕ) [NeZero p] :
    Nat.card (Fin k → Multiplicative (ZMod p)) = p ^ k := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]
  congr 1
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)

theorem card_cube_zmod9sq :
    Nat.card {z : Multiplicative (ZMod 9 × ZMod 9) // z ^ 3 = 1} = 9 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem card_dvd_of_injective_hom {A B : Type*} [Group A] [Group B] [Finite B] (f : A →* B)
    (hf : Function.Injective f) : Nat.card A ∣ Nat.card B := by
  rw [Nat.card_congr (MonoidHom.ofInjective hf).toEquiv]
  exact Subgroup.card_subgroup_dvd_card _

theorem card_eq_of_mulEquiv_zmod {X : Type} [Group X] {p : ℕ} [NeZero p]
    (e : X ≃* Multiplicative (ZMod p)) : Nat.card X = p := by
  rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem card_eq_sq_pow {E : Type} (hE : Nat.card E = 9) : Nat.card E = (3 ^ 1) ^ 2 := by
  rw [hE]
  norm_num

theorem card_fin_filter {N : ℕ} (Q : ℕ → Prop) [DecidablePred Q] :
    Nat.card {k : Fin N // Q k.val} = ((Finset.range N).filter Q).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun k => if Q k then 1 else 0) N

theorem card_fin_subtype_eq_countP' (N : ℕ) (q : ℕ → Bool) :
    Nat.card {x : Fin N // q x = true} = (List.range N).countP q := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if q i = true then 1 else 0) N]
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.countP_append]
    simp [List.countP_cons]

theorem card_fin_three : Nat.card (Multiplicative (Fin 3 → ZMod 2)) = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem card_fix_conj_uc6 {T : Type} [Group T] (c β : MulAut T) :
    Nat.card {t : T // (c * β * c⁻¹) t = t} = Nat.card {t : T // β t = t} := by
  symm
  apply Nat.card_congr
  refine c.toEquiv.subtypeEquiv fun t => ?_
  show β t = t ↔ (c * β * c⁻¹) (c t) = c t
  simp only [MulAut.mul_apply, MulAut.inv_apply, MulEquiv.symm_apply_apply]
  exact c.injective.eq_iff.symm

theorem card_fixed_conj {V : Type*} [Group V] (φ s : MulAut V) :
    Nat.card {f : V // (φ * s * φ⁻¹) f = f} = Nat.card {f : V // s f = f} := by
  refine Nat.card_congr (Equiv.subtypeEquiv (φ⁻¹).toEquiv ?_)
  intro f
  have happ : (φ * s * φ⁻¹) f = φ (s (φ⁻¹ f)) := by
    rw [MulAut.mul_apply, MulAut.mul_apply]
  show ((φ * s * φ⁻¹) f = f) ↔ (s (φ⁻¹ f) = φ⁻¹ f)
  rw [happ]
  constructor
  · intro h
    have h1 := congrArg (fun x => φ⁻¹ x) h
    simpa using h1
  · intro h
    rw [h, MulAut.apply_inv_self]

theorem card_fun3' {F : Type} [Finite F] :
    Nat.card (Fin 3 → F) = Nat.card F ^ 3 := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin]

theorem card_gp : Nat.card (Multiplicative (ZMod 2) × Equiv.Perm (Fin 4)) = 48 := by
  have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2)]
    simp
  rw [Nat.card_prod, h2, h24]

theorem card_klein : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
  simp [Nat.card_eq_fintype_card]

theorem card_le_of_isCyclic {H : Type*} [Group H] [Finite H] [IsCyclic H] {p : ℕ} (hp : 0 < p)
    (h : ∀ x : H, x ^ p = 1) : Nat.card H ≤ p := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
  exact Nat.le_of_dvd hp (orderOf_dvd_of_pow_eq_one (h g))

theorem card_le_two_of_forall_eq {K : Type*} [Group K] [Finite K]
    (h : ∀ a b : K, a ≠ 1 → b ≠ 1 → a = b) : Nat.card K ≤ 2 := by
  classical
  have hinj : Function.Injective fun k : K => if k = 1 then (0 : Fin 2) else 1 := by
    intro a b hab
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · rw [ha, hb]
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · exact h a b ha hb
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_fin] at this

theorem card_le_two_of_isCyclic {X : Type*} [Group X] [Finite X] [IsCyclic X]
    (h : ∀ x : X, x ^ 2 = 1) : Nat.card X ≤ 2 := by
  rw [← IsCyclic.exponent_eq_card]
  exact Nat.le_of_dvd two_pos (Monoid.exponent_dvd_of_forall_pow_eq_one h)

theorem card_list_filter {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (p : α → Prop) [DecidablePred p] :
    Nat.card {y // y ∈ L ∧ p y} = (L.filter fun y => decide (p y)).length := by
  have h1 : Nat.card {y // y ∈ L ∧ p y} =
      Nat.card ↥(L.filter fun y => decide (p y)).toFinset :=
    Nat.card_congr (Equiv.subtypeEquivRight fun y => by simp)
  rw [h1, Nat.card_eq_finsetCard, List.toFinset_card_of_nodup (hL.filter _)]

theorem card_mem_list (X : List ℕ) (hX : X.Nodup) : Nat.card {i // i ∈ X} = X.length := by
  have e : Fin X.attach.length ≃ {i // i ∈ X} :=
    List.Nodup.getEquivOfForallMemList X.attach (hX.attach) (fun x => List.mem_attach X x)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin, List.length_attach]

theorem card_mulAut_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nat.card (MulAut A) = Nat.card (MulAut B) :=
  Nat.card_congr (MulAut.congr e).toEquiv

theorem card_mulAut_le_six {M : Type*} [Group M] [Finite M] (h4 : Nat.card M = 4) :
    Nat.card (MulAut M) ≤ 6 := by
  classical
  have := Fintype.ofFinite M
  let f : MulAut M → Equiv.Perm {m : M // m ≠ 1} := fun α =>
    α.toEquiv.subtypeEquiv fun _ => (MulEquiv.map_ne_one_iff α).symm
  have hf : Function.Injective f := by
    intro α β hαβ
    ext m
    by_cases hm : m = 1
    · rw [hm, map_one, map_one]
    · exact congrArg Subtype.val (Equiv.congr_fun hαβ ⟨m, hm⟩)
  have h3 : Nat.card {m : M // m ≠ 1} = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, h4]
  calc Nat.card (MulAut M) ≤ Nat.card (Equiv.Perm {m : M // m ≠ 1}) :=
        Nat.card_le_card_of_injective f hf
    _ = 6 := by rw [Nat.card_perm, h3]; rfl

theorem card_mulAut_lt (G : Type*) [Group G] [Finite G] [IsCyclic G] (h : 1 < Nat.card G) :
    Nat.card (MulAut G) < Nat.card G := by
  rw [IsCyclic.card_mulAut]
  exact Nat.totient_lt _ h

theorem card_mult (k : ℕ) : Nat.card (Multiplicative (Fin k → ZMod 3)) = 3 ^ k := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem card_multiplicative_fin_four : Nat.card (Multiplicative (Fin 4 → ZMod 2)) = 16 := by
  rw [Nat.card_eq_fintype_card]
  rfl

theorem card_multiplicative_zmod (a : ℕ) : Nat.card (Multiplicative (ZMod a)) = a :=
  Nat.card_zmod a

theorem card_multiplicative_zmod_prod (a b : ℕ) :
    Nat.card (Multiplicative (ZMod a) × Multiplicative (ZMod b)) = a * b := by
  rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod]

theorem card_multiplicative_zmod_two : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  rfl

theorem card_of_perm {X : Type} [Group X] {m : ℕ} (φ : X ≃* Equiv.Perm (Fin m)) :
    Nat.card X = m.factorial := by
  rw [Nat.card_congr φ.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem card_perm8 : Nat.card (Equiv.Perm (Fin 8)) = 40320 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

theorem card_perm_fin (n : ℕ) : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Nat.card_perm, Nat.card_fin]

theorem card_perm_five : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
  rw [Nat.card_perm]
  norm_num

theorem card_perm_four : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_perm, Nat.card_fin]
  rfl

theorem card_perm_nine : Nat.card (Equiv.Perm (Fin 9)) = 362880 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

theorem card_perm_seven : Nat.card (Equiv.Perm (Fin 7)) = 5040 := by
  rw [Nat.card_perm, Nat.card_fin]
  rfl

theorem card_perm_six : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
  rw [Nat.card_perm]
  norm_num

theorem card_perm_three : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card]
  rfl

theorem card_pow_three_eq_one_le {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    Nat.card {x : G // x ^ 3 = 1} ≤ 3 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le (by norm_num)

theorem card_six_of_equiv {X : Type*} [Group X] (e : X ≃* Equiv.Perm (Fin 3)) : Nat.card X = 6 := by
  rw [Nat.card_congr e.toEquiv, Nat.card_perm]
  simp [Nat.factorial]

theorem card_sqOne_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nat.card {x : A // x ^ 2 = 1} = Nat.card {x : B // x ^ 2 = 1} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    show x ^ 2 = 1 ↔ e x ^ 2 = 1
    rw [← map_pow, MulEquiv.map_eq_one_iff])

theorem card_sq_eq_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G) :
    Nat.card {g : G // g ^ 2 = x} = Nat.card {h : H // h ^ 2 = e x} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by
    change g ^ 2 = x ↔ e g ^ 2 = e x
    rw [← map_pow, e.apply_eq_iff_eq])

theorem card_subtype_add_compl {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x // P x} + Nat.card {x // ¬ P x} = Nat.card α := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl P)]

open Finset in
theorem card_subtype_fin_eq (n : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    Nat.card {k : Fin n // q k.val} = ((range n).filter q).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.2, hk⟩
  · rintro ⟨hi, hq⟩
    exact ⟨⟨i, hi⟩, hq, rfl⟩

theorem card_subtype_mem_list {α : Type} [DecidableEq α] {L : List α} (h : L.Nodup) :
    Nat.card {x // x ∈ L} = L.length := by
  rw [← List.toFinset_card_of_nodup h, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun l => List.mem_toFinset.symm)

theorem card_subtype_ne_add_one {M : Type*} [Finite M] (a : M) :
    Nat.card {x : M // x ≠ a} + 1 = Nat.card M := by
  classical
  rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe a)]

theorem card_symThree_prod : Nat.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) = 36 := by
  rw [Nat.card_prod, Nat.card_perm, Nat.card_fin]
  rfl

theorem card_vec2 : Nat.card (Multiplicative (Fin 2 → ZMod 2)) = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem card_z4_sq : Nat.card (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) = 16 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem card_zmod_five : Nat.card (ZMod 5) = 5 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem comm_of_card_dvd_nine {G : Type*} [Group G] (h : Nat.card G ∣ 9) (a b : G) :
    a * b = b * a := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.dvd_prime_pow Nat.prime_three] at h
  obtain ⟨k, hk, hk'⟩ := h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  interval_cases k
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 (by simpa using hk')).1
    rw [Subsingleton.elim a b]
  · have := isCyclic_of_prime_card (p := 3) (by simpa using hk')
    exact mul_comm' a b
  · have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hk'
    exact mul_comm' a b

theorem comm_of_card_three {Q : Type*} [Group Q] (h : Nat.card Q = 3) :
    ∀ a b : Q, a * b = b * a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  have : IsCyclic Q := isCyclic_of_prime_card h
  intro a b
  exact (IsCyclic.commGroup (α := Q)).mul_comm a b

theorem commutative_of_card_le_four {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G ≤ 4) : IsMulCommutative G := by
  have hpositive : 0 < Nat.card G := Nat.card_pos
  have hcases : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 := by
    omega
  rcases hcases with hcard | hcard | hcard | hcard
  · let : IsCyclic G := isCyclic_of_card_dvd_prime (p := 2) (by rw [hcard]; norm_num)
    infer_instance
  · let : IsCyclic G := isCyclic_of_card_dvd_prime (p := 2) (by rw [hcard])
    infer_instance
  · let : IsCyclic G := isCyclic_of_card_dvd_prime (p := 3) (by rw [hcard])
    infer_instance
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hcard

theorem cxw_eq_of_ne_one {S : Type} [Group S] (hS : Nat.card S = 2) {a b : S}
    (ha : a ≠ 1) (hb : b ≠ 1) : a = b := by
  obtain ⟨c, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : S)).1 hS
  exact (huniq a ha).trans (huniq b hb).symm

theorem eq_of_card_dvd_two {Q : Type*} [Group Q] [Finite Q] (hQ : Nat.card Q ∣ 2)
    {x y : Q} (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
  by_contra hxy
  have hinj : Function.Injective (![1, x, y] : Fin 3 → Q) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have h3 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  have := Nat.le_of_dvd (by norm_num) hQ
  omega

theorem eq_of_ne_one_of_card_le_two {E : Type*} [Group E] [Finite E] (hE : Nat.card E ≤ 2)
    {a b : E} (ha : a ≠ 1) (hb : b ≠ 1) : a = b := by
  by_contra hab
  have hinj : Function.Injective (![1, a, b] : Fin 3 → E) := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin] at h
  omega

theorem eq_of_ne_one_of_card_two {X : Type*} [Group X] (h : Nat.card X = 2) {a b : X} (ha : a ≠ 1)
    (hb : b ≠ 1) : a = b := by
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : X)).mp h
  rw [huniq a ha, huniq b hb]

theorem eq_one_of_mul_self_of_odd_card_group {M : Type*} [Group M] [Finite M]
    (hM : Odd (Nat.card M)) {x : M} (hx : x * x = 1) : x = 1 := by
  have h2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact hx)
  have hodd : orderOf x ∣ Nat.card M := orderOf_dvd_natCard x
  rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
  · exact orderOf_eq_one_iff.1 h
  · rw [h] at hodd
    exact absurd (Odd.of_dvd_nat hM hodd) (by decide)

theorem eq_one_of_pow_two_of_odd {Z : Type} [Group Z] [Finite Z] (hZ : Odd (Nat.card Z))
    {z : Z} (h : z ^ 2 = 1) : z = 1 := by
  have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one h
  have hn : orderOf z ∣ Nat.card Z := orderOf_dvd_natCard z
  rw [← orderOf_eq_one_iff]
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h1
  · exact h1
  · exfalso
    rw [h1] at hn
    obtain ⟨k, hk⟩ := hZ
    omega

theorem eq_one_of_sq_eq_one_of_odd_card {H : Type*} [Group H] (hH : Odd (Nat.card H)) {x : H}
    (hx : x ^ 2 = 1) : x = 1 := by
  have hcard : x ^ Nat.card H = 1 := pow_card_eq_one'
  have hgcd : x ^ Nat.gcd 2 (Nat.card H) = 1 := pow_gcd_eq_one.mpr ⟨hx, hcard⟩
  rwa [(Nat.coprime_two_left.mpr hH).gcd_eq_one, pow_one] at hgcd

theorem eq_one_or_eq_of_natCard_eq_two {H : Type} [Group H] (h2 : Nat.card H = 2) {c : H}
    (hc : c ≠ 1) (d : H) : d = 1 ∨ d = c := by
  obtain ⟨y, _, huniq⟩ := (Nat.card_eq_two_iff' (1 : H)).mp h2
  by_cases hd : d = 1
  · exact Or.inl hd
  · exact Or.inr ((huniq d hd).trans (huniq c hc).symm)

theorem exists_avoid {A : Type*} [Finite A] (s : Finset A) (h : s.card < Nat.card A) :
    ∃ a, a ∉ s := by
  obtain ⟨a, -, ha⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (s := (s : Set A))
    (t := Set.univ) (by rwa [Set.ncard_coe_finset, Set.ncard_univ])
  exact ⟨a, ha⟩

theorem exists_eq_of_involutive {X : Type*} [Finite X] (hX : Odd (Nat.card X))
    {φ : X → X} (hφ : Function.Involutive φ) : ∃ x, φ x = x := by
  classical
  have := Fintype.ofFinite X
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : ¬ 2 ∣ Fintype.card X := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hX)
  have hsq : (hφ.toPerm φ) ^ 2 ^ 1 = 1 := by
    ext x
    simp [pow_two, Equiv.Perm.mul_apply, hφ x]
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) h2 hsq
  exact ⟨a, ha⟩

theorem exists_fixedPoint_of_involutive {α : Type*} [Finite α] (f : α → α)
    (hf : Function.Involutive f) (hodd : Odd (Nat.card α)) : ∃ a, f a = a := by
  have : Fintype α := Fintype.ofFinite α
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnd : ¬ 2 ∣ Fintype.card α := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.two_dvd_ne_zero.2 (Nat.odd_iff.1 hodd)
  have hσ : (hf.toPerm f) ^ 2 ^ 1 = 1 := by
    ext a
    show f (f a) = a
    exact hf a
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime hnd hσ
  exact ⟨a, ha⟩

theorem exists_fixed_of_involutive {X : Type*} [Finite X] {f : X → X}
    (hf : Function.Involutive f) (hX : Odd (Nat.card X)) : ∃ x, f x = x := by
  classical
  have := Fintype.ofFinite X
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hσ : hf.toPerm f ^ 2 ^ 1 = 1 := by
    ext x
    simp [sq, hf x]
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2)
    (by rw [← Nat.card_eq_fintype_card]; exact hX.not_two_dvd_nat) hσ
  exact ⟨x, hx⟩

theorem exists_fixed_of_involutive_odd {S : Type} [Finite S] (T : S → S) (hT : Function.Involutive T)
    (hodd : Odd (Nat.card S)) : ∃ s, T s = s := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnd : ¬ 2 ∣ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.not_even_iff_odd.mpr hodd) ∘ even_iff_two_dvd.mpr
  have hσ : (hT.toPerm T) ^ 2 ^ 1 = 1 := by
    ext x
    simp [pow_two, hT x]
  exact Equiv.Perm.exists_fixed_point_of_prime hnd hσ

theorem exists_fixed_of_odd {α : Type*} [Finite α] (hodd : Odd (Nat.card α)) (g : Equiv.Perm α)
    (hg : ∀ x, g (g x) = x) : ∃ x, g x = x := by
  classical
  have := Fintype.ofFinite α
  by_contra h
  push Not at h
  have hσ : g ^ 2 ^ 1 = 1 := by
    ext x
    simp [pow_two, hg x]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Equiv.Perm.card_compl_supportFinset_modEq (p := 2) (n := 1) hσ
  have hsupp : (Equiv.Perm.supportFinset g)ᶜ = ∅ := by
    ext x
    simp [Equiv.Perm.mem_supportFinset_iff, h x]
  rw [hsupp, Finset.card_empty] at this
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨k, hk⟩ := hodd
  rw [hk] at this
  unfold Nat.ModEq at this
  omega

theorem exists_fixed_of_perm_pow_three {X : Type} [Finite X] (f : Equiv.Perm X) (hf : f ^ 3 = 1)
    (hc : Nat.Coprime 3 (Nat.card X)) : ∃ x, f x = x := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf f ∣ 3 := orderOf_dvd_of_pow_eq_one hf
  have hT3p : IsPGroup 3 (Subgroup.zpowers f) := by
    rw [IsPGroup.iff_card]
    rcases (Nat.dvd_prime Nat.prime_three).1 hord with h | h
    · exact ⟨0, by rw [Nat.card_zpowers, h]; norm_num⟩
    · exact ⟨1, by rw [Nat.card_zpowers, h]; norm_num⟩
  have hmod := IsPGroup.card_modEq_card_fixedPoints hT3p X
  have hne : (MulAction.fixedPoints (Subgroup.zpowers f) X).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : Nat.card (MulAction.fixedPoints (Subgroup.zpowers f) X) = 0 := by
      rw [hne]
      simp
    rw [h0] at hmod
    have h3 : 3 ∣ Nat.card X := (Nat.modEq_zero_iff_dvd).1 hmod
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 hc h3
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, ?_⟩
  have := hx ⟨f, Subgroup.mem_zpowers f⟩
  simpa using this

theorem exists_fixed_of_pow_three {α : Type*} [Finite α] (σ : Equiv.Perm α) (hσ : σ ^ 3 = 1)
    (h3 : ¬ 3 ∣ Nat.card α) : ∃ a, σ a = a := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h3
  have hσ' : σ ^ 3 ^ 1 = 1 := by rw [pow_one]; exact hσ
  exact Equiv.Perm.exists_fixed_point_of_prime (p := 3) (n := 1) h3 hσ'

theorem exists_fixed_of_sq_eq_one_odd {α : Type*} [Finite α] {f : α → α} (hf : ∀ a, f (f a) = a)
    (hα : Odd (Nat.card α)) : ∃ a, f a = a := by
  classical
  have := Fintype.ofFinite α
  have hinv : Function.Involutive f := hf
  have hσ : (hinv.toPerm f) ^ 2 ^ 1 = 1 := by
    rw [pow_one, sq]
    exact Equiv.ext fun x => hinv x
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : ¬ 2 ∣ Fintype.card α := by
    rw [← Nat.card_eq_fintype_card]
    intro h
    obtain ⟨c, hc⟩ := h
    obtain ⟨d, hd⟩ := hα
    omega
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime hodd hσ
  exact ⟨a, by simpa using ha⟩

theorem exists_fixed_of_three {α : Type*} [Finite α] (f : α → α)
    (hf : ∀ a, f (f (f a)) = a) (hcard : ¬ 3 ∣ Nat.card α) : ∃ a, f a = a := by
  classical
  have := Fintype.ofFinite α
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let σ : Equiv.Perm α :=
    { toFun := f, invFun := fun a => f (f a), left_inv := hf, right_inv := hf }
  have hσ : σ ^ 3 ^ 1 = 1 := by
    ext a
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.Perm.coe_one, id_eq]
    exact hf a
  rw [Nat.card_eq_fintype_card] at hcard
  exact Equiv.Perm.exists_fixed_point_of_prime hcard hσ

theorem exists_ne_ne_of_three_le_card {Ω : Type*} [Finite Ω] (h : 3 ≤ Nat.card Ω) (a b : Ω) :
    ∃ c : Ω, c ≠ a ∧ c ≠ b := by
  by_contra hnone
  push Not at hnone
  have hsub : (Set.univ : Set Ω) ⊆ {a, b} := fun c _ => by
    by_cases hca : c = a
    · exact Or.inl hca
    · exact Or.inr (hnone c hca)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_univ] at hle
  have hpair : ({a, b} : Set Ω).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  omega

theorem exists_ne_one_ne_of_card_four {L : Type*} [Group L] (hL : Nat.card L = 4) (x : L) :
    ∃ y : L, y ≠ 1 ∧ y ≠ x := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective fun b : Bool => if b then x else (1 : L) := by
    intro y
    by_cases hy : y = 1
    · exact ⟨false, by simp [hy]⟩
    · exact ⟨true, by simp [h y hy]⟩
  have := Nat.card_le_card_of_surjective _ hsurj
  rw [hL, Nat.card_eq_fintype_card, Fintype.card_bool] at this
  omega

theorem exists_two_ne_one {H : Type*} [Group H] [Finite H]
    (h3 : 3 ≤ Nat.card H) : ∃ a b : H, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
  classical
  have := Fintype.ofFinite H
  have : Nontrivial H := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    omega
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  refine ⟨a, ?_⟩
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset H) ⊆ {1, a} := by
    intro y _
    by_cases hy : y = 1
    · rw [Finset.mem_insert]
      exact Or.inl hy
    · rw [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (hcon y ha hy).symm
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  have h2 := Finset.card_le_two (a := (1 : H)) (b := a)
  omega

theorem exists_two_ne_one_of_card_eq_four {Q : Type*} [Group Q] [Finite Q] (h : Nat.card Q = 4) :
    ∃ a b : Q, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have h2 : 2 < Fintype.card Q := by rw [← Nat.card_eq_fintype_card, h]; norm_num
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp h2
  by_cases ha : a = 1
  · exact ⟨b, c, fun h => hab (ha.trans h.symm), fun h => hac (ha.trans h.symm), hbc⟩
  · by_cases hb : b = 1
    · exact ⟨a, c, ha, fun h => hbc (hb.trans h.symm), hac⟩
    · exact ⟨a, b, ha, hb, hab⟩

theorem f2_card_mult_zmod (m : ℕ) [NeZero m] : Nat.card (Multiplicative (ZMod m)) = m := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem finite_of_card_eq_two_pow {α : Type*} {f : ℕ} (hK : Nat.card α = 2 ^ f) : Finite α :=
  Nat.finite_of_card_ne_zero (by rw [hK]; positivity)

theorem fixed_card_mod_two {I : Type*} [Finite I] (permutation : Equiv.Perm I)
    (hinvolutive : Function.Involutive permutation) :
    Nat.card {member : I // permutation member = member} % 2 = Nat.card I % 2 := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hcongruence := Equiv.Perm.card_fixedPoints_modEq
    (f := (fun member : I => permutation member)) (p := 2) (n := 1) (by
      funext member
      exact hinvolutive member)
  have heq : Fintype.card I % 2 = Fintype.card {member : I // permutation member = member} % 2 := by
    exact hcongruence
  simpa only [Nat.card_eq_fintype_card] using heq.symm

theorem fixed_modEq {α : Type*} [Finite α] (f : α → α) (hf : ∀ x, f (f (f x)) = x) :
    Nat.card α ≡ Nat.card {x // f x = x} [MOD 3] := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F : Function.End α := f
  have hf3 : F ^ 3 ^ 1 = 1 := by
    funext x
    simp only [pow_succ, pow_zero, one_mul]
    exact hf x
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) hf3
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  exact h

theorem forall_of_three {α : Type*} [Finite α] (h : Nat.card α = 3) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (d : α) : d = a ∨ d = b ∨ d = c := by
  obtain ⟨e⟩ : Nonempty (α ≃ Fin 3) := ⟨Finite.equivFinOfCardEq h⟩
  have key : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c := by decide
  rcases key (e a) (e b) (e c) (e d) (e.injective.ne hab) (e.injective.ne hac)
    (e.injective.ne hbc) with h | h | h
  · exact Or.inl (e.injective h)
  · exact Or.inr (Or.inl (e.injective h))
  · exact Or.inr (Or.inr (e.injective h))

theorem four_card_ne_one {H : Type} [Group H] [Finite H] (hH : Nat.card H = 4) :
    Nat.card {z : H // z ≠ 1} = 3 := by
  classical
  have h := Nat.card_congr (Equiv.optionSubtypeNe (1 : H))
  rw [Finite.card_option, hH] at h
  omega

theorem four_le_card {K : Type} {n : ℕ} (hn : 2 ≤ n) (hK : Nat.card K = 2 ^ n) : 4 ≤ Nat.card K := by
  rw [hK]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

theorem isCyclic_of_natCard_le_two {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 2) :
    IsCyclic G := by
  rcases Nat.lt_or_ge (Nat.card G) 2 with h1 | h1
  · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.1 (by omega)
    exact isCyclic_of_subsingleton
  · exact isCyclic_of_prime_card (p := 2) (le_antisymm h h1)

theorem isMulCommutative_of_card_dvd_four {E : Type*} [Group E] [Finite E]
    (h : Nat.card E ∣ 4) : IsMulCommutative E := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : Nat.card E ∣ 2 ^ 2 := h
  obtain ⟨k, hk, hE⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h4
  interval_cases k
  · have : Subsingleton E := (Nat.card_eq_one_iff_unique.mp (by simpa using hE)).1
    exact ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  · have : IsCyclic E := isCyclic_of_prime_card (p := 2) (by simpa using hE)
    infer_instance
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hE

theorem lit_card_modEq_fix {α : Type*} [Finite α] (σ : Equiv.Perm α) (h : σ ^ 5 = 1) :
    Nat.card α ≡ Nat.card {a // σ a = a} [MOD 5] := by
  classical
  have := Fintype.ofFinite α
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h1 := Equiv.Perm.card_compl_supportFinset_modEq (p := 5) (n := 1) (σ := σ) (by simpa using h)
  have h2 : Nat.card {a // σ a = a} = σ.supportFinsetᶜ.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext a
    simp [Equiv.Perm.mem_supportFinset_iff]
  rw [h2, Nat.card_eq_fintype_card]
  exact h1.symm

theorem mul_comm_of_card_le_four {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 4)
    (a b : G) : a * b = b * a := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  obtain h1 | h1 | h1 | h1 : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 := by
    omega
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subsingleton.elim _ _
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := isCyclic_of_prime_card h1
    exact (IsCyclic.isMulCommutative (α := G)).is_comm.comm a b
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have := isCyclic_of_prime_card h1
    exact (IsCyclic.isMulCommutative (α := G)).is_comm.comm a b
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2)
      (by rw [h1]; norm_num)).is_comm.comm a b

theorem mul_comm_of_card_le_three {K : Type*} [Group K] [Finite K] (h : Nat.card K ≤ 3)
    (a b : K) : a * b = b * a := by
  have hpos : 0 < Nat.card K := Nat.card_pos
  interval_cases hK : Nat.card K
  · have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hK).1
    exact Subsingleton.elim _ _
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := isCyclic_of_prime_card hK
    exact @mul_comm _ (IsCyclic.commGroup.toCommMagma) a b
  · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have := isCyclic_of_prime_card hK
    exact @mul_comm _ (IsCyclic.commGroup.toCommMagma) a b

theorem mul_eq_one_of_card_two {G : Type*} [Group G] (h : Nat.card G = 2) {g k : G} (hg : g ≠ 1)
    (hk : k ≠ 1) : g * k = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : G)).1 h
  have hgy := huniq g hg
  have hky := huniq k hk
  have hy2 : y ^ 2 = 1 := by
    have := pow_card_eq_one' (G := G) (x := y)
    rwa [h] at this
  rw [hgy, hky, ← sq]
  exact hy2

theorem mul_self_eq_one_of_card_le_two {Z : Type*} [Group Z] [Finite Z] (hZ : Nat.card Z ≤ 2) (w : Z) : w * w = 1 := by
  have h := pow_card_eq_one' (G := Z) (x := w)
  have hpos : 0 < Nat.card Z := Nat.card_pos
  interval_cases hc : Nat.card Z
  · rw [pow_one] at h; rw [h, one_mul]
  · rw [← sq]; exact h

theorem natCard_mem_le (l : List ℕ) : Nat.card {a // a ∈ l} ≤ l.length := by
  classical
  have e : {a // a ∈ l} ≃ ↥l.toFinset := Equiv.subtypeEquivRight fun a => by simp
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact List.toFinset_card_le l

open scoped Classical in
theorem natCard_ne {α : Type*} [Finite α] (a : α) :
    Nat.card {x : α // x ≠ a} = Nat.card α - 1 := by
  have := Fintype.ofFinite α
  simp [Nat.card_eq_fintype_card, ← Set.card_ne_eq a]

theorem natCard_subtype_mem_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) :
    Nat.card {x // x ∈ l} = l.length := by
  rw [← List.toFinset_card_of_nodup hl, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => List.mem_toFinset.symm)

theorem nat_card_mem_list {α : Type*} [DecidableEq α] (L : List α) (h : L.Nodup) :
    Nat.card {x // x ∈ L} = L.length := by
  have := List.ncard_ofPred_mem (l := L)
  rw [h.dedup] at this
  rw [← this]
  exact Nat.card_coe_set_eq {a | a ∈ L}

theorem odd_card_of_forall_sq_eq_one {L : Type*} [Group L] [Finite L]
    (h : ∀ x : L, x ^ 2 = 1 → x = 1) : Odd (Nat.card L) := by
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  intro h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 h2
  have hx1 := h x (by rw [← hx]; exact pow_orderOf_eq_one x)
  rw [hx1, orderOf_one] at hx
  exact absurd hx (by norm_num)

theorem odd_of_forall_sq_eq_one {X : Type*} [Group X] [Finite X]
    (h : ∀ g : X, g * g = 1 → g = 1) : Odd (Nat.card X) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp hev)
  have h1 := h g (by rw [← sq, ← hg, pow_orderOf_eq_one])
  rw [h1, orderOf_one] at hg
  omega

theorem okEq_card_coords (m : ℕ) :
    Nat.card (Fin m → Multiplicative (ZMod 3)) = 3 ^ m := by
  rw [Nat.card_fun, Nat.card_fin]
  congr 1
  show Nat.card (ZMod 3) = 3
  rw [Nat.card_zmod]

theorem perm3_of_card_six {Y : Type} [Group Y] [Finite Y] (hcard : Nat.card Y = 6)
    (hnc : ∃ a b : Y, a * b ≠ b * a) : Nonempty (Y ≃* Equiv.Perm (Fin 3)) := by
  classical
  have h2 : 2 ∣ Nat.card Y := by rw [hcard]; norm_num
  obtain ⟨x, hx⟩ := @exists_prime_orderOf_dvd_card' Y _ _ 2 ⟨Nat.prime_two⟩ h2
  set P : Subgroup Y := Subgroup.zpowers x with hP
  have hPcard : Nat.card P = 2 := by rw [hP, Nat.card_zpowers, hx]
  have hidx : P.index = 3 := by
    have := Subgroup.card_mul_index P
    rw [hPcard, hcard] at this
    omega
  have hQcard : Nat.card (Y ⧸ P) = 3 := hidx
  let φ : Y →* Equiv.Perm (Y ⧸ P) := MulAction.toPermHom Y (Y ⧸ P)
  have hker : φ.ker ≤ P := by
    intro g hg
    have h1 : φ g = 1 := hg
    have h2 : g • (QuotientGroup.mk (1 : Y) : Y ⧸ P) = QuotientGroup.mk 1 := by
      have := congrArg (fun σ : Equiv.Perm (Y ⧸ P) => σ (QuotientGroup.mk (1 : Y))) h1
      exact this
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h2
    have h3 := QuotientGroup.eq.mp h2
    rw [mul_one] at h3
    simpa using P.inv_mem h3
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hne
    have hgP : g ∈ P := hker hg
    have hkerP : φ.ker = P := by
      refine le_antisymm hker ?_
      have hle : φ.ker ≤ P := hker
      have hcard1 : Nat.card φ.ker ∣ Nat.card P := by
        have := Subgroup.card_dvd_of_le hle
        simpa using this
      have hne1 : Nat.card φ.ker ≠ 1 := by
        intro h1
        have hmem : g ∈ φ.ker := hg
        rw [Subgroup.eq_bot_of_card_eq _ h1] at hmem
        exact hne (Subgroup.mem_bot.mp hmem)
      have hcard2 : Nat.card φ.ker = 2 := by
        rw [hPcard] at hcard1
        rcases (Nat.dvd_prime Nat.prime_two).mp hcard1 with h | h
        · exact absurd h hne1
        · exact h
      exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hcard2, hPcard])).ge
    have hPn : P.Normal := hkerP ▸ φ.normal_ker
    have hcentral : P ≤ Subgroup.center Y := by
      intro p hp
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hp
      rw [Subgroup.mem_center_iff]
      intro y
      have hyx : y * x * y⁻¹ ∈ P := hPn.conj_mem x (Subgroup.mem_zpowers x) y
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hyx
      have hm' : x ^ (m % 2) = y * x * y⁻¹ := by
        have := zpow_mod_orderOf x m
        rw [hx] at this
        simpa using this.trans hm
      have hxne : x ≠ 1 := by
        intro h1
        rw [h1, orderOf_one] at hx
        omega
      have hyx' : y * x * y⁻¹ = x := by
        rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h | h
        · rw [h, zpow_zero] at hm'
          exact absurd (by simpa using (conj_eq_one_iff.mp hm'.symm)) hxne
        · rw [h, zpow_one] at hm'
          exact hm'.symm
      have hyk : y * x ^ k * y⁻¹ = x ^ k := by
        have := conj_zpow (a := y) (b := x) (i := k)
        rw [← this, hyx']
      calc y * x ^ k = (y * x ^ k * y⁻¹) * y := by group
        _ = x ^ k * y := by rw [hyk]
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclic (Y ⧸ P) := isCyclic_of_prime_card hQcard
    have hf : (QuotientGroup.mk' P).ker ≤ Subgroup.center Y := by
      rw [QuotientGroup.ker_mk']; exact hcentral
    obtain ⟨a, b, hab⟩ := hnc
    have := (QuotientGroup.mk' P).isMulCommutative_of_isCyclic_of_ker_le_center hf
    exact hab (IsMulCommutative.is_comm.comm a b)
  have hbij : Function.Bijective φ := by
    refine hinj.bijective_of_nat_card_le ?_
    rw [hcard, Nat.card_perm, hQcard]
    decide
  have : Fintype (Y ⧸ P) := Fintype.ofFinite _
  let e : Y ⧸ P ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hQcard)
  exact ⟨(MulEquiv.ofBijective φ hbij).trans (Equiv.permCongrHom e)⟩

theorem sq_eq_one_of_card_le_two {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 2) (g : G) :
    g ^ 2 = 1 := by
  have hcard := pow_card_eq_one' (G := G) (x := g)
  have hpos : 0 < Nat.card G := Nat.card_pos
  interval_cases hc : Nat.card G
  · have : g = 1 := by simpa using hcard
    rw [this, one_pow]
  · exact hcard

theorem square_one_eq_one_of_odd_card {H : Type*} [Group H] [Finite H] (hH : Odd (Nat.card H))
    {g : H} (hg : g ^ 2 = 1) : g = 1 := by
  have h1 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg
  have h2 : Odd (orderOf g) := Odd.of_dvd_nat hH (orderOf_dvd_natCard g)
  have : orderOf g = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
    · exact h
    · rw [h] at h2
      exact absurd h2 (by decide)
  exact orderOf_eq_one_iff.mp this

theorem three_dvd_card_of_equiv {Γ M : Type} [Group Γ] [Group M] (e : Γ ≃* M)
    (h3 : 3 ∣ Nat.card M) : 3 ∣ Nat.card Γ := by
  rw [Nat.card_congr e.toEquiv]
  exact h3

theorem three_lt_natCard_of_noncomm {G : Type*} [Group G] [Finite G]
    (h : ∃ a b : G, a * b ≠ b * a) : 3 < Nat.card G := by
  by_contra hle
  push Not at hle
  obtain ⟨a, b, hab⟩ := h
  have hpos : 0 < Nat.card G := Nat.card_pos
  have : ∀ x y : G, x * y = y * x := by
    interval_cases hc : Nat.card G
    · intro x y
      have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim _ _
    · have : Fact (Nat.card G).Prime := ⟨by rw [hc]; norm_num⟩
      have := isCyclic_of_prime_card hc
      have : IsMulCommutative G := IsCyclic.isMulCommutative
      intro x y
      exact IsMulCommutative.is_comm.comm x y
    · have : Fact (Nat.card G).Prime := ⟨by rw [hc]; norm_num⟩
      have := isCyclic_of_prime_card hc
      have : IsMulCommutative G := IsCyclic.isMulCommutative
      intro x y
      exact IsMulCommutative.is_comm.comm x y
  exact hab (this a b)

theorem two_elems_of_card_two {Z : Type*} [Group Z] (hZ : Nat.card Z = 2) {a : Z}
    (ha : a ≠ 1) (z : Z) : z = 1 ∨ z = a := by
  by_contra hne
  push Not at hne
  have : Finite Z := Nat.finite_of_card_ne_zero (by rw [hZ]; norm_num)
  have hinj : Function.Injective (![1, a, z] : Fin 3 → Z) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have := Nat.card_le_card_of_injective _ hinj
  rw [hZ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

section

open Matrix
variable {F : Type} [Field F]

omit [Field F] in
theorem card_fin3_fun [Finite F] : Nat.card (Multiplicative (Fin 3 → F)) = Nat.card F ^ 3 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 3),
    Fintype.card_fin]

end

section

open Matrix
variable {F : Type} [Field F] [Fintype F]

omit [Field F] in
theorem card_fin3 : Nat.card (Fin 3 → F) = Fintype.card F ^ 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

end

section

open scoped IsMulCommutative Pointwise
variable {K : Type} [Field K]

omit [Field K] in
theorem exists_finset_four [Finite K] (h4 : 4 ≤ Nat.card K) : ∃ s : Finset K, s.card = 4 := by
  have := Fintype.ofFinite K
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset K)) (n := 4)
    (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card])
  exact ⟨s, hs⟩

end

section

open scoped Matrix
variable {F : Type} [Field F] [Fintype F]

omit [Field F] in
theorem natCard_three (hF : Fintype.card F = 2) :
    Nat.card (Multiplicative (Fin 3 → F)) = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, Fintype.card_fun, hF]
  simp

end

section

open scoped commutatorElement
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Field K] [Finite K] [CharP K 2] in
theorem odd_card_sub_one_of_two_pow {m : ℕ} (hm : 1 ≤ m) (hK : Nat.card K = 2 ^ m) :
    Odd (Nat.card K - 1) := by
  rw [hK]
  obtain ⟨j, hj⟩ : Even (2 ^ m) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  exact ⟨j - 1, by omega⟩

end

section

open scoped commutatorElement
variable {k : Type} [Field k] [Finite k]

omit [Field k] in
theorem exists_card_eq_four (hk : 5 ≤ Nat.card k) : ∃ s : Finset k, s.card = 4 := by
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset k)) (n := 4)
    (by rw [Finset.card_univ, Fintype.card_eq_nat_card]; omega)
  exact ⟨s, hs.2⟩

end

section

variable {K : Type} [Field K] [Finite K] [CharP K 2] {f : ℕ} (hf : 1 ≤ f) (hK : Nat.card K = (2 ^ f) ^ 3)

include hf hK in
omit [Field K] [Finite K] [CharP K 2] in
theorem d4_four_le_card : 4 ≤ Nat.card K := by
  rw [hK]
  have h2 : 2 ≤ 2 ^ f := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  calc 4 ≤ 2 ^ 3 := by norm_num
    _ ≤ (2 ^ f) ^ 3 := Nat.pow_le_pow_left h2 3

end

section

variable {K : Type} [Field K] [Finite K] {m : ℕ}

omit [Field K] [Finite K] in
theorem four_le_of_card (hK : Nat.card K = 2 ^ m) (hm : 2 ≤ m) : 4 ≤ Nat.card K := by
  rw [hK]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm

end

section

universe u w

theorem card_eq_card_image_mul {α β : Type*} [Finite α] (f : α → β) (S : Set β)
    (hS : ∀ b, b ∈ S ↔ ∃ a, f a = b) (m : ℕ) (hm : ∀ b ∈ S, Nat.card {a // f a = b} = m) :
    Nat.card α = Nat.card S * m := by
  classical
  have hfin : Finite S := by
    have : S = Set.range f := Set.ext fun b => (hS b).trans Iff.rfl
    rw [this]; exact (Set.finite_range f).to_subtype
  have : Fintype S := Fintype.ofFinite S
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f)]
  have e : (Σ b : β, {a // f a = b}) ≃ Σ b : S, {a // f a = b} :=
    { toFun := fun p => ⟨⟨p.1, (hS _).2 ⟨p.2.1, p.2.2⟩⟩, p.2⟩
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfin' : ∀ b : S, Finite {a // f a = b} := fun _ => inferInstance
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun (b : S) _ => hm b.1 b.2),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

theorem card_eq_card_mul_of_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) (k : ℕ)
    (h : ∀ b, Nat.card {a // f a = b} = k) : Nat.card α = Nat.card β * k := by
  have : Fintype β := Fintype.ofFinite β
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

theorem card_eq_mul_of_card_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) (k : ℕ)
    (h : ∀ b, Nat.card {a // f a = b} = k) : Nat.card α = k * Nat.card β := by
  classical
  have := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

theorem card_eq_six_of_mulEquiv_perm_three {D : Type} [Group D] [Finite D]
    (e : D ≃* Equiv.Perm (Fin 3)) : Nat.card D = 6 := by
  rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

theorem card_even_vectors_six :
    Nat.card {v : Fin 6 → ZMod 2 // ∑ i, v i = 0} = 32 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem card_filter_eq_nat_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = Nat.card {a // p a} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem card_fin_four_fun : Nat.card (Fin 4 → ZMod 2) = 16 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rfl

theorem card_fix_congr {Q R : Type*} [Group Q] [Group R] (e : Q ≃* R) (α : MulAut Q) :
    Nat.card {q : Q // α q = q} = Nat.card {r : R // MulAut.congr e α r = r} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun q => by simp)

theorem card_fixedPoints_congr {M N : Type} [Group M] [Group N] (e : M ≃* N)
    (g : MulAut M) :
    Nat.card {x : N // MulAut.congr e g x = x} = Nat.card {y : M // g y = y} := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.symm.toEquiv fun x => ?_)
  change (e (g (e.symm x)) = x) ↔ (g (e.symm x) = e.symm x)
  constructor
  · intro h
    have h' := congrArg (fun z => e.symm z) h
    simpa using h'
  · intro h
    rw [h, MulEquiv.apply_symm_apply]

theorem card_fixed_congr {S T : Type*} [Group S] [Group T] (e : S ≃* T) (α : MulAut S) :
    Nat.card {x : T // MulAut.congr e α x = x} = Nat.card {y : S // α y = y} := by
  refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun y => ?_)).symm
  have h : MulAut.congr e α (e y) = e (α y) := by
    rw [MulAut.congr_apply]
    simp
  change α y = y ↔ MulAut.congr e α (e y) = e y
  rw [h, e.injective.eq_iff]

theorem card_mulAut_le_six_of_card_four {V : Type*} [Group V] [Finite V]
    (hV : Nat.card V = 4) : Nat.card (MulAut V) ≤ 6 ∧ Finite (MulAut V) := by
  classical
  let f : MulAut V → Equiv.Perm {v : V // v ≠ 1} := fun a =>
    Equiv.Perm.subtypePerm a.toEquiv (by intro v; simp)
  have hf : Function.Injective f := by
    intro a b hab
    ext v
    by_cases hv : v = 1
    · simp [hv]
    · exact congrArg Subtype.val (DFunLike.congr_fun hab ⟨v, hv⟩)
  have : Fintype V := Fintype.ofFinite V
  have hthree : Nat.card {v : V // v ≠ 1} = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have hone : Fintype.card {v : V // v = 1} = 1 := by simp
    rw [hone, ← Nat.card_eq_fintype_card, hV]
  refine ⟨?_, Finite.of_injective f hf⟩
  calc Nat.card (MulAut V) ≤ Nat.card (Equiv.Perm {v : V // v ≠ 1}) :=
        Nat.card_le_card_of_injective f hf
    _ = 6 := by rw [Nat.card_perm, hthree]; rfl

theorem card_mulAut_sixteen {E : Type*} [Group E] [Finite E]
    (hc : ∀ a b : E, a * b = b * a) (hs : ∀ a : E, a * a = 1) (hcard : Nat.card E = 16) :
    Nat.card (MulAut E) = 20160 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CommGroup E := { ‹Group E› with mul_comm := hc }
  have h2 : ∀ x : Additive E, (2 : ℕ) • x = 0 := fun x => by
    change Additive.ofMul (Additive.toMul x ^ 2) = Additive.ofMul 1
    rw [sq, hs]
  let _ : Module (ZMod 2) (Additive E) := AddCommGroup.zmodModule h2
  have hfin : Module.Finite (ZMod 2) (Additive E) := Module.Finite.of_finite
  have h4 : Module.finrank (ZMod 2) (Additive E) = 4 := by
    have h := Nat.card_congr (Module.finBasis (ZMod 2) (Additive E)).equivFun.toEquiv
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod] at h
    have h1 : Nat.card (Additive E) = 2 ^ 4 := by
      change Nat.card E = 2 ^ 4
      rw [hcard]
      norm_num
    rw [h1] at h
    exact (Nat.pow_right_injective le_rfl h).symm
  let e : MulAut E ≃ (Additive E ≃ₗ[ZMod 2] Additive E) :=
    { toFun := fun α => { (MulEquiv.toAdditive α : Additive E ≃+ Additive E) with
        map_smul' := fun c x => ZMod.map_smul (MulEquiv.toAdditive α) c x }
      invFun := fun f => MulEquiv.toAdditive.symm f.toAddEquiv
      left_inv := fun α => by ext; rfl
      right_inv := fun f => by ext; rfl }
  let b := Module.finBasisOfFinrankEq (ZMod 2) (Additive E) h4
  have hGL := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive E)).toEquiv
  rw [Nat.card_congr e, ← Nat.card_congr hGL,
    ← Nat.card_congr (Matrix.GeneralLinearGroup.toLin' b).toEquiv, Matrix.card_GL_field, ZMod.card]
  decide

theorem card_multiplicative_fin_two_fun (K : Type) [Finite K] :
    Nat.card (Multiplicative (Fin 2 → K)) = Nat.card K ^ 2 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun]
  simp

lemma card_multiplicative_zmod_four : Nat.card (Multiplicative (ZMod 4)) = 4 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem card_nonzero_of_card_four {V : Type} [AddCommGroup V] [Finite V] (h : Nat.card V = 4) :
    Nat.card {v : V // v ≠ 0} = 3 := by
  have h1 : Nat.card {v : V // v ≠ 0} = (({0} : Set V)ᶜ).ncard := by
    rw [← Nat.card_coe_set_eq]
    rfl
  rw [h1, Set.ncard_compl, Set.ncard_singleton, h]

theorem card_punctured (B : Type*) [Group B] [Finite B] :
    Nat.card {b : B // b ≠ 1} = Nat.card B - 1 := by
  classical
  have := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  convert Fintype.card_subtype_compl (fun b : B => b = 1) using 2
  simp

theorem card_subtype_and_add_card_subtype_and_not {α : Type*} [Finite α] (A B : α → Prop) :
    Nat.card {a // A a ∧ B a} + Nat.card {a // A a ∧ ¬ B a} = Nat.card {a // A a} :=
  Set.ncard_inter_add_ncard_sdiff_eq_ncard {a | A a} {a | B a}

theorem card_zmod3_eq_three_pow_one : Nat.card (ZMod 3) = 3 ^ 1 := by simp

theorem card_zmod_three : Nat.card (ZMod 3) = 3 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

lemma claim14_punctured_type_card
    {G : Type*} [Group G] [Finite G] :
    Nat.card {x : G // x ≠ 1} = Nat.card G - 1 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype {x : G // x ≠ 1} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp

theorem claim_1_exists_two_distinct_nontrivial_of_card_gt_two {M : Type*} [Group M] [Finite M]
    (h : 2 < Nat.card M) :
    ∃ x y : M, x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y := by
  have : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.mp h
  by_cases hx : x = 1
  · exact ⟨y, z, fun hy => hxy (hx.trans hy.symm), fun hz => hxz (hx.trans hz.symm), hyz⟩
  · by_cases hy : y = 1
    · exact ⟨x, z, hx, fun hz => hyz (hy.trans hz.symm), hxz⟩
    · exact ⟨x, y, hx, hy, hxy⟩

theorem endpoint_eq_one_of_sq_eq_one_of_odd_card
    {X : Type*} [Group X] [Finite X] (hodd : Odd (Nat.card X))
    (x : X) (hx : x ^ 2 = 1) : x = 1 := by
  have hordTwo : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx
  have hcop : Nat.Coprime 2 (Nat.card X) := hodd.coprime_two_left
  have hordOne : orderOf x ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hordTwo (orderOf_dvd_natCard x)
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hordOne)

theorem eq_or_eq_or_eq_of_card_le_two {H : Type*} [Finite H] (hH : Nat.card H ≤ 2) (a b c : H) :
    a = b ∨ a = c ∨ b = c := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hab, hac, hbc⟩ := hcon
  have hinj : Function.Injective (![a, b, c] : Fin 3 → H) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have := Nat.card_le_card_of_injective _ hinj
  simp at this
  omega

theorem eq_or_inv_of_card_three {H : Type*} [Group H] (hH : Nat.card H = 3)
    {u u' : H} (hu : u ≠ 1) (hu' : u' ≠ 1) : u' = u ∨ u' = u⁻¹ := by
  classical
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have hu3 : orderOf u = 3 := by
    have h1 : orderOf u ∣ 3 := hH ▸ orderOf_dvd_natCard u
    rcases (Nat.dvd_prime Nat.prime_three).1 h1 with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hu
    · exact h
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hu3, hH]
  have hmem : u' ∈ Subgroup.zpowers u := htop ▸ Subgroup.mem_top u'
  rw [mem_zpowers_iff_mem_range_orderOf, hu3] at hmem
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hmem
  have hk3 : k < 3 := Finset.mem_range.1 hk
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact absurd (pow_zero u) hu'
  · exact Or.inl (pow_one u)
  · refine Or.inr ?_
    have h3 : u ^ 3 = 1 := hu3 ▸ pow_orderOf_eq_one u
    exact eq_inv_of_mul_eq_one_right (by simpa [← pow_succ'] using h3)

theorem exists_card_eq_two_pow_of_sq {H : Type*} [Group H] [Finite H] (h : ∀ x : H, x ^ 2 = 1) :
    ∃ n : ℕ, Nat.card H = 2 ^ n :=
  (IsPGroup.iff_card (p := 2)).1 fun x => ⟨1, by simpa using h x⟩

lemma exists_fixed_of_card_mod_three {H : Type} [Group H] {S : Set H}
    [Finite S] {c : H} (hS : ∀ s ∈ S, c * s * c⁻¹ ∈ S) (hc3 : c ^ 3 = 1)
    (hmod : Nat.card S % 3 ≠ 0) : ∃ s ∈ S, c * s * c⁻¹ = s := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fintype S := Fintype.ofFinite S
  have hc3' : c * c * c = 1 := by rw [← hc3, pow_succ, pow_succ, pow_one]
  let f : Function.End ↥S := fun s => ⟨c * s.1 * c⁻¹, hS s.1 s.2⟩
  have hf : f ^ 3 ^ 1 = 1 := by
    rw [pow_one]
    funext w
    apply Subtype.ext
    show c * (c * (c * (w : H) * c⁻¹) * c⁻¹) * c⁻¹ = w
    have : c * (c * (c * (w : H) * c⁻¹) * c⁻¹) * c⁻¹
        = (c * c * c) * w * (c * c * c)⁻¹ := by group
    rw [this, hc3']
    simp
  have key := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 3) (n := 1) hf
  have key' : Nat.card S ≡ Nat.card (Function.fixedPoints f) [MOD 3] := by
    convert key using 2
    · exact Nat.card_eq_fintype_card
    · rw [Nat.card_eq_fintype_card]
  by_contra hne
  push Not at hne
  have h0 : Nat.card (Function.fixedPoints f) = 0 := by
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨s, hs⟩ => ?_⟩
    exact hne s s.2 (congrArg Subtype.val hs)
  rw [h0] at key'
  exact hmod (by simpa [Nat.ModEq] using key')

theorem exists_pow_eq_of_pow_eq_one {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] {n m : ℕ}
    (hcard : Nat.card G = n * m) {x : G} (hx : x ^ m = 1) : ∃ t : G, t ^ n = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = n * m := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcard
  have hm : m ≠ 0 := by
    rintro rfl
    have : 0 < Nat.card G := Nat.card_pos
    rw [hcard] at this
    simp at this
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
  have h1 : (orderOf g : ℤ) ∣ j * m := by
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_mul, zpow_natCast]
    exact hx
  rw [hord] at h1
  push_cast at h1
  have h2 : (n : ℤ) ∣ j := by
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
    rw [mul_comm (n : ℤ) m, mul_comm j m] at h1
    exact (mul_dvd_mul_iff_left hm').1 h1
  obtain ⟨k, rfl⟩ := h2
  exact ⟨g ^ k, by rw [← zpow_natCast, ← zpow_mul, mul_comm]⟩

theorem fixed_point_card_conjugation {X : Type*} (σ ζ : Equiv.Perm X) :
    Nat.card {x // (ζ * σ * ζ⁻¹) x = x} = Nat.card {x // σ x = x} :=
  Nat.card_congr (Equiv.subtypeEquiv ζ⁻¹ fun a => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact ⟨fun h => by simpa using congrArg (fun x => ζ⁻¹ x) h, fun h => by rw [h]; simp⟩)

open scoped commutatorElement in
open Subgroup in
theorem four_dvd_card_of_commute {X : Type*} [Group X] [Finite X] {a b : X}
    (ha : a * a = 1) (hb : b * b = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    (hc : a * b = b * a) : 4 ∣ Nat.card X := by
  have h1 : a * (a * b) = b := by rw [← mul_assoc, ha, one_mul]
  have h2 : b * (a * b) = a := by rw [← mul_assoc, ← hc, mul_assoc, hb, mul_one]
  have h3 : a * b * a = b := by rw [mul_assoc, ← hc, h1]
  have h4 : a * b * b = a := by rw [mul_assoc, hb, mul_one]
  have h5 : a * b * (a * b) = 1 := by rw [← mul_assoc, h3, hb]
  have hia : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hib : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hiab : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right h5
  let V : Subgroup X :=
    { carrier := {1, a, b, a * b}
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          simp only [one_mul, mul_one, ha, hb, h1, h2, h3, h4, h5, ← hc, true_or, or_true]
      one_mem' := Set.mem_insert _ _
      inv_mem' := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · simp
        · simp [hia]
        · simp [hib]
        · simp [hiab] }
  have hab1 : a * b ≠ 1 := fun h => hab (by rw [← hib, ← mul_eq_one_iff_eq_inv.mp h])
  have haab : a ≠ a * b := fun h => hb1 (by
    have := congrArg (a⁻¹ * ·) h
    simpa using this.symm)
  have hbab : b ≠ a * b := fun h => ha1 (by
    have := congrArg (· * b⁻¹) h
    simpa using this.symm)
  have hV : Nat.card V = 4 := by
    show Nat.card ↥({1, a, b, a * b} : Set X) = 4
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair hbab]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hab, haab⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ha1.symm, hb1.symm, hab1.symm⟩
  rw [← hV]
  exact card_subgroup_dvd_card V

theorem ggE6c_length_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = Nat.card {x : Fin n // p x = true} := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter p), List.toFinset_filter,
    List.toFinset_range, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr ⟨fun x => ⟨⟨x.1, List.mem_range.1 ?_⟩, ?_⟩,
    fun y => ⟨y.1.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 y.1.2, y.2⟩⟩,
    fun x => rfl, fun y => rfl⟩
  · exact Finset.mem_range.1 (Finset.mem_filter.1 x.2).1 |> List.mem_range.2
  · exact (Finset.mem_filter.1 x.2).2

theorem ggKGTum_card_M {d p : ℕ} :
    Nat.card (Fin d → Multiplicative (ZMod p)) = p ^ d := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem isMulCommutative_of_card_le_two {G : Type*} [Group G] [Finite G]
    (h : Nat.card G ≤ 2) : IsMulCommutative G := by
  have h2 : Nat.card G ∣ 2 := by
    have hpos : 0 < Nat.card G := Nat.card_pos
    rcases (by omega : Nat.card G = 1 ∨ Nat.card G = 2) with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]
  have := isCyclic_of_card_dvd_prime (p := 2) h2
  infer_instance

theorem lyCardUnitsInt : Nat.card ℤˣ = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int]

theorem map_eq_one_of_pow_two_pow {G Q : Type*} [Group G] [Group Q] [Finite Q]
    (hQ : Odd (Nat.card Q)) (φ : G →* Q) {x : G} {k : ℕ} (hx : x ^ 2 ^ k = 1) : φ x = 1 := by
  have h1 : orderOf (φ x) ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hx, map_one])
  have h2 : orderOf (φ x) ∣ Nat.card Q := orderOf_dvd_natCard (φ x)
  have hcop : Nat.Coprime (2 ^ k) (Nat.card Q) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hQ)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)

theorem mulAut_eq_one_or_apply_eq_inv_of_card_eq_three
    {C : Type*} [Group C] [Finite C]
    (hcard : Nat.card C = 3) (alpha : MulAut C) :
    alpha = 1 ∨ ∀ x : C, alpha x = x⁻¹ := by
  let : IsCyclic C := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact isCyclic_of_prime_card hcard
  let u : (ZMod (Nat.card C))ˣ := IsCyclic.mulAutMulEquiv C alpha
  have hu_cases : u = 1 ∨ u = -1 := by
    have hcases : ∀ v : (ZMod (Nat.card C))ˣ, v = 1 ∨ v = -1 := by
      rw [hcard]
      decide
    exact hcases u
  rcases hu_cases with hu | hu
  · left
    apply (IsCyclic.mulAutMulEquiv C).injective
    simpa [u] using hu
  · right
    intro x
    have : Fintype C := Fintype.ofFinite _
    have : Fintype (MulAut C) := Fintype.ofFinite _
    have : DecidableEq (MulAut C) := Classical.decEq _
    have halpha : alpha = (IsCyclic.mulAutMulEquiv C).symm (-1) := by
      apply (IsCyclic.mulAutMulEquiv C).injective
      simpa [u] using hu
    rw [halpha]
    have h_card_mulAut : Nat.card (MulAut C) = 2 := by
      calc
        Nat.card (MulAut C) = (Nat.card C).totient := IsCyclic.card_mulAut (C)
        _ = 2 := by
          rw [hcard]
          decide
    have h_neg_one_ne_one : (-1 : (ZMod (Nat.card C))ˣ) ≠ 1 := by
      rw [hcard]; decide
    have h_phi_ne_one : (IsCyclic.mulAutMulEquiv C).symm (-1 : (ZMod (Nat.card C))ˣ) ≠ 1 := by
      intro h
      apply h_neg_one_ne_one
      calc
        (-1 : (ZMod (Nat.card C))ˣ) = (IsCyclic.mulAutMulEquiv C) ((IsCyclic.mulAutMulEquiv C).symm (-1)) := by
          simp
        _ = (IsCyclic.mulAutMulEquiv C) 1 := by rw [h]
        _ = 1 := by simp
    have : IsMulCommutative C := IsCyclic.isMulCommutative
    let : CommGroup C := IsMulCommutative.instCommGroup
    let inv_aut : MulAut C :=
      { toFun := λ x : C => x⁻¹
        invFun := λ x : C => x⁻¹
        left_inv := λ x => by simp
        right_inv := λ x => by simp
        map_mul' := λ x y => by
          have hc : IsMulCommutative C := IsCyclic.isMulCommutative
          calc
            (x * y)⁻¹ = y⁻¹ * x⁻¹ := by simp
            _ = x⁻¹ * y⁻¹ := hc.is_comm.comm (y⁻¹) (x⁻¹) }
    have h_inv_ne_one : inv_aut ≠ (1 : MulAut C) := by
      have h_card3 : Fintype.card C = 3 := by
        simpa [Nat.card_eq_fintype_card] using hcard
      have h_gt1 : 1 < Fintype.card C := by
        rw [h_card3]; norm_num
      have h_nontriv : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp h_gt1
      have h_exists : ∃ (x : C), x ≠ 1 := by
        obtain ⟨x, y, hxy⟩ := h_nontriv.exists_pair_ne
        by_cases hx1 : x = 1
        · refine ⟨y, ?_⟩
          intro hy1; apply hxy; rw [hx1, hy1]
        · exact ⟨x, hx1⟩
      rcases h_exists with ⟨z, hz⟩
      intro h
      have hz_inv_eq_z : z⁻¹ = z := by
        calc
          z⁻¹ = inv_aut z := rfl
          _ = (1 : MulAut C) z := by rw [h]
          _ = z := rfl
      have hz_sq_one : z ^ 2 = 1 := by
        have h_zz_one : z * z = 1 := by
          calc
            z * z = z * z⁻¹ := by rw [hz_inv_eq_z]
            _ = 1 := by simp
        calc
          z ^ 2 = z * z := by simp [pow_two]
          _ = 1 := h_zz_one
      have h_dvd2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz_sq_one
      have h_dvd3 : orderOf z ∣ 3 := by
        have : Fintype C := Fintype.ofFinite _
        have h := orderOf_dvd_card (x := z)
        have h_card3 : Fintype.card C = 3 := by
          simpa [Nat.card_eq_fintype_card] using hcard
        rw [h_card3] at h
        exact h
      have h_dvd1 : orderOf z ∣ 1 := by
        have h_gcd := Nat.dvd_gcd h_dvd2 h_dvd3
        simpa [show Nat.gcd 2 3 = 1 from by norm_num] using h_gcd
      have h_order1 : orderOf z = 1 := by
        exact Nat.dvd_one.mp h_dvd1
      apply hz
      exact orderOf_eq_one_iff.mp h_order1
    have h_card_fintype : Fintype.card (MulAut C) = 2 := by
      calc
        Fintype.card (MulAut C) = Nat.card (MulAut C) := (Nat.card_eq_fintype_card (α := MulAut C)).symm
        _ = 2 := h_card_mulAut
    have h_all_auts : (Finset.univ : Finset (MulAut C)) = {1, inv_aut} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · exact Finset.subset_univ _
      · have h_card_goal : Finset.card (Finset.univ : Finset (MulAut C)) ≤ Finset.card ({1, inv_aut} : Finset (MulAut C)) := by
          calc
            Finset.card (Finset.univ : Finset (MulAut C)) = Fintype.card (MulAut C) := by simp
            _ = 2 := h_card_fintype
            _ ≤ Finset.card ({1, inv_aut} : Finset (MulAut C)) := by
              have h_eq : Finset.card ({1, inv_aut} : Finset (MulAut C)) = 2 := by
                rw [Finset.card_insert_eq_ite]
                have h_not_mem : 1 ∉ ({inv_aut} : Finset (MulAut C)) := by
                  intro h; apply Ne.symm h_inv_ne_one; simpa using h
                rw [ite_eq_right h_not_mem]
                norm_num
              rw [h_eq]
        exact h_card_goal
    have h_mem : (IsCyclic.mulAutMulEquiv C).symm (-1 : (ZMod (Nat.card C))ˣ) ∈ (Finset.univ : Finset (MulAut C)) :=
      Finset.mem_univ _
    rw [h_all_auts] at h_mem
    have h_mem_cases : (IsCyclic.mulAutMulEquiv C).symm (-1 : (ZMod (Nat.card C))ˣ) = 1 ∨
      (IsCyclic.mulAutMulEquiv C).symm (-1 : (ZMod (Nat.card C))ˣ) = inv_aut := by
      simpa using h_mem
    rcases h_mem_cases with (h | h)
    · exact False.elim (h_phi_ne_one h)
    · calc
        ((IsCyclic.mulAutMulEquiv C).symm (-1 : (ZMod (Nat.card C))ˣ)) x = inv_aut x := by rw [h]
        _ = x⁻¹ := rfl

theorem natCard_multiplicative (α : Type*) : Nat.card (Multiplicative α) = Nat.card α :=
  Nat.card_congr Multiplicative.ofAdd.symm

theorem natCard_sub {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {x // p x} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem natCard_subtype_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {x // p x} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem natCard_vecThree : Nat.card (Fin 3 → ZMod 2) = 8 := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  rfl

theorem nine_nonempty_zmod_of_cyclic {G : Type*} [Group G] (hG : IsCyclic G) {n : ℕ}
    (h : Nat.card G = n) : Nonempty (G ≃* Multiplicative (ZMod n)) := by
  subst h
  exact ⟨(zmodCyclicMulEquiv hG).symm⟩

theorem noncyclic_of_card_four_and_sq_one
    {A : Type*} [Group A] [Finite A]
    (hcard : Nat.card A = 4) (hsq : ∀ x : A, x ^ 2 = 1) :
    ¬ IsCyclic A := by
  intro hcyc
  rcases (isCyclic_iff_exists_orderOf_eq_natCard (α := A)).mp hcyc with ⟨a, ha⟩
  have horder_dvd : orderOf a ∣ 2 :=
    orderOf_dvd_iff_pow_eq_one.mpr (hsq a)
  rw [hcard] at ha
  rw [ha] at horder_dvd
  norm_num at horder_dvd

theorem nsTor_card_ne {n : ℕ} (a : Fin n) : Nat.card {i : Fin n // i ≠ a} = n - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

theorem odd_card_of_pow_eq_one {G : Type*} [Group G] [Finite G] {M : ℕ} (hM : Odd M)
    (h : ∀ g : G, g ^ M = 1) : Odd (Nat.card G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hodd
  rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hodd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 hodd
  exact hM.not_two_dvd_nat (hg ▸ orderOf_dvd_of_pow_eq_one (h g))

open scoped BigOperators in
theorem pow_surjective_of_coprime_natCard_pf59
    {G : Type u} [Group G] [Finite G] {e : ℕ}
    (he : e.Coprime (Nat.card G)) :
    Function.Surjective (fun g : G => g ^ e) := by
  intro g
  have hcop_order : e.Coprime (orderOf g) :=
    Nat.Coprime.of_dvd_right (orderOf_dvd_natCard g) he
  by_cases h1 : orderOf g = 1
  · refine ⟨1, ?_⟩
    simp [orderOf_eq_one_iff.mp h1]
  have hlt : 1 < orderOf g := by
    exact lt_of_le_of_ne (Nat.succ_le_of_lt (orderOf_pos g)) (Ne.symm h1)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop_order hlt
  refine ⟨g ^ m, ?_⟩
  change (g ^ m) ^ e = g
  rw [← pow_mul, Nat.mul_comm, ← pow_mod_orderOf, hm, pow_one]

theorem psu_odd_card_sub_one {K : Type} {f : ℕ} (hc : Nat.card K = (2 ^ f) ^ 2) (hf : 1 ≤ f) :
    Odd (Nat.card K - 1) := by
  have hpowF : Nat.card K = 2 * 2 ^ (2 * f - 1) := by
    calc Nat.card K = (2 ^ f) ^ 2 := hc
      _ = 2 ^ (f * 2) := by rw [pow_mul]
      _ = 2 ^ (2 * f) := by rw [mul_comm f 2]
      _ = 2 * 2 ^ (2 * f - 1) := by
            conv_lhs => rw [show 2 * f = (2 * f - 1) + 1 by omega]
            rw [pow_add, pow_one]
            ring
  rw [hpowF]
  refine ⟨2 ^ (2 * f - 1) - 1, ?_⟩
  have hX : 1 ≤ 2 ^ (2 * f - 1) := Nat.one_le_two_pow
  omega

theorem qtwoDB36_card_compl (m : ℕ) (c : Fin m) :
    Nat.card {x : Fin m // x ≠ c} = m - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : Fin m => x = c),
    Fintype.card_subtype_eq c, Fintype.card_fin]

lemma s16t3_no_class_two (r : Fin 3 → Fin 3 → Prop)
    (hrefl : ∀ i, r i i)
    (hsymm : ∀ i j, r i j → r j i)
    (hcard : ∀ i, Nat.card {k : Fin 3 // r k i} = 2) : False := by
  classical
  let T : Fin 3 → Finset (Fin 3) := fun i => Finset.univ.filter (fun k => r k i)
  have hT : ∀ i, (T i).card = 2 := by
    intro i
    have h : (T i).card = Nat.card {k : Fin 3 // r k i} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h, hcard i]
  have h0T : (0 : Fin 3) ∈ T 0 := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hrefl 0
  have hErase : ((T 0).erase 0).card = 1 := by
    rw [Finset.card_erase_of_mem h0T, hT 0]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hErase
  have hT0 : T 0 = {0, y} := by
    rw [← Finset.insert_erase h0T, hy]
  have hy0 : y ≠ 0 := by
    have hmem : y ∈ (T 0).erase 0 := by rw [hy]; exact Finset.mem_singleton_self y
    exact (Finset.mem_erase.mp hmem).1
  have hyr : r y 0 := by
    have hmem : y ∈ T 0 := by
      rw [hT0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  have hcard_pair : ({0, y} : Finset (Fin 3)).card = 2 := Finset.card_pair (Ne.symm hy0)
  have hTy : T y = {0, y} := by
    have hsub : ({0, y} : Finset (Fin 3)) ⊆ T y := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hsymm y 0 hyr
      · rw [Finset.mem_singleton] at hk
        rw [hk]
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hrefl y
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hT y, hcard_pair])).symm
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({0, y} : Finset (Fin 3)))
    (t := Finset.univ) (by rw [hcard_pair]; simp)
  have hz0 : z ≠ 0 := by rintro rfl; exact hz (by simp)
  have hzy : z ≠ y := by rintro rfl; exact hz (by simp)
  have hzT0 : z ∉ T 0 := by rw [hT0]; exact hz
  have hzTy : z ∉ T y := by rw [hTy]; exact hz
  have hzall : ({0, y, z} : Finset (Fin 3)) = Finset.univ := by
    have hcard3 : ({0, y, z} : Finset (Fin 3)).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨0, y, z, Ne.symm hy0, Ne.symm hz0, Ne.symm hzy, rfl⟩
    apply Finset.eq_of_subset_of_card_le
    · intro k _; exact Finset.mem_univ k
    · rw [Finset.card_univ, Fintype.card_fin]
      exact hcard3.ge
  have hsubz : T z ⊆ {z} := by
    intro k hk
    by_contra hkz
    have hkrz : r k z := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hk
    have hkz' : k ≠ z := fun h => hkz (Finset.mem_singleton.mpr h)
    have hk' : k = 0 ∨ k = y := by
      have hkmem : k ∈ ({0, y, z} : Finset (Fin 3)) := by rw [hzall]; exact Finset.mem_univ k
      rcases Finset.mem_insert.mp hkmem with h0 | hkmem
      · exact Or.inl h0
      rcases Finset.mem_insert.mp hkmem with hy' | hz'
      · exact Or.inr hy'
      · exact absurd (Finset.mem_singleton.mp hz') hkz'
    rcases hk' with hk0 | hky
    · rw [hk0] at hkrz
      exact hzT0 (by
        simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hsymm 0 z hkrz)
    · rw [hky] at hkrz
      exact hzTy (by
        simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hsymm y z hkrz)
  have hcardz : (T z).card ≤ 1 := by
    calc (T z).card ≤ ({z} : Finset (Fin 3)).card := Finset.card_le_card hsubz
      _ = 1 := Finset.card_singleton z
  exact absurd hcardz (by rw [hT z]; norm_num)

theorem sq_eq_one_of_card_two {H : Type*} [Group H] (h : Nat.card H = 2) (x : H) :
    x ^ 2 = 1 := by
  have hb : (⊥ : Subgroup H).index = 2 := by rw [Subgroup.index_bot]; exact h
  have := Subgroup.sq_mem_of_index_two (H := (⊥ : Subgroup H)) hb x
  simpa using this

theorem sq_surjective_of_odd_card
    {X : Type*} [Group X] [Finite X] (hXodd : Odd (Nat.card X)) :
    Function.Surjective (fun x : X => x ^ 2) := by
  intro x
  have hxord_dvd : orderOf x ∣ Nat.card X := orderOf_dvd_natCard x
  have hxord_odd : Odd (orderOf x) := hXodd.of_dvd_nat hxord_dvd
  have hxord_coprime : Nat.Coprime 2 (orderOf x) := by
    simpa using hxord_odd.coprime_two_left
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (x := x) (n := 2) hxord_coprime
  refine ⟨x ^ m, ?_⟩
  calc
    (x ^ m) ^ 2 = x ^ (m * 2) := by rw [pow_mul]
    _ = x ^ (2 * m) := by rw [Nat.mul_comm]
    _ = (x ^ 2) ^ m := by rw [pow_mul]
    _ = x := hm

theorem three_le_card_of_mem' {X : Type*} {Γ : Set X} [Finite Γ] {a b c : X}
    (ha : a ∈ Γ) (hb : b ∈ Γ) (hc : c ∈ Γ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ Nat.card Γ := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩]
  exact Set.ncard_le_ncard (by rintro x (rfl | rfl | rfl) <;> assumption) (Set.toFinite _)

theorem unique_involution_of_cyclic_two_group {A : Type*} [Group A] [Finite A]
    (hcyc : IsCyclic A) {m : ℕ} (hm : 1 ≤ m)
    (hcard : Nat.card A = 2 ^ m) :
    ∀ x y : A, x ≠ 1 → x ^ 2 = 1 → y ≠ 1 → y ^ 2 = 1 → x = y := by
  classical
  let : IsCyclic A := hcyc
  rcases IsCyclic.exists_monoid_generator (α := A) with ⟨g, hg⟩
  have hord : orderOf g = 2 ^ m := by
    rw [← hcard]
    apply orderOf_eq_card_of_forall_mem_zpowers
    intro x
    rcases hg x with ⟨k, rfl⟩
    exact ⟨k, zpow_natCast g k⟩
  have hmm : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
    calc
      2 * 2 ^ (m - 1) = 2 ^ (m - 1) * 2 := by rw [Nat.mul_comm]
      _ = 2 ^ (m - 1 + 1) := by exact (pow_succ 2 (m - 1)).symm
      _ = 2 ^ m := by rw [hmm]
  have hgpow : g ^ (2 ^ m) = 1 := by
    exact (orderOf_dvd_iff_pow_eq_one (x := g) (n := 2 ^ m)).1 (by simp [hord])
  have h2h : (g ^ (2 ^ (m - 1))) ^ 2 = 1 := by
    calc
      (g ^ (2 ^ (m - 1))) ^ 2 = g ^ (2 ^ (m - 1) * 2) := by
        exact (pow_mul g (2 ^ (m - 1)) 2).symm
      _ = g ^ (2 * 2 ^ (m - 1)) := by rw [Nat.mul_comm]
      _ = g ^ (2 ^ m) := by rw [h2m]
      _ = 1 := hgpow
  have h_pow_odd : ∀ k : ℕ, (g ^ (2 ^ (m - 1))) ^ (2 * k + 1) = g ^ (2 ^ (m - 1)) := by
    intro k
    calc
      (g ^ (2 ^ (m - 1))) ^ (2 * k + 1) =
          (g ^ (2 ^ (m - 1))) ^ (2 * k) * g ^ (2 ^ (m - 1)) := by
        exact pow_succ (g ^ (2 ^ (m - 1))) (2 * k)
      _ = ((g ^ (2 ^ (m - 1))) ^ 2) ^ k * g ^ (2 ^ (m - 1)) := by
        exact congrArg (fun z : A => z * g ^ (2 ^ (m - 1)))
          (pow_mul (g ^ (2 ^ (m - 1))) 2 k)
      _ = 1 ^ k * g ^ (2 ^ (m - 1)) := by rw [h2h]
      _ = g ^ (2 ^ (m - 1)) := by simp
  intro x y hx1 hx2 hy1 hy2
  rcases hg x with ⟨a, rfl⟩
  rcases hg y with ⟨b, rfl⟩
  have hxa : orderOf g ∣ 2 * a := by
    apply (orderOf_dvd_iff_pow_eq_one (x := g) (n := 2 * a)).2
    simpa [pow_mul, Nat.mul_comm] using hx2
  have hya : orderOf g ∣ 2 * b := by
    apply (orderOf_dvd_iff_pow_eq_one (x := g) (n := 2 * b)).2
    simpa [pow_mul, Nat.mul_comm] using hy2
  have hdiv_a : 2 ^ (m - 1) ∣ a := by
    rw [hord] at hxa
    rw [← h2m] at hxa
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hxa
  have hdiv_b : 2 ^ (m - 1) ∣ b := by
    rw [hord] at hya
    rw [← h2m] at hya
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hya
  rcases hdiv_a with ⟨a', rfl⟩
  rcases hdiv_b with ⟨b', rfl⟩
  have hx_ne : (g ^ (2 ^ (m - 1))) ^ a' ≠ 1 := by
    simpa [pow_mul] using hx1
  have hy_ne : (g ^ (2 ^ (m - 1))) ^ b' ≠ 1 := by
    simpa [pow_mul] using hy1
  have hodd_a : Odd a' := by
    rcases Nat.even_or_odd a' with he | ho
    · exfalso
      rcases he with ⟨k, rfl⟩
      have hkk : (g ^ (2 ^ (m - 1))) ^ (k + k) = 1 := by
        calc
          (g ^ (2 ^ (m - 1))) ^ (k + k) = (g ^ (2 ^ (m - 1))) ^ (2 * k) := by
            rw [Nat.two_mul]
          _ = ((g ^ (2 ^ (m - 1))) ^ 2) ^ k := by
            exact pow_mul (g ^ (2 ^ (m - 1))) 2 k
          _ = 1 ^ k := by rw [h2h]
          _ = 1 := by simp
      exact hx_ne hkk
    · exact ho
  have hodd_b : Odd b' := by
    rcases Nat.even_or_odd b' with he | ho
    · exfalso
      rcases he with ⟨k, rfl⟩
      have hkk : (g ^ (2 ^ (m - 1))) ^ (k + k) = 1 := by
        calc
          (g ^ (2 ^ (m - 1))) ^ (k + k) = (g ^ (2 ^ (m - 1))) ^ (2 * k) := by
            rw [Nat.two_mul]
          _ = ((g ^ (2 ^ (m - 1))) ^ 2) ^ k := by
            exact pow_mul (g ^ (2 ^ (m - 1))) 2 k
          _ = 1 ^ k := by rw [h2h]
          _ = 1 := by simp
      exact hy_ne hkk
    · exact ho
  rcases hodd_a with ⟨ka, rfl⟩
  rcases hodd_b with ⟨kb, rfl⟩
  calc
    g ^ (2 ^ (m - 1) * (2 * ka + 1)) = (g ^ (2 ^ (m - 1))) ^ (2 * ka + 1) := by
      exact pow_mul g (2 ^ (m - 1)) (2 * ka + 1)
    _ = g ^ (2 ^ (m - 1)) := h_pow_odd ka
    _ = (g ^ (2 ^ (m - 1))) ^ (2 * kb + 1) := (h_pow_odd kb).symm
    _ = g ^ (2 ^ (m - 1) * (2 * kb + 1)) := by
      exact (pow_mul g (2 ^ (m - 1)) (2 * kb + 1)).symm

theorem w16g_two_mul_card_le_sum {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (h2 : ∀ i, 2 ≤ f i) : 2 * Nat.card ι ≤ ∑ i, f i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : ι => 2) (g := f)
    (fun i _ => h2 i)
  rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    mul_comm] at h
  exact h

theorem wreath_card_zmod_three : Nat.card (Multiplicative (ZMod 3)) = 3 := by
  simp

section

open Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Field K] [Finite K] [CharP K 2] in
theorem qTwoNGB_card_eq (hK : Nat.card K = 4) : Nat.card K = ((2 : ℕ) ^ 1) ^ 2 := by
  rw [hK]; norm_num

end

section

open scoped BigOperators
open Multiplicative
variable {n : ℕ} {p : ℕ}

end

section

open scoped Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2] {n : ℕ}

omit [Field K] [Finite K] [CharP K 2] in
theorem card_eq_two_pow_of_card (hK : Nat.card K = (2 ^ n) ^ 2) : Nat.card K = 2 ^ (2 * n) := by
  rw [hK, ← pow_mul, mul_comm]

end

section

open scoped MatrixGroups
variable {F : Type*} [Field F] [Finite F] [CharP F 2]

omit [Field F] [Finite F] [CharP F 2] in
lemma card_fin_two_pi : Nat.card (Fin 2 → F) = Nat.card F ^ 2 := by
  rw [Nat.card_fun, Nat.card_fin]

end

section

open scoped MatrixGroups
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem odd_natCard_zmod_three : Odd (Nat.card (ZMod 3)) := by
  rw [Nat.card_zmod]
  decide

end

section

variable {A : Type} [CommGroup A]

theorem cmp_exists_ne_one (hA : Nat.card A = 3) : ∃ ζ : A, ζ ≠ 1 := by
  by_contra h
  push Not at h
  have : Subsingleton A := ⟨fun a b => by rw [h a, h b]⟩
  rw [Nat.card_unique] at hA
  omega

theorem cmp_pow_three (hA : Nat.card A = 3) (a : A) : a ^ 3 = 1 := by
  rw [← hA]
  exact pow_card_eq_one'

end

section

variable {K : Type} [Field K] [Finite K] {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

end

end

end CFSG

end

namespace CFSG.StandardType.E6QTwo
open CFSG
variable {A : Type} [CommGroup A]

public theorem cmp_pow_eq_one_of_dvd (hA : Nat.card A = 3) {ν : ℕ} (hn : 3 ∣ ν) (a : A) :
    a ^ ν = 1 := by
  obtain ⟨m, rfl⟩ := hn
  rw [pow_mul, cmp_pow_three hA, one_pow]

end CFSG.StandardType.E6QTwo

namespace CFSG.StandardType.E6QTwo
open CFSG
variable {A : Type} [CommGroup A]

public theorem cmp_eq_one_of_pow (hA : Nat.card A = 3) {r : A} {ν : ℕ} (hn : ¬ 3 ∣ ν)
    (hr : r ^ ν = 1) : r = 1 := by
  have h1 : orderOf r ∣ ν := orderOf_dvd_of_pow_eq_one hr
  have h2 : orderOf r ∣ 3 := orderOf_dvd_of_pow_eq_one (cmp_pow_three hA r)
  have h3 : orderOf r ∣ Nat.gcd ν 3 := Nat.dvd_gcd h1 h2
  have hg : Nat.gcd ν 3 = 1 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn).symm
  rw [hg, Nat.dvd_one, orderOf_eq_one_iff] at h3
  exact h3

end CFSG.StandardType.E6QTwo

namespace CFSG.Quasithin.S1421L2Two

public theorem pow_six_eq_one_of_equiv_perm_three {X : Type*} [Group X]
    (φ : X ≃* Equiv.Perm (Fin 3)) (x : X) : x ^ 6 = 1 := by
  apply φ.injective
  rw [map_pow, map_one, ← card_perm_three]
  exact pow_card_eq_one'

end CFSG.Quasithin.S1421L2Two
