module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Init.Classical
public import Init.Core
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.NormNum.Prime

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.SpecificGroups.KleinFour`

Lemmas about notions from `Mathlib.GroupTheory.SpecificGroups.KleinFour` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem e22pl2pgl_isKleinFour_of_mulEquiv {X Y : Type*} [Group X] [Group Y] [IsKleinFour Y] (e : X ≃* Y) :
    IsKleinFour X :=
  ⟨by rw [Nat.card_congr e.toEquiv]; exact IsKleinFour.card_four,
    by rw [Monoid.exponent_eq_of_mulEquiv e]; exact IsKleinFour.exponent_two⟩

theorem e22pl2sevb_isKleinFour_of_card {G : Type*} [Group G] {V : Subgroup G}
    (hc : Nat.card V = 4) (hsq : ∀ v ∈ V, v * v = 1) : IsKleinFour ↥V := by
  refine ⟨hc, ?_⟩
  have h2 : Monoid.exponent ↥V ∣ 2 := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    rw [pow_two]
    exact Subtype.ext (hsq x x.2)
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
  · exfalso
    have : Finite ↥V := Nat.finite_of_card_ne_zero (by omega)
    rw [Monoid.exp_eq_one_iff, ← Finite.card_le_one_iff_subsingleton] at h
    omega
  · exact h

theorem isKleinFour_of_card_exp {G : Type} [Group G] {U : Subgroup G} (hcard : Nat.card U = 4)
    (hexp : ∀ x ∈ U, x * x = 1) : IsKleinFour ↥U := by
  refine ⟨hcard, ?_⟩
  have hdvd : Monoid.exponent ↥U ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun x => by
      rw [pow_two]
      exact Subtype.ext (hexp x x.2)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
  · exfalso
    have hsub : Subsingleton ↥U := Monoid.exp_eq_one_iff.mp h1
    have h := Nat.card_unique (α := ↥U)
    rw [hcard] at h
    omega
  · exact h1

theorem isKleinFour_of_card_four' {H : Type*} [Group H] (h4 : Nat.card H = 4)
    (hsq : ∀ x : H, x * x = 1) : IsKleinFour H := by
  refine ⟨h4, ?_⟩
  have hsq' : ∀ x : H, x ^ 2 = 1 := fun x => by rw [pow_two, hsq]
  rcases (Nat.dvd_prime Nat.prime_two).mp (Monoid.exponent_dvd_of_forall_pow_eq_one hsq') with
    h | h
  · have : Subsingleton H := Monoid.exp_eq_one_iff.mp h
    have := Nat.card_of_subsingleton (1 : H)
    omega
  · exact h

theorem isKleinFour_of_card_four_sq {H : Type*} [Group H] (h4 : Nat.card H = 4)
    (hsq : ∀ x : H, x ^ 2 = 1) : IsKleinFour H := by
  refine ⟨h4, ?_⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp (Monoid.exponent_dvd_of_forall_pow_eq_one hsq) with
    h | h
  · have : Subsingleton H := Monoid.exp_eq_one_iff.mp h
    have := Nat.card_of_subsingleton (1 : H)
    omega
  · exact h

theorem isKleinFour_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsKleinFour A) : IsKleinFour B :=
  ⟨(Nat.card_congr e.toEquiv).symm.trans h.card_four,
    (Monoid.exponent_eq_of_mulEquiv e).symm.trans h.exponent_two⟩

theorem isKleinFour_of_not_isCyclic {T : Type*} [Group T]
    (hcard : Nat.card T = 4) (hcyc : ¬ IsCyclic T) : IsKleinFour T := by
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial T := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨hcard, (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg => ?_⟩
  have hdvd : orderOf g ∣ 2 ^ 2 := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, ← hcard]
    exact orderOf_dvd_natCard g
  obtain ⟨k, hk, hgk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  interval_cases k
  · exact absurd (orderOf_eq_one_iff.mp (by simpa using hgk)) hg
  · simpa using hgk
  · exact absurd (isCyclic_of_orderOf_eq_card g (by rw [hgk, hcard]; norm_num)) hcyc

theorem kleinFour_mul_comm {G : Type*} [Group G] {V : Subgroup G} (hV : IsKleinFour ↥V) {x y : G}
    (hx : x ∈ V) (hy : y ∈ V) : x * y = y * x := by
  have h1 : x * y * (x * y) = 1 := congrArg Subtype.val (hV.mul_self ⟨x * y, V.mul_mem hx hy⟩)
  have h2 : x * x = 1 := congrArg Subtype.val (hV.mul_self ⟨x, hx⟩)
  have h3 : y * y = 1 := congrArg Subtype.val (hV.mul_self ⟨y, hy⟩)
  calc x * y = (x * y)⁻¹ := (inv_eq_of_mul_eq_one_right h1).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [inv_eq_of_mul_eq_one_right h2, inv_eq_of_mul_eq_one_right h3]

section

open Subgroup
variable {G : Type} [Group G] {V : Subgroup G}

theorem exists_ne_of_isKleinFour (hV : IsKleinFour V) (u : G) :
    ∃ v ∈ V, v ≠ 1 ∧ v ≠ u := by
  by_contra h
  push Not at h
  have hsub : (V : Set G) ⊆ {1, u} := fun v hv => by
    by_cases hv1 : v = 1
    · exact Or.inl hv1
    · exact Or.inr (h v hv hv1)
  have h1 : Nat.card V ≤ 2 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
    calc (V : Set G).ncard ≤ ({1, u} : Set G).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  rw [@IsKleinFour.card_four V _ hV] at h1
  omega

theorem klein_sq (hV : IsKleinFour V) {v : G} (hv : v ∈ V) : v * v = 1 :=
  congrArg Subtype.val (@IsKleinFour.mul_self V _ hV ⟨v, hv⟩)

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem isKleinFour_of_card_four_ch62 {X : Subgroup G} (h4 : Nat.card X = 4)
    (hsq : ∀ x ∈ X, x ^ 2 = 1) : IsKleinFour ↥X := by
  refine ⟨h4, ?_⟩
  have hsq' : ∀ x : ↥X, x ^ 2 = 1 := fun x => Subtype.ext (by simpa using hsq x x.2)
  rcases (Nat.dvd_prime Nat.prime_two).mp (Monoid.exponent_dvd_of_forall_pow_eq_one hsq') with
    h1 | h1
  · have : Subsingleton ↥X := Monoid.exp_eq_one_iff.mp h1
    have := Nat.card_of_subsingleton (1 : ↥X)
    omega
  · exact h1

end

section

open scoped Pointwise
open Subgroup
variable {A₀ : Type*} [Group A₀] {X : Subgroup A₀}

theorem mul_self_of_isKleinFour (hX : IsKleinFour X) {x : A₀} (hx : x ∈ X) :
    x * x = 1 := by
  have := hX
  exact congrArg Subtype.val (IsKleinFour.mul_self (⟨x, hx⟩ : X))

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem exists_ne_one_of_isKleinFour {B : Subgroup G} (hB : IsKleinFour B) :
    ∃ b ∈ B, b ≠ 1 := by
  refine (Subgroup.bot_or_exists_ne_one B).resolve_left fun hB1 => ?_
  have h4 := hB.card_four
  rw [hB1, card_bot] at h4
  exact absurd h4 (by norm_num)

end

section

variable {G : Type*} [Group G]

end

section

variable {G : Type} [Group G]

theorem klein_comm {V : Subgroup G} (hV : IsKleinFour ↥V) {x y : G} (hx : x ∈ V)
    (hy : y ∈ V) : x * y = y * x := by
  exact congrArg Subtype.val (hV.isMulCommutative.is_comm.comm (⟨x, hx⟩ : ↥V) ⟨y, hy⟩)

end

section

universe u

theorem exists_pair_ne_of_isKleinFour {H : Type*} [Group H] [IsKleinFour H] :
    ∃ x y : H, x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y := by
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [IsKleinFour.card_four]; norm_num)
  have : Nontrivial H :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [IsKleinFour.card_four]; norm_num)
  obtain ⟨x, hx⟩ := exists_ne (1 : H)
  obtain ⟨y, hy⟩ : ∃ y : H, y ∉ Subgroup.zpowers x := by
    by_contra h
    exact IsKleinFour.not_isCyclic
      ⟨⟨x, fun y => Subgroup.mem_zpowers_iff.mp (not_not.mp (not_exists.mp h y))⟩⟩
  exact ⟨x, y, hx, fun h => hy (h ▸ Subgroup.one_mem _), fun h => hy (h ▸ Subgroup.mem_zpowers x)⟩

open scoped Pointwise in
theorem isKleinFour_map_mulEquiv
    {G : Type u} [Group G] [Finite G]
    (V : Subgroup G) (hV : IsKleinFour V) (e : G ≃* G) :
    IsKleinFour (V.map e.toMonoidHom) := by
  let eV : V ≃* V.map e.toMonoidHom :=
    Subgroup.equivMapOfInjective V e.toMonoidHom e.injective
  exact {
    card_four := (Nat.card_congr eV.toEquiv).symm.trans hV.card_four
    exponent_two := (Monoid.exponent_eq_of_mulEquiv eV.symm).trans hV.exponent_two
  }

theorem isKleinFour_prod :
    IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_prod]
    simp
  · refine (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg => ?_
    refine orderOf_eq_prime ?_ hg
    rcases g with ⟨a, b⟩
    revert a b
    decide

theorem isKleinFour_subgroupOf_of_le {G : Type*} [Group G] {T H : Subgroup G} (hTH : T ≤ H)
    (hT : IsKleinFour T) : IsKleinFour (T.subgroupOf H) :=
  ⟨by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hTH).toEquiv]; exact hT.card_four,
    by rw [Monoid.exponent_eq_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hTH)]
       exact hT.exponent_two⟩

theorem kleinFourAut_card (V : Type*) [Group V] [IsKleinFour V] :
    Nat.card (MulAut V) = 6 := by
  classical
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [IsKleinFour.card_four (G := V)]; decide)
  let : Fintype V := Fintype.ofFinite V
  let φ : MulAut V →* Equiv.Perm {v : V // v ≠ 1} :=
    { toFun := fun a => Equiv.Perm.subtypePerm a.toEquiv (by intro v; simp)
      map_one' := by ext v; rfl
      map_mul' := by intro a b; ext v; rfl }
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b hab => ?_, fun σ => ?_⟩
    · ext v
      by_cases hv : v = 1
      · simp [hv]
      · exact congrArg Subtype.val (DFunLike.congr_fun hab ⟨v, hv⟩)
    · let e := Equiv.Perm.ofSubtype σ
      have he : e 1 = 1 := Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp)
      refine ⟨IsKleinFour.mulEquiv e he, ?_⟩
      ext v
      exact Equiv.Perm.ofSubtype_apply_coe σ v
  have hthree : Fintype.card {v : V // v ≠ 1} = 3 := by
    rw [Fintype.card_subtype_compl]
    have hone : Fintype.card {v : V // v = 1} = 1 := by simp
    rw [hone, IsKleinFour.card_four']
  rw [Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_eq_fintype_card, Fintype.card_perm,
    hthree]
  decide

theorem mulAut_sq_eq_one_of_kleinFour {V : Type*} [Group V] [IsKleinFour V] (ψ : MulAut V) {b : V}
    (hb : b ≠ 1) (hψb : ψ b = b) : ψ ^ 2 = 1 := by
  have hsq : ∀ x : V, x * x = 1 := fun x => by
    rw [← sq, ← IsKleinFour.exponent_two (G := V)]
    exact Monoid.pow_exponent_eq_one x
  ext y
  rw [sq, MulAut.mul_apply, MulAut.one_apply]
  by_cases hy1 : y = 1
  · rw [hy1, map_one, map_one]
  by_cases hyb : y = b
  · rw [hyb, hψb, hψb]
  have hψy1 : ψ y ≠ 1 := fun h => hy1 (ψ.injective (h.trans (map_one ψ).symm))
  have hψyb : ψ y ≠ b := fun h => hyb (ψ.injective (h.trans hψb.symm))
  by_cases hψyy : ψ y = y
  · rw [hψyy, hψyy]
  · have h1 : ψ y = y * b := IsKleinFour.eq_mul_of_ne_all hy1 hb hyb hψy1 hψyy hψyb
    rw [h1, map_mul, h1, hψb, mul_assoc, hsq b, mul_one]

section

open Subgroup
variable {V : Type*} [Group V] [IsKleinFour V]

theorem card_nontrivial : Nat.card {x : V // x ≠ 1} = 3 := by
  classical
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [IsKleinFour.card_four]; norm_num)
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card, IsKleinFour.card_four]

end

section

open scoped Classical IsKleinFour
variable (E : Type u) [Group E] [IsKleinFour E]

theorem kleinFour_nonidentity_card : Nat.card {x : E // x ≠ 1} = 3 := by
  let : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl (fun x : E => x = 1)]
  simp

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] {T : Subgroup G} [IsKleinFour T]

theorem kleinFour_eq_mul {a b c : G} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (ha1 : a ≠ 1)
    (hb1 : b ≠ 1) (hab : a ≠ b) (hc1 : c ≠ 1) (hca : c ≠ a) (hcb : c ≠ b) : c = a * b := by
  have := IsKleinFour.eq_mul_of_ne_all (G := T) (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) (z := ⟨c, hc⟩)
    (fun h => ha1 (congrArg Subtype.val h)) (fun h => hb1 (congrArg Subtype.val h))
    (fun h => hab (congrArg Subtype.val h)) (fun h => hc1 (congrArg Subtype.val h))
    (fun h => hca (congrArg Subtype.val h)) (fun h => hcb (congrArg Subtype.val h))
  exact congrArg Subtype.val this

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem isKleinFour_of_card_four_of_sq {W : Subgroup G} (hcard : Nat.card W = 4)
    (hsq : ∀ x ∈ W, x ^ 2 = 1) : IsKleinFour ↥W where
  card_four := hcard
  exponent_two := by
    have : Fintype ↥W := Fintype.ofFinite ↥W
    have : Nontrivial ↥W := by
      rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hcard]
      norm_num
    rw [Monoid.exponent_eq_prime_iff (by norm_num : Nat.Prime 2)]
    intro x hx
    refine orderOf_eq_prime ?_ hx
    apply Subtype.ext
    simpa using hsq (x : G) x.2

end

section

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem orderOf_eq_two_of_kleinFour {H : Subgroup G} (hH : IsKleinFour H) {x : G}
    (hx : x ∈ H) (hx1 : x ≠ 1) : orderOf x = 2 := by
  have : IsKleinFour H := hH
  have h := IsKleinFour.mul_self (⟨x, hx⟩ : H)
  exact orderOf_eq_prime (by rw [pow_two]; exact congrArg Subtype.val h) hx1

end

end

end CFSG
