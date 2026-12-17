module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.Topology.Closure
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.List.Basic
public import Init.Data.List.BasicAux
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Option.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.GetElem
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Subgroup.Lattice`

Lemmas about notions from `Mathlib.Algebra.Group.Subgroup.Lattice` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem aux_LineEq_mem_form {G : Type*} [Group G] (u d : G) (hud : u * d = d * u) (x : G)
    (hx : x ∈ Subgroup.closure ({u, d} : Set G)) : ∃ a b : ℤ, x = u ^ a * d ^ b := by
  have hcomm : Commute u d := hud
  let S : Subgroup G :=
    { carrier := {x | ∃ a b : ℤ, x = u ^ a * d ^ b}
      mul_mem' := by
        rintro x y ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
        refine ⟨a + c, b + e, ?_⟩
        have hc : d ^ b * u ^ c = u ^ c * d ^ b := (Commute.zpow_zpow hcomm c b).eq.symm
        calc u ^ a * d ^ b * (u ^ c * d ^ e)
            = u ^ a * (d ^ b * u ^ c) * d ^ e := by simp only [mul_assoc]
          _ = u ^ a * (u ^ c * d ^ b) * d ^ e := by rw [hc]
          _ = u ^ (a + c) * d ^ (b + e) := by
            rw [zpow_add, zpow_add]
            simp only [mul_assoc]
      one_mem' := ⟨0, 0, by simp⟩
      inv_mem' := by
        rintro x ⟨a, b, rfl⟩
        refine ⟨-a, -b, ?_⟩
        rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]
        exact (Commute.zpow_zpow hcomm (-a) (-b)).eq.symm }
  have hle : Subgroup.closure ({u, d} : Set G) ≤ S := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with h | h
    · exact (⟨1, 0, by simp [h]⟩ : ∃ a b : ℤ, y = u ^ a * d ^ b)
    · exact (⟨0, 1, by simp [h]⟩ : ∃ a b : ℤ, y = u ^ a * d ^ b)
  exact hle hx

theorem b_mem_B {H : Type} [Group H] (a b : H) :
    a ∈ Subgroup.closure ({a, b} : Set H) := Subgroup.subset_closure (Set.mem_insert _ _)

theorem burnsideJ4NP_closure_elemAb {G : Type*} [Group G] {s : Set G}
    (hc : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) (hs : ∀ a ∈ s, a * a = 1) :
    (∀ x ∈ Subgroup.closure s, ∀ y ∈ Subgroup.closure s, x * y = y * x) ∧
      ∀ x ∈ Subgroup.closure s, x * x = 1 := by
  have hcomm : ∀ x ∈ Subgroup.closure s, ∀ y ∈ Subgroup.closure s, x * y = y * x := by
    have hle : Subgroup.closure s ≤ Subgroup.centralizer s :=
      (Subgroup.closure_le _).mpr fun a ha => Subgroup.mem_centralizer_iff.mpr fun b hb =>
        (hc a ha b hb).symm
    intro x hx y hy
    have hx' : x ∈ Subgroup.centralizer (Subgroup.closure s : Set G) := by
      rw [Subgroup.centralizer_closure]
      exact hle hx
    exact (Subgroup.mem_centralizer_iff.mp hx' y hy).symm
  refine ⟨hcomm, fun x hx => ?_⟩
  induction hx using Subgroup.closure_induction with
  | mem a ha => exact hs a ha
  | one => simp
  | mul a b ha hb iha ihb =>
    calc a * b * (a * b) = a * (b * a) * b := by group
      _ = a * (a * b) * b := by rw [hcomm b hb a ha]
      _ = (a * a) * (b * b) := by group
      _ = 1 := by rw [iha, ihb, one_mul]
  | inv a ha iha =>
    calc a⁻¹ * a⁻¹ = (a * a)⁻¹ := by group
      _ = 1 := by rw [iha, inv_one]

theorem cdP3_closure_cube {G : Type*} [Group G] {c₁ c₂ : G}
    (hcomm : c₁ * c₂ = c₂ * c₁) (h1 : c₁ ^ 3 = 1) (h2 : c₂ ^ 3 = 1) :
    ∀ x ∈ Subgroup.closure ({c₁, c₂} : Set G), x ^ 3 = 1 := by
  set B : Subgroup G := Subgroup.closure ({c₁, c₂} : Set G) with hB
  have hle : B ≤ Subgroup.centralizer (B : Set G) := by
    rw [hB, Subgroup.centralizer_closure, Subgroup.closure_le]
    intro x hx
    change x ∈ Subgroup.centralizer ({c₁, c₂} : Set G)
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact hcomm.symm
    · exact hcomm
    · rfl
  have hcommB : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x := by
    intro x hx y hy
    exact ((Subgroup.mem_centralizer_iff.mp (hle hx)) y hy).symm
  intro x hx
  rw [hB] at hx
  refine Subgroup.closure_induction (k := ({c₁, c₂} : Set G)) ?_ ?_ ?_ ?_ hx
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  · simp
  · intro x y hx hy hpx hpy
    have hxy : Commute x y := hcommB x (by rw [hB]; exact hx) y (by rw [hB]; exact hy)
    rw [hxy.mul_pow 3, hpx, hpy, mul_one]
  · intro x hx hpx
    rw [inv_pow, hpx, inv_one]

theorem closure_comm {G : Type*} [Group G] {T : Set G} (hc : ∀ t ∈ T, ∀ t' ∈ T, t * t' = t' * t)
    {x y : G} (hx : x ∈ Subgroup.closure T) (hy : y ∈ Subgroup.closure T) : x * y = y * x := by
  have := Subgroup.isMulCommutative_closure (k := T) fun a ha b hb _ => hc a ha b hb
  exact setLike_mul_comm hx hy

theorem closure_comm_of_comm {Γ : Type*} [Group Γ] (s : Set Γ) (hc : ∀ g ∈ s, ∀ h ∈ s, g * h = h * g) :
    ∀ x ∈ Subgroup.closure s, ∀ y ∈ Subgroup.closure s, x * y = y * x := by
  have h1 : ∀ g ∈ s, ∀ y ∈ Subgroup.closure s, Commute g y := by
    intro g hg y hy
    induction hy using Subgroup.closure_induction with
    | mem h hh => exact hc g hg h hh
    | one => exact Commute.one_right g
    | mul a b _ _ ha hb => exact ha.mul_right hb
    | inv a _ ha => exact ha.inv_right
  intro x hx y hy
  have : Commute x y := by
    induction hx using Subgroup.closure_induction with
    | mem g hg => exact h1 g hg y hy
    | one => exact Commute.one_left y
    | mul a b _ _ ha hb => exact ha.mul_left hb
    | inv a _ ha => exact ha.inv_left
  exact this.eq

theorem closure_insert_closure {G : Type*} [Group G] (a : G) (A : Set G) :
    Subgroup.closure (insert a (Subgroup.closure A : Set G)) = Subgroup.closure (insert a A) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (rfl | hg)
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Subgroup.closure_mono (Set.subset_insert _ _) hg
  · exact Subgroup.closure_mono (Set.insert_subset_insert Subgroup.subset_closure)

theorem closure_le_normalizer_of_conj {G : Type*} [Group G] (S : Set G) (K : Subgroup G)
    (h : ∀ s ∈ S, ∀ k ∈ K, s * k * s⁻¹ ∈ K ∧ s⁻¹ * k * s ∈ K) :
    Subgroup.closure S ≤ Subgroup.normalizer (K : Set G) := by
  refine (Subgroup.closure_le _).2 fun s hs => ?_
  rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
  intro k
  refine ⟨fun hk => (h s hs k hk).1, fun hk => ?_⟩
  have := (h s hs _ hk).2
  have e : s⁻¹ * (s * k * s⁻¹) * s = k := by group
  rwa [e] at this

theorem closure_pair_comm {G : Type*} [Group G] {X Y : G} (hXY : X * Y = Y * X) :
    ∀ g ∈ Subgroup.closure ({X, Y} : Set G), ∀ h ∈ Subgroup.closure ({X, Y} : Set G),
      g * h = h * g := by
  have hpair : ({X, Y} : Set G).Pairwise Commute := by
    intro p hp q hq _
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact Commute.refl _
    · exact hXY
    · exact hXY.symm
    · exact Commute.refl _
  intro g hg h hh
  exact Set.centralizer_centralizer_comm_of_comm hpair _
    (Subgroup.closure_le_centralizer_centralizer _ hg) _
    (Subgroup.closure_le_centralizer_centralizer _ hh)

theorem closure_pair_eq_top {G : Type*} [Group G] (H : Subgroup G) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) (hH : H = Subgroup.closure {a, b}) :
    Subgroup.closure ({(⟨a, ha⟩ : ↥H), ⟨b, hb⟩} : Set ↥H) = ⊤ := by
  have h1 : Subgroup.map H.subtype (Subgroup.closure ({(⟨a, ha⟩ : ↥H), ⟨b, hb⟩} : Set ↥H)) = H := by
    rw [MonoidHom.map_closure, Set.image_pair]
    exact hH.symm
  have h2 : Subgroup.map H.subtype ⊤ = H := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact Subgroup.map_injective H.subtype_injective (h1.trans h2.symm)

theorem closure_pair_le {G : Type*} [Group G] {H : Subgroup G} {g₀ g₁ : G} (h₀ : g₀ ∈ H)
    (h₁ : g₁ ∈ H) : Subgroup.closure {g₀, g₁} ≤ H := by
  rw [Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | rfl
  · exact h₀
  · exact h₁

theorem closure_pair_top {M : Type*} [Group M] {K : Subgroup M} {x y : M}
    (hK : K = Subgroup.closure {x, y}) (hx : x ∈ K) (hy : y ∈ K) :
    Subgroup.closure ({⟨x, hx⟩, ⟨y, hy⟩} : Set K) = ⊤ := by
  subst hK
  refine Eq.trans ?_ (Subgroup.closure_closure_coe_preimage (k := {x, y}))
  congr 1
  ext ⟨g, hg⟩
  simp [Subtype.ext_iff]

theorem coe_closure_pair {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) :
    ((Subgroup.closure {a, b} : Subgroup G) : Set G) = {1, a, b, a * b} := by
  have h1 : a * (a * b) = b := by rw [← mul_assoc, ha, one_mul]
  have h2 : a * b * a = b := by rw [mul_assoc, ← hab, ← mul_assoc, ha, one_mul]
  have h3 : b * (a * b) = a := by rw [← mul_assoc, ← hab, mul_assoc, hb, mul_one]
  have h4 : a * b * b = a := by rw [mul_assoc, hb, mul_one]
  have h5 : a * b * (a * b) = 1 := by rw [← mul_assoc, h2, hb]
  have h6 : b * a = a * b := hab.symm
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  let K : Subgroup G :=
    { carrier := {1, a, b, a * b}
      one_mem' := Set.mem_insert _ _
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          simp only [one_mul, mul_one, ha, hb, h1, h2, h3, h4, h5, h6, true_or, or_true]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp only [inv_one, ia, ib, mul_inv_rev, h6, true_or, or_true] }
  have hK : Subgroup.closure {a, b} = K := by
    refine Subgroup.closure_eq_of_le K ?_ ?_
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · intro x hx
      change x ∈ ({1, a, b, a * b} : Set G) at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact Subgroup.subset_closure (Set.mem_insert _ _)
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      · exact mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  rw [hK]
  rfl

theorem conj_mem_closure_of {G : Type*} [Group G] {A : Set G} {a : G}
    (hA : ∀ s ∈ A, a * s * a⁻¹ ∈ Subgroup.closure A) {h : G} (hh : h ∈ Subgroup.closure A) :
    a * h * a⁻¹ ∈ Subgroup.closure A := by
  induction hh using Subgroup.closure_induction with
  | mem s hs => exact hA s hs
  | one => simp
  | mul x y _ _ hx hy =>
    have := Subgroup.mul_mem _ hx hy
    rwa [show a * x * a⁻¹ * (a * y * a⁻¹) = a * (x * y) * a⁻¹ by group] at this
  | inv x _ hx =>
    have := Subgroup.inv_mem _ hx
    rwa [show (a * x * a⁻¹)⁻¹ = a * x⁻¹ * a⁻¹ by group] at this

open scoped commutatorElement in
open Subgroup in
theorem conj_mem_closure_of_gen {Y : Type*} [Group Y] {S : Set Y} {g : Y}
    (hS : ∀ s ∈ S, g * s * g⁻¹ ∈ S) {x : Y} (hx : x ∈ closure S) : g * x * g⁻¹ ∈ closure S := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact subset_closure (hS x hx)
  | one => simp
  | mul x y _ _ hx hy =>
    have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [this]
    exact mul_mem hx hy
  | inv x _ hx =>
    have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [this]
    exact inv_mem hx

theorem conj_mem_of_forall_mem {G : Type*} [Group G] {s : Set G} {K : Subgroup G} (u : G)
    (hs : ∀ x ∈ s, u * x * u⁻¹ ∈ K) {d : G} (hd : d ∈ Subgroup.closure s) : u * d * u⁻¹ ∈ K :=
  (Subgroup.closure_le (K.comap (MulAut.conj u).toMonoidHom)).2 hs hd

theorem conj_stable_of_gens {G : Type*} [Group G] (gens : List G) (τ : G)
    (h : ∀ g ∈ gens, τ * g * τ⁻¹ ∈ Subgroup.closure {g | g ∈ gens}) :
    ∀ y ∈ Subgroup.closure {g | g ∈ gens}, τ * y * τ⁻¹ ∈ Subgroup.closure {g | g ∈ gens} := by
  have : Subgroup.closure {g | g ∈ gens} ≤
      (Subgroup.closure {g | g ∈ gens}).comap (MulAut.conj τ).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro g hg
    exact h g hg
  exact fun y hy => this hy

open Subgroup in
theorem eq_of_mem_closure_pair {G : Type*} [Group G] {a b x : G} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) (hx : x ∈ closure ({a, b} : Set G)) :
    x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  have ha' : ∀ y : G, a * (a * y) = y := fun y => by rw [← mul_assoc, ha, one_mul]
  have hba' : ∀ y : G, b * (a * y) = a * (b * y) := fun y => by
    rw [← mul_assoc, ← hab, mul_assoc]
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] <;>
      simp [mul_assoc, ha, hb, ha', hba', hab.symm]
  | inv x _ hx =>
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · simp
    · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_right ha))
    · exact Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_right hb)))
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb, ← hab]

open Subgroup in
theorem eq_of_mul_eq_mul {G : Type*} [Group G] {W Y : Subgroup G} (hdisj : W ⊓ Y = ⊥)
    {w w' y y' : G} (hw : w ∈ W) (hw' : w' ∈ W) (hy : y ∈ Y) (hy' : y' ∈ Y)
    (h : w * y = w' * y') : w = w' ∧ y = y' := by
  have h1 : w'⁻¹ * w = y' * y⁻¹ := by
    calc w'⁻¹ * w = w'⁻¹ * (w * y) * y⁻¹ := by group
      _ = w'⁻¹ * (w' * y') * y⁻¹ := by rw [h]
      _ = y' * y⁻¹ := by group
  have hmem : w'⁻¹ * w ∈ W ⊓ Y :=
    ⟨W.mul_mem (W.inv_mem hw') hw, h1 ▸ Y.mul_mem hy' (Y.inv_mem hy)⟩
  rw [hdisj, mem_bot, inv_mul_eq_one] at hmem
  subst hmem
  exact ⟨rfl, mul_left_cancel h⟩

theorem exists_mulEquiv_prod {G : Type*} [Group G] {X A B : Subgroup G}
    (hAX : A ≤ X) (hBX : B ≤ X) (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hinf : A ⊓ B = ⊥)
    (hgen : ∀ x ∈ X, ∃ a ∈ A, ∃ b ∈ B, x = a * b) : Nonempty (↥X ≃* ↥A × ↥B) := by
  let φ : ↥A × ↥B →* ↥X := (Subgroup.inclusion hAX).noncommCoprod (Subgroup.inclusion hBX)
    (fun a b => Subtype.ext (hcomm a a.2 b b.2))
  have hφ : ∀ p : ↥A × ↥B, ((φ p : ↥X) : G) = (p.1 : G) * (p.2 : G) := fun p => rfl
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro p hp
    have h1 : (p.1 : G) * (p.2 : G) = 1 := by
      rw [← hφ p, hp]
      rfl
    have h2 : (p.1 : G) = (p.2 : G)⁻¹ := eq_inv_of_mul_eq_one_left h1
    have h3 : (p.1 : G) ∈ A ⊓ B := ⟨p.1.2, by rw [h2]; exact B.inv_mem p.2.2⟩
    rw [hinf] at h3
    have h4 : (p.1 : G) = 1 := Subgroup.mem_bot.mp h3
    have h5 : (p.2 : G) = 1 := by rwa [h4, one_mul] at h1
    exact Prod.ext (Subtype.ext h4) (Subtype.ext h5)
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨a, ha, b, hb, hx⟩ := hgen x x.2
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext (by rw [hφ]; exact hx.symm)⟩
  exact ⟨(MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

theorem exists_zpow_form {G : Type} [Group G] {r c a : G} (hrc : r * c = c * r)
    (ha : a ∈ Subgroup.closure ({r, c} : Set G)) : ∃ j n : ℤ, a = r ^ j * c ^ n := by
  have hcomm : Commute r c := hrc
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨1, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨0, 1, by simp⟩
  | one => exact ⟨0, 0, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨j1, n1, rfl⟩ := ihx
    obtain ⟨j2, n2, rfl⟩ := ihy
    have hc : c ^ n1 * r ^ j2 = r ^ j2 * c ^ n1 := (hcomm.symm.zpow_zpow n1 j2).eq
    refine ⟨j1 + j2, n1 + n2, ?_⟩
    calc r ^ j1 * c ^ n1 * (r ^ j2 * c ^ n2)
        = r ^ j1 * (c ^ n1 * r ^ j2) * c ^ n2 := by simp only [mul_assoc]
      _ = r ^ j1 * (r ^ j2 * c ^ n1) * c ^ n2 := by rw [hc]
      _ = r ^ (j1 + j2) * c ^ (n1 + n2) := by
        rw [zpow_add r j1 j2, zpow_add c n1 n2]
        simp only [mul_assoc]
  | inv x _ ihx =>
    obtain ⟨j, n, rfl⟩ := ihx
    refine ⟨-j, -n, ?_⟩
    have hc : c ^ (-n) * r ^ (-j) = r ^ (-j) * c ^ (-n) :=
      (hcomm.symm.zpow_zpow (-n) (-j)).eq
    rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]
    exact hc

theorem exists_zpow_mul_zpow_of_mem_closure_pair {Y : Type*} [Group Y] {y e : Y}
    (hye : y * e = e * y) {z : Y} (hz : z ∈ Subgroup.closure ({y, e} : Set Y)) :
    ∃ i j : ℤ, z = y ^ i * e ^ j := by
  have hc : Commute y e := hye
  induction hz using Subgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | one => exact ⟨0, 0, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨i, j, rfl⟩ := ha
    obtain ⟨k, l, rfl⟩ := hb
    refine ⟨i + k, j + l, ?_⟩
    rw [zpow_add, zpow_add]
    have h1 : Commute (e ^ j) (y ^ k) := (hc.symm.zpow_left j).zpow_right k
    calc y ^ i * e ^ j * (y ^ k * e ^ l) = y ^ i * (e ^ j * y ^ k) * e ^ l := by group
      _ = y ^ i * (y ^ k * e ^ j) * e ^ l := by rw [h1.eq]
      _ = y ^ i * y ^ k * (e ^ j * e ^ l) := by group
  | inv a _ ha =>
    obtain ⟨i, j, rfl⟩ := ha
    refine ⟨-i, -j, ?_⟩
    have h1 : Commute (y ^ i) (e ^ j) := (hc.zpow_left i).zpow_right j
    rw [mul_inv_rev, zpow_neg, zpow_neg, h1.inv_inv.eq]

theorem exists_zpow_of_mem_closure_pair {X : Type*} [Group X] {u w : X} (hu : u * u = 1)
    (hw : w * w = 1) {x : X} (hx : x ∈ Subgroup.closure ({u, w} : Set X)) :
    ∃ k : ℤ, x = (u * w) ^ k ∨ x = (u * w) ^ k * u := by
  have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_left hu
  have hwinv : w⁻¹ = w := inv_eq_of_mul_eq_one_left hw
  have hconj : ∀ b : ℤ, u * (u * w) ^ b = (u * w) ^ (-b) * u := by
    intro b
    have h1 : u * (u * w) * u⁻¹ = (u * w)⁻¹ := by
      rw [huinv, mul_inv_rev, huinv, hwinv, ← mul_assoc, hu, one_mul]
    have h2 : u * (u * w) ^ b * u⁻¹ = (u * w) ^ (-b) := by
      rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, h1, inv_zpow']
    calc u * (u * w) ^ b = u * (u * w) ^ b * u⁻¹ * u := by group
      _ = (u * w) ^ (-b) * u := by rw [h2]
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ⟨0, Or.inr (by simp)⟩
    · refine ⟨-1, Or.inr ?_⟩
      rw [zpow_neg_one, mul_inv_rev, huinv, hwinv, mul_assoc, hu, mul_one]
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, ha | ha⟩ := hy <;> obtain ⟨b, hb | hb⟩ := hz <;> subst ha <;> subst hb
    · exact ⟨a + b, Or.inl (zpow_add _ _ _).symm⟩
    · exact ⟨a + b, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · refine ⟨a - b, Or.inr ?_⟩
      rw [mul_assoc, hconj, ← mul_assoc, ← zpow_add, sub_eq_add_neg]
    · refine ⟨a - b, Or.inl ?_⟩
      rw [mul_assoc, ← mul_assoc u, hconj, mul_assoc, hu, mul_one, ← zpow_add, sub_eq_add_neg]
  | inv y _ hy =>
    obtain ⟨a, ha | ha⟩ := hy <;> subst ha
    · exact ⟨-a, Or.inl (zpow_neg _ _).symm⟩
    · refine ⟨a, Or.inr ?_⟩
      rw [mul_inv_rev, huinv, ← zpow_neg, hconj, neg_neg]

open Subgroup in
theorem f14fg_comm_closure {Γ : Type} [Group Γ] {s : Set Γ} {x : Γ}
    (h : ∀ g ∈ s, x * g = g * x) : ∀ y ∈ closure s, x * y = y * x := by
  intro y hy
  have hle : closure s ≤ centralizer ({x} : Set Γ) := by
    rw [closure_le]
    intro g hg
    rw [SetLike.mem_coe, mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact h g hg
  have := hle hy
  rw [mem_centralizer_iff] at this
  exact this x (Set.mem_singleton x)

theorem fh7_closure_conj {G : Type} [Group G] {S : Set G} {m : G}
    (hm : ∀ x ∈ S, m * x * m⁻¹ ∈ Subgroup.closure S) :
    ∀ w ∈ Subgroup.closure S, m * w * m⁻¹ ∈ Subgroup.closure S := by
  have hle : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj m).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    show x ∈ (Subgroup.closure S).comap (MulAut.conj m).toMonoidHom
    rw [Subgroup.mem_comap]
    exact hm x hx
  intro w hw
  exact Subgroup.mem_comap.mp (hle hw)

theorem le_closure_of_map_le_j {G H : Type*} [Group G] [Group H] (φ : G →* H) (hφ : Function.Injective φ)
    {X : Subgroup G} {P : Subgroup H} {T : Set G} {W : Set H}
    (hXP : ∀ x ∈ X, φ x ∈ P) (hP : P ≤ Subgroup.closure W) (hW : W ⊆ φ '' T) :
    X ≤ Subgroup.closure T := by
  intro x hx
  have h1 : φ x ∈ (Subgroup.closure T).map φ := by
    rw [MonoidHom.map_closure]
    exact Subgroup.closure_mono hW (hP (hXP x hx))
  obtain ⟨x', hx', hxx'⟩ := h1
  rw [← hφ hxx']
  exact hx'

theorem le_normalizer_inf_normal {X : Type*} [Group X] (R K : Subgroup X) [K.Normal] :
    R ≤ Subgroup.normalizer ((R ⊓ K : Subgroup X) : Set X) := by
  intro r hr
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨hhR, hhK⟩
    exact ⟨R.mul_mem (R.mul_mem hr hhR) (R.inv_mem hr), ‹K.Normal›.conj_mem _ hhK _⟩
  · rintro ⟨hhR, hhK⟩
    have hh : h = r⁻¹ * (r * h * r⁻¹) * r := by group
    rw [hh]
    refine ⟨R.mul_mem (R.mul_mem (R.inv_mem hr) hhR) hr, ?_⟩
    have := ‹K.Normal›.conj_mem _ hhK r⁻¹
    rwa [inv_inv] at this

theorem le_normalizer_inf_of_le {Γ : Type*} [Group Γ] {N A B : Subgroup Γ}
    (hA : N ≤ Subgroup.normalizer (A : Set Γ)) (hB : N ≤ Subgroup.normalizer (B : Set Γ)) :
    N ≤ Subgroup.normalizer ((A ⊓ B : Subgroup Γ) : Set Γ) :=
  fun _ hn => Subgroup.inf_normalizer_le_normalizer_inf ⟨hA hn, hB hn⟩

theorem ln_closure_normal {G : Type*} [Group G] (S : Set G)
    (hS : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) : (Subgroup.closure S).Normal := by
  refine ⟨fun n hn g => ?_⟩
  induction hn using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure (hS g x hx)
  | one => simp
  | mul x y _ _ hx hy =>
    have e : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [e]
    exact mul_mem hx hy
  | inv x _ hx =>
    have e : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [e]
    exact inv_mem hx

theorem m42_mem_closure_inv_pair {G : Type} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) :
    ∀ g ∈ Subgroup.closure ({a, b} : Set G), g = 1 ∨ g = a ∨ g = b ∨ g = a * b := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hba : b * a = a * b := hab.symm
  have e1 : a * (a * b) = b := by rw [← mul_assoc, ha, one_mul]
  have e2 : b * (a * b) = a := by rw [← hba, ← mul_assoc, hb, one_mul]
  have e3 : a * b * a = b := by rw [mul_assoc, hba, ← mul_assoc, ha, one_mul]
  have e4 : a * b * b = a := by rw [mul_assoc, hb, mul_one]
  have e5 : a * b * (a * b) = 1 := by rw [← mul_assoc, e3, hb]
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact Or.inr (Or.inl rfl)
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Or.inr (Or.inr (Or.inl rfl))
  | one => exact Or.inl rfl
  | mul y z _ _ ihy ihz =>
    rcases ihy with h | h | h | h <;> rcases ihz with h' | h' | h' | h' <;>
      simp [h, h', ha, hb, hba, e1, e2, e3, e4, e5]
  | inv y _ ihy =>
    rcases ihy with h | h | h | h <;> simp [h, ha', hb', hba]

theorem mem_closure_klein_iff {K : Type*} [Group K] {p q : K} (hp : p * p = 1) (hq : q * q = 1)
    (hpq : p * q = q * p) (x : K) :
    x ∈ Subgroup.closure ({p, q} : Set K) ↔ x = 1 ∨ x = p ∨ x = q ∨ x = p * q := by
  have e1 : p * (p * q) = q := by rw [← mul_assoc, hp, one_mul]
  have e2 : q * (p * q) = p := by rw [← mul_assoc, ← hpq, mul_assoc, hq, mul_one]
  have e4 : p * q * p = q := by rw [mul_assoc, ← hpq, ← mul_assoc, hp, one_mul]
  have e5 : p * q * q = p := by rw [mul_assoc, hq, mul_one]
  have e6 : p * q * (p * q) = 1 := by rw [mul_assoc, e2, hp]
  constructor
  · intro hx
    let S : Subgroup K :=
      { carrier := {y | y = 1 ∨ y = p ∨ y = q ∨ y = p * q}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
            simp [hp, hq, e1, e2, e4, e5, e6, hpq.symm]
        inv_mem' := by
          rintro a (rfl | rfl | rfl | rfl)
          · simp
          · simp [inv_eq_of_mul_eq_one_right hp]
          · simp [inv_eq_of_mul_eq_one_right hq]
          · simp [mul_inv_rev, inv_eq_of_mul_eq_one_right hp, inv_eq_of_mul_eq_one_right hq,
              hpq.symm] }
    have hle : Subgroup.closure ({p, q} : Set K) ≤ S := by
      refine (Subgroup.closure_le S).2 ?_
      rintro y (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    exact hle hx
  · have hpm : p ∈ Subgroup.closure ({p, q} : Set K) := Subgroup.subset_closure (by simp)
    have hqm : q ∈ Subgroup.closure ({p, q} : Set K) := Subgroup.subset_closure (by simp)
    rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact hpm
    · exact hqm
    · exact mul_mem hpm hqm

open Subgroup in
theorem mem_closure_pair_of_invol {G : Type*} [Group G] {a b x : G} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) :
    x ∈ closure ({a, b} : Set G) ↔ x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  have ha' : ∀ y, a * (a * y) = y := fun y => by rw [← mul_assoc, ha, one_mul]
  have hba : ∀ y, b * (a * y) = a * (b * y) := fun y => by rw [← mul_assoc, ← hab, mul_assoc]
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  constructor
  · intro hx
    induction hx using closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | one => exact Or.inl rfl
    | mul x y _ _ hx hy =>
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [mul_assoc, ha, hb, ha', hba, hab.symm, mul_one, one_mul, true_or, or_true]
    | inv x _ hx =>
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp only [inv_one, hai, hbi, mul_inv_rev, hab.symm, true_or, or_true]
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · exact mul_mem (subset_closure (by simp)) (subset_closure (by simp))

theorem mem_closure_pair_pow {G : Type*} [Group G] {a b : G} (hab : a * b = b * a)
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) {x : G} (hx : x ∈ Subgroup.closure {a, b}) :
    ∃ i j : ℕ, x = a ^ i * b ^ j := by
  have hc : Commute a b := hab
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | one => exact ⟨0, 0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, j, rfl⟩ := hx
    obtain ⟨i', j', rfl⟩ := hy
    refine ⟨i + i', j + j', ?_⟩
    have : b ^ j * a ^ i' = a ^ i' * b ^ j := (hc.symm.pow_pow j i').eq
    calc a ^ i * b ^ j * (a ^ i' * b ^ j') = a ^ i * (b ^ j * a ^ i') * b ^ j' := by group
      _ = a ^ i * (a ^ i' * b ^ j) * b ^ j' := by rw [this]
      _ = a ^ (i + i') * b ^ (j + j') := by rw [pow_add, pow_add]; group
  | inv x _ hx =>
    obtain ⟨i, j, rfl⟩ := hx
    refine ⟨2 * i, 2 * j, ?_⟩
    have h1 : a ^ i * a ^ (2 * i) = 1 := by
      rw [← pow_add, show i + 2 * i = 3 * i by ring, pow_mul, ha, one_pow]
    have h2 : b ^ j * b ^ (2 * j) = 1 := by
      rw [← pow_add, show j + 2 * j = 3 * j by ring, pow_mul, hb, one_pow]
    have hcom : b ^ j * a ^ (2 * i) = a ^ (2 * i) * b ^ j := (hc.symm.pow_pow j (2 * i)).eq
    rw [inv_eq_iff_mul_eq_one]
    calc a ^ i * b ^ j * (a ^ (2 * i) * b ^ (2 * j))
        = a ^ i * (b ^ j * a ^ (2 * i)) * b ^ (2 * j) := by group
      _ = a ^ i * (a ^ (2 * i) * b ^ j) * b ^ (2 * j) := by rw [hcom]
      _ = (a ^ i * a ^ (2 * i)) * (b ^ j * b ^ (2 * j)) := by group
      _ = 1 := by rw [h1, h2, one_mul]

theorem mem_closure_symm {A A' : Type*} [AddCommGroup A] [AddCommGroup A'] (f : A ≃+ A')
    {S : Set A} {S' : Set A'} (hS : ∀ b ∈ S', f.symm b ∈ S) {b : A'}
    (hb : b ∈ AddSubgroup.closure S') : f.symm b ∈ AddSubgroup.closure S := by
  induction hb using AddSubgroup.closure_induction with
  | mem b hb => exact AddSubgroup.subset_closure (hS b hb)
  | zero => rw [map_zero]; exact zero_mem _
  | add b c _ _ hb hc => rw [map_add]; exact add_mem hb hc
  | neg b _ hb => rw [map_neg]; exact neg_mem hb

open Subgroup in
theorem mem_four_iff {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) {x : G} :
    x ∈ closure ({a, b} : Set G) ↔ x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  have ha' : ∀ y, a * (a * y) = y := fun y => by rw [← mul_assoc, ha, one_mul]
  have hba : ∀ y, b * (a * y) = a * (b * y) := fun y => by rw [← mul_assoc, ← hab, mul_assoc]
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  constructor
  · intro hx
    induction hx using closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | one => exact Or.inl rfl
    | mul x y _ _ hx hy =>
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [mul_assoc, ha, hb, ha', hba, hab.symm, mul_one, one_mul, true_or, or_true]
    | inv x _ hx =>
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp only [inv_one, hai, hbi, mul_inv_rev, hab.symm, true_or, or_true]
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · exact mul_mem (subset_closure (by simp)) (subset_closure (by simp))

theorem mem_inf_conj_iff {G : Type} [Group G] {T K : Subgroup G} {t : G} (ht : t ∈ T)
    (htK : t ∈ Subgroup.normalizer (K : Set G)) (a : G) :
    a ∈ T ⊓ K ↔ t * a * t⁻¹ ∈ T ⊓ K := by
  rw [Subgroup.mem_inf, Subgroup.mem_inf]
  constructor
  · rintro ⟨haT, haK⟩
    exact ⟨T.mul_mem (T.mul_mem ht haT) (T.inv_mem ht), (Subgroup.mem_normalizer_iff.mp htK a).mp haK⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (Subgroup.mem_normalizer_iff.mp htK a).mpr h2⟩
    have e : a = t⁻¹ * (t * a * t⁻¹) * t := by group
    rw [e]
    exact T.mul_mem (T.mul_mem (T.inv_mem ht) h1) ht

theorem mem_normalizer_closure_of_involution {G : Type*} [Group G] {S : Set G} {t : G}
    (ht : t * t = 1) (hS : ∀ s ∈ S, t * s * t⁻¹ ∈ Subgroup.closure S) :
    t ∈ Subgroup.normalizer ((Subgroup.closure S : Subgroup G) : Set G) := by
  have hmap : (Subgroup.closure S).map (MulAut.conj t).toMonoidHom ≤ Subgroup.closure S := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨s, hs, rfl⟩
    exact hS s hs
  have key : ∀ x ∈ Subgroup.closure S, t * x * t⁻¹ ∈ Subgroup.closure S := fun x hx =>
    hmap (Subgroup.mem_map.2 ⟨x, hx, by simp [MulAut.conj_apply]⟩)
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key x, fun hx => ?_⟩
  have h2 := key _ hx
  rw [htinv, show t * (t * x * t) * t = (t * t) * x * (t * t) by group, ht, one_mul,
    mul_one] at h2
  exact h2

open scoped commutatorElement in
open Subgroup in
theorem mem_normalizer_inf_of_normal {G : Type*} [Group G] {X C : Subgroup G} [hC : C.Normal] {g : G}
    (hg : g ∈ normalizer (X : Set G)) : g ∈ normalizer ((X ⊓ C : Subgroup G) : Set G) := by
  have key : ∀ g : G, g ∈ normalizer (X : Set G) → ∀ t ∈ X ⊓ C, g * t * g⁻¹ ∈ X ⊓ C := fun g hg t ht =>
    ⟨(Subgroup.mem_normalizer_iff.mp hg t).mp ht.1, hC.conj_mem t ht.2 g⟩
  rw [Subgroup.mem_normalizer_iff]
  intro t
  refine ⟨key g hg t, fun ht => ?_⟩
  have := key g⁻¹ ((normalizer (X : Set G)).inv_mem hg) _ ht
  simpa [mul_assoc] using this

open scoped commutatorElement in
open Subgroup in
theorem mul_comm_of_mem_closure {Γ : Type*} [Group Γ] {s : Set Γ} {a : Γ}
    (h : ∀ g ∈ s, g * a = a * g) {x : Γ} (hx : x ∈ closure s) : x * a = a * x := by
  have hle : closure s ≤ centralizer ({a} : Set Γ) := by
    rw [closure_le]
    intro y hy
    exact mem_centralizer_singleton_iff.2 (h y hy)
  exact mem_centralizer_singleton_iff.1 (hle hx)

open Subgroup in
theorem mul_comm_of_mem_closure_pair {G : Type*} [Group G] {a b x y : G} (hab : a * b = b * a)
    (hx : x ∈ closure {a, b}) (hy : y ∈ closure {a, b}) : x * y = y * x := by
  have h1 : closure ({a, b} : Set G) ≤ centralizer ({a, b} : Set G) := by
    rw [closure_le]
    rintro g (rfl | rfl) <;> rw [SetLike.mem_coe, mem_centralizer_iff] <;>
      rintro h (rfl | rfl)
    · rfl
    · exact hab.symm
    · exact hab
    · rfl
  have h2 : closure ({a, b} : Set G) ≤ centralizer ({x} : Set G) := by
    rw [closure_le]
    intro g hg
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (h1 hx) g hg)
  exact (mem_centralizer_singleton_iff.mp (h2 hy)).symm

theorem mul_injective_of_inf_eq_bot {P : Type*} [Group P] {S Z : Subgroup P} (h : S ⊓ Z = ⊥) :
    Function.Injective (fun p : ↥S × ↥Z => (p.1 : P) * (p.2 : P)) := by
  rintro ⟨s₁, w₁⟩ ⟨s₂, w₂⟩ hsw
  simp only at hsw
  have h1 : (s₂ : P)⁻¹ * s₁ = w₂ * (w₁ : P)⁻¹ := by
    calc (s₂ : P)⁻¹ * s₁ = (s₂ : P)⁻¹ * (s₁ * w₁) * (w₁ : P)⁻¹ := by group
      _ = (s₂ : P)⁻¹ * (s₂ * w₂) * (w₁ : P)⁻¹ := by rw [hsw]
      _ = w₂ * (w₁ : P)⁻¹ := by group
  have hmem : (s₂ : P)⁻¹ * s₁ ∈ S ⊓ Z :=
    ⟨S.mul_mem (S.inv_mem s₂.2) s₁.2, h1 ▸ Z.mul_mem w₂.2 (Z.inv_mem w₁.2)⟩
  rw [h, Subgroup.mem_bot] at hmem
  have hs : (s₁ : P) = s₂ := by
    calc (s₁ : P) = s₂ * ((s₂ : P)⁻¹ * s₁) := by group
      _ = s₂ := by rw [hmem, mul_one]
  have hw : (w₁ : P) = w₂ := by
    rw [hs] at hsw
    exact mul_left_cancel hsw
  exact Prod.ext (Subtype.ext hs) (Subtype.ext hw)

theorem mul_self_eq_one_of_mem_closure_pair {G : Type} [Group G] {a b : G} (ha : a * a = 1)
    (hb : b * b = 1) (hab : a * b = b * a) :
    ∀ g ∈ Subgroup.closure ({a, b} : Set G), g * g = 1 := by
  set A := Subgroup.closure ({a, b} : Set G) with hA
  have h1 : ∀ c : G, c * a = a * c → c * b = b * c → ∀ g ∈ A, g * c = c * g := by
    intro c hca hcb g hg
    have : A ≤ Subgroup.centralizer ({c} : Set G) := by
      refine (Subgroup.closure_le _).mpr ?_
      intro y hy
      rcases hy with rfl | hy
      · exact Subgroup.mem_centralizer_singleton_iff.mpr hca.symm
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        exact Subgroup.mem_centralizer_singleton_iff.mpr hcb.symm
    exact Subgroup.mem_centralizer_singleton_iff.mp (this hg)
  have hcomm : ∀ g ∈ A, ∀ h ∈ A, g * h = h * g := by
    intro g hg h hh
    have hga : g * a = a * g := h1 a rfl hab g hg
    have hgb : g * b = b * g := h1 b hab.symm rfl g hg
    exact (h1 g hga hgb h hh).symm
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ha
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hb
  | one => simp
  | mul y z hy hz ihy ihz =>
    have hyz : y * z = z * y := hcomm y hy z hz
    calc y * z * (y * z) = y * (z * y) * z := by group
      _ = y * (y * z) * z := by rw [← hyz]
      _ = (y * y) * (z * z) := by group
      _ = 1 := by rw [ihy, ihz, one_mul]
  | inv y hy ihy =>
    rw [← mul_inv_rev, ihy, inv_one]

theorem ne_bot_of_not_isCyclic {G : Type*} [Group G] {P : Subgroup G} (hnc : ¬ IsCyclic P) :
    P ≠ ⊥ := by
  rintro rfl
  exact hnc Bot.isCyclic

theorem normal_closure_of_conj {H : Type*} [Group H] {S : Set H}
    (hS : ∀ x ∈ S, ∀ g : H, g * x * g⁻¹ ∈ S) : (Subgroup.closure S).Normal where
  conj_mem n hn g := by
    induction hn using Subgroup.closure_induction with
    | mem x hx => exact Subgroup.subset_closure (hS x hx g)
    | one => simp
    | mul x y _ _ hx hy =>
      have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [this]
      exact Subgroup.mul_mem _ hx hy
    | inv x _ hx =>
      have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [this]
      exact Subgroup.inv_mem _ hx

theorem pair_comm_of_closure {G : Type*} [Group G] (a b : G) (h : a * b = b * a) :
    ∀ x ∈ Subgroup.closure ({a, b} : Set G), ∀ y ∈ Subgroup.closure ({a, b} : Set G),
      x * y = y * x := by
  have hcomm : ∀ x ∈ ({a, b} : Set G), x ∈ Subgroup.centralizer ({a, b} : Set G) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | exact h | exact h.symm
  intro x hx y hy
  have h1 : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.centralizer ({a, b} : Set G) :=
    (Subgroup.closure_le _).2 hcomm
  have h2 := h1 hx
  rw [← Subgroup.centralizer_closure] at h2
  exact (Subgroup.mem_centralizer_iff.1 h2 y hy).symm

theorem pow_eq_one_of_closure_pair {G : Type*} [Group G] {ρ τ : G} {r : ℕ} (hρ : ρ ^ r = 1)
    (hτ : τ ^ r = 1) (hc : ρ * τ = τ * ρ) : ∀ x ∈ Subgroup.closure {ρ, τ}, x ^ r = 1 := by
  have hgen : ∀ a ∈ ({ρ, τ} : Set G), ∀ b ∈ ({ρ, τ} : Set G), a * b = b * a := by
    intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact hc
    · exact hc.symm
    · rfl
  have hpair : ({ρ, τ} : Set G).Pairwise Commute := fun a ha b hb _ => hgen a ha b hb
  have := Subgroup.isMulCommutative_closure hpair
  have hcomm : ∀ x ∈ Subgroup.closure {ρ, τ}, ∀ y ∈ Subgroup.closure {ρ, τ}, x * y = y * x :=
    fun x hx y hy => setLike_mul_comm hx hy
  intro x hx
  refine Subgroup.closure_induction (p := fun x _ => x ^ r = 1) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with rfl | rfl
    · exact hρ
    · exact hτ
  · exact one_pow r
  · intro x y hx hy hxr hyr
    rw [Commute.mul_pow (show Commute x y from hcomm x hx y hy), hxr, hyr, mul_one]
  · intro x hx hxr
    rw [inv_pow, hxr, inv_one]

theorem pow_three_of_mem_closure_pair {M : Type*} [Group M] {a b : M} (hab : a * b = b * a)
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) {g : M} (hg : g ∈ Subgroup.closure ({a, b} : Set M)) :
    g ^ 3 = 1 := by
  have hpair : ({a, b} : Set M).Pairwise Commute := by
    rintro u (rfl | rfl) v (rfl | rfl) -
    · exact Commute.refl _
    · exact hab
    · exact hab.symm
    · exact Commute.refl _
  have hcomm := Subgroup.isMulCommutative_closure hpair
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl | rfl
    · exact ha
    · exact hb
  | one => exact one_pow 3
  | mul u v hu hv hu3 hv3 =>
    have huv : Commute u v := congrArg Subtype.val (hcomm.is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩)
    rw [huv.mul_pow, hu3, hv3, one_mul]
  | inv u hu hu3 => rw [inv_pow, hu3, inv_one]

section

open Equiv
variable {H : Type} [Group H] [Finite H] {b : H} {t : H}

omit [Finite H] in
theorem t_mem_Y (b t : H) : t ∈ Subgroup.closure ({b, t} : Set H) :=
  Subgroup.subset_closure (by simp)

end

section

open Finset
variable {G : Type*} [Group G]

theorem mem_normalizer_inf_normalizer {K V : Subgroup G} {a : G}
    (haK : a ∈ Subgroup.normalizer (K : Set G)) (haV : a ∈ Subgroup.normalizer (V : Set G)) :
    a ∈ Subgroup.normalizer ((K ⊓ Subgroup.normalizer (V : Set G) : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨hxK, hxV⟩
    refine ⟨(Subgroup.mem_normalizer_iff.mp haK x).1 hxK, ?_⟩
    exact (Subgroup.normalizer (V : Set G)).mul_mem
      ((Subgroup.normalizer (V : Set G)).mul_mem haV hxV)
      ((Subgroup.normalizer (V : Set G)).inv_mem haV)
  · rintro ⟨h1, h2⟩
    refine ⟨(Subgroup.mem_normalizer_iff.mp haK x).2 h1, ?_⟩
    have := (Subgroup.normalizer (V : Set G)).mul_mem
      ((Subgroup.normalizer (V : Set G)).mul_mem ((Subgroup.normalizer (V : Set G)).inv_mem haV)
        h2) haV
    simpa [mul_assoc] using this

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem i183_mem_normalizer_inf {g : G} {K L : Subgroup G} (hK : g ∈ normalizer (K : Set G))
    (hL : g ∈ normalizer (L : Set G)) : g ∈ normalizer ((K ⊓ L : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff] at hK hL ⊢
  intro x
  rw [Subgroup.mem_inf, Subgroup.mem_inf, hK x, hL x]

theorem mem_normalizer_closure_of {s : Set G} {g : G} (h1 : ∀ y ∈ s, g * y * g⁻¹ ∈ s)
    (h2 : ∀ y ∈ s, g⁻¹ * y * g ∈ s) : g ∈ normalizer (closure s : Set G) := by
  have key : ∀ c : G, (∀ y ∈ s, c * y * c⁻¹ ∈ s) → ∀ y ∈ closure s, c * y * c⁻¹ ∈ closure s := by
    intro c hc y hy
    have hle : closure s ≤ (closure s).comap (MulAut.conj c).toMonoidHom := by
      rw [closure_le]
      intro t ht
      exact subset_closure (hc t ht)
    simpa using hle hy
  rw [mem_normalizer_iff]
  intro y
  refine ⟨key g h1 y, fun hy => ?_⟩
  have h := key g⁻¹ (by simpa using h2) _ hy
  simpa [mul_assoc] using h

theorem mem_normalizer_closure_pair_of_conj_mem {a b x : G}
    (hxa : x * a * x⁻¹ ∈ closure ({a, b} : Set G)) (hxb : x * b * x⁻¹ ∈ closure ({a, b} : Set G))
    (hxa' : x⁻¹ * a * x ∈ closure ({a, b} : Set G))
    (hxb' : x⁻¹ * b * x ∈ closure ({a, b} : Set G)) :
    x ∈ normalizer (closure ({a, b} : Set G) : Set G) := by
  have key : ∀ y : G, y * a * y⁻¹ ∈ closure ({a, b} : Set G) →
      y * b * y⁻¹ ∈ closure ({a, b} : Set G) →
      ∀ v ∈ closure ({a, b} : Set G), y * v * y⁻¹ ∈ closure ({a, b} : Set G) := by
    intro y hya hyb v hv
    have hle : (closure ({a, b} : Set G)).map (MulAut.conj y).toMonoidHom ≤
        closure ({a, b} : Set G) := by
      rw [MonoidHom.map_closure, closure_le]
      rintro _ ⟨w, hw, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hya
      · exact hyb
    exact hle ⟨v, hv, rfl⟩
  rw [mem_normalizer_iff]
  intro v
  constructor
  · exact key x hxa hxb v
  · intro hv
    have := key x⁻¹ (by simpa using hxa') (by simpa using hxb') _ hv
    simpa [mul_assoc] using this

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem normalizer_coe_bot : normalizer ((⊥ : Subgroup G) : Set G) = ⊤ :=
  Subgroup.normalizer_eq_top_iff.2 inferInstance

end

section

open Subgroup
variable {G : Type*} [Group G] {t : G} {p : G}

theorem conj_mem_closure_pair_of_conj_mem {g : G}
    (hgt : g * t * g⁻¹ ∈ Subgroup.closure ({t, p} : Set G))
    (hgp : g * p * g⁻¹ ∈ Subgroup.closure ({t, p} : Set G)) {x : G}
    (hx : x ∈ Subgroup.closure ({t, p} : Set G)) :
    g * x * g⁻¹ ∈ Subgroup.closure ({t, p} : Set G) := by
  have hle : Subgroup.closure ({t, p} : Set G) ≤
      (Subgroup.closure ({t, p} : Set G)).comap (MulAut.conj g).toMonoidHom := by
    rw [closure_le]
    rintro y (rfl | rfl)
    · simpa [MulAut.conj_apply] using hgt
    · simpa [MulAut.conj_apply] using hgp
  simpa [MulAut.conj_apply] using hle hx

end

section

open Subgroup
variable {G : Type} [Group G]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

end

section

open Subgroup
variable {H : Type} [Group H] [Finite H]

end

section

open Subgroup
variable {M : Type*} [Group M]

theorem exists_pow_mul_pow_of_mem_closure_pair_of_pow_three {x y : M} (hxy : Commute x y) (hx : x ^ 3 = 1) (hy : y ^ 3 = 1)
    {s : M} (hs : s ∈ closure ({x, y} : Set M)) :
    ∃ a b : ℕ, a < 3 ∧ b < 3 ∧ s = x ^ a * y ^ b := by
  have hx' : x⁻¹ = x ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hx)
  have hy' : y⁻¹ = y ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hy)
  have red : ∀ a b : ℕ, ∃ a' b' : ℕ, a' < 3 ∧ b' < 3 ∧ x ^ a * y ^ b = x ^ a' * y ^ b' := by
    intro a b
    exact ⟨a % 3, b % 3, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), by
      rw [pow_eq_pow_mod a hx, pow_eq_pow_mod b hy]⟩
  induction hs using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact ⟨1, 0, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, by norm_num, by norm_num, by simp⟩
  | one => exact ⟨0, 0, by norm_num, by norm_num, by simp⟩
  | mul z w hz hw ihz ihw =>
    obtain ⟨a, b, -, -, rfl⟩ := ihz
    obtain ⟨c, d, -, -, rfl⟩ := ihw
    have : x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ (a + c) * y ^ (b + d) := by
      calc x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ a * (y ^ b * x ^ c) * y ^ d := by
            simp only [mul_assoc]
        _ = x ^ a * (x ^ c * y ^ b) * y ^ d := by rw [(hxy.symm.pow_pow b c).eq]
        _ = x ^ (a + c) * y ^ (b + d) := by rw [pow_add, pow_add]; simp only [mul_assoc]
    rw [this]
    exact red _ _
  | inv z hz ih =>
    obtain ⟨a, b, -, -, rfl⟩ := ih
    have : (x ^ a * y ^ b)⁻¹ = x ^ (2 * a) * y ^ (2 * b) := by
      rw [mul_inv_rev, ← inv_pow, ← inv_pow, hx', hy', ← pow_mul, ← pow_mul]
      exact (hxy.symm.pow_pow (2 * b) (2 * a)).eq
    rw [this]
    exact red _ _

end

section

open Subgroup
variable {X : Type*} [Group X]

theorem gmi_mem_normalizer_inf {S N : Subgroup X} {a : X} (haS : a ∈ S)
    (haN : a ∈ normalizer (N : Set X)) : a ∈ normalizer ((S ⊓ N : Subgroup X) : Set X) := by
  rw [mem_normalizer_iff] at haN ⊢
  intro n
  rw [mem_inf, mem_inf, haN n]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mul_mem (mul_mem haS h1) (inv_mem haS), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have : n = a⁻¹ * (a * n * a⁻¹) * a := by group
    rw [this]
    exact mul_mem (mul_mem (inv_mem haS) h1) haS

theorem gmi_top_le_normalizer {N : Subgroup X} (hN : N.Normal) :
    (⊤ : Subgroup X) ≤ normalizer (N : Set X) := by
  rw [normalizer_eq_top_iff.mpr hN]

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y] {t : Y} {u : Y}

omit [Finite Y] in
theorem closure_pair_inv (t u : Y) : closure ({t, u⁻¹} : Set Y) = closure {t, u} := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro g (rfl | rfl)
    · exact subset_closure (by simp)
    · exact inv_mem (subset_closure (by simp))
  · rintro g (rfl | rfl)
    · exact subset_closure (by simp)
    · have : g = (g⁻¹)⁻¹ := (inv_inv g).symm
      rw [this]
      exact inv_mem (subset_closure (by simp))

end

section

open Subgroup
variable {Γ : Type} [Group Γ]

theorem forall_commute_of_closure {s : Set Γ} {x : Γ} (h : ∀ g ∈ s, g * x = x * g) :
    ∀ y ∈ closure s, y * x = x * y := by
  have hle : closure s ≤ centralizer {x} := by
    rw [closure_le]
    intro g hg
    rw [SetLike.mem_coe, mem_centralizer_iff]
    rintro _ rfl
    exact (h g hg).symm
  intro y hy
  exact ((mem_centralizer_iff.1 (hle hy)) x rfl).symm

end

section

open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem fix_of_mul_fix {W₁ W₂ : Subgroup G} (h12 : W₁ ⊓ W₂ = ⊥) {x : G}
    (h1 : x ∈ Subgroup.normalizer (W₁ : Set G)) (h2 : x ∈ Subgroup.normalizer (W₂ : Set G))
    {a b : G} (ha : a ∈ W₁) (hb : b ∈ W₂) (hx : x * (a * b) * x⁻¹ = a * b) :
    x * a * x⁻¹ = a ∧ x * b * x⁻¹ = b := by
  have ha' : x * a * x⁻¹ ∈ W₁ := (Subgroup.mem_normalizer_iff.mp h1 a).mp ha
  have hb' : x * b * x⁻¹ ∈ W₂ := (Subgroup.mem_normalizer_iff.mp h2 b).mp hb
  have e : a⁻¹ * (x * a * x⁻¹) = b * (x * b * x⁻¹)⁻¹ := by
    have : (x * a * x⁻¹) * (x * b * x⁻¹) = a * b := by rw [← hx]; group
    calc a⁻¹ * (x * a * x⁻¹) = a⁻¹ * ((x * a * x⁻¹) * (x * b * x⁻¹)) * (x * b * x⁻¹)⁻¹ := by
          group
      _ = b * (x * b * x⁻¹)⁻¹ := by rw [this]; group
  have hmem : a⁻¹ * (x * a * x⁻¹) ∈ W₁ ⊓ W₂ :=
    ⟨W₁.mul_mem (W₁.inv_mem ha) ha', e ▸ W₂.mul_mem hb (W₂.inv_mem hb')⟩
  rw [h12, Subgroup.mem_bot] at hmem
  have hxa : x * a * x⁻¹ = a := by
    have := congrArg (a * ·) hmem
    simpa using this
  refine ⟨hxa, ?_⟩
  rw [hmem] at e
  exact (mul_inv_eq_one.mp e.symm).symm

end

section

open scoped IsMulCommutative commutatorElement
variable {W : Type*} [CommGroup W]

theorem decomp_eq_of_mul_eq {A Z : Subgroup W} (hAZ : A ⊓ Z = ⊥) {a a' z z' : W} (ha : a ∈ A)
    (ha' : a' ∈ A) (hz : z ∈ Z) (hz' : z' ∈ Z) (h : a * z = a' * z') : a = a' ∧ z = z' := by
  have e : a'⁻¹ * a = z' * z⁻¹ := by
    calc a'⁻¹ * a = a'⁻¹ * (a * z) * z⁻¹ := by group
      _ = a'⁻¹ * (a' * z') * z⁻¹ := by rw [h]
      _ = z' * z⁻¹ := by group
  have h1 : a'⁻¹ * a ∈ A ⊓ Z :=
    ⟨A.mul_mem (A.inv_mem ha') ha, e ▸ Z.mul_mem hz' (Z.inv_mem hz)⟩
  rw [hAZ, Subgroup.mem_bot, inv_mul_eq_one] at h1
  subst h1
  exact ⟨rfl, mul_left_cancel h⟩

end

section

open scoped Pointwise
open Subgroup
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
theorem eq_of_mul_eq_of_inf_eq_bot {A B : Subgroup Q} (hAB : A ⊓ B = ⊥) {a a' b b' : Q} (ha : a ∈ A)
    (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (h : a * b = a' * b') : a = a' ∧ b = b' := by
  have h1 : a'⁻¹ * a = b' * b⁻¹ := by
    calc a'⁻¹ * a = a'⁻¹ * (a * b) * b⁻¹ := by group
      _ = a'⁻¹ * (a' * b') * b⁻¹ := by rw [h]
      _ = b' * b⁻¹ := by group
  have h2 : a'⁻¹ * a ∈ A ⊓ B := ⟨A.mul_mem (A.inv_mem ha') ha, h1 ▸ B.mul_mem hb' (B.inv_mem hb)⟩
  rw [hAB, Subgroup.mem_bot, inv_mul_eq_one] at h2
  subst h2
  exact ⟨rfl, mul_left_cancel h⟩

end

section

open scoped Pointwise
open Subgroup
variable {X : Type} [Group X] [Finite X] {L : Subgroup X}

omit [Finite X] in
theorem le_normalizer_inf_left {S : Subgroup X} (hS : S ≤ normalizer (L : Set X)) :
    S ≤ normalizer ((S ⊓ L : Subgroup X) : Set X) := by
  intro s hs
  rw [mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    obtain ⟨hyS, hyL⟩ := mem_inf.mp hy
    exact mem_inf.mpr ⟨mul_mem (mul_mem hs hyS) (inv_mem hs),
      (mem_normalizer_iff.mp (hS hs) y).mp hyL⟩
  · intro hy
    obtain ⟨hyS, hyL⟩ := mem_inf.mp hy
    refine mem_inf.mpr ⟨?_, (mem_normalizer_iff.mp (hS hs) y).mpr hyL⟩
    have := mul_mem (mul_mem (inv_mem hs) hyS) hs
    rwa [show s⁻¹ * (s * y * s⁻¹) * s = y by group] at this

end

section

open scoped Pointwise
variable {G : Type*} [Group G] [Finite G] {b₁ : G} {b₂ : G} {b₃ : G}

omit [Finite G] in
theorem mem_closure_cab201_a : b₂ ∈ Subgroup.closure ({b₁, b₂, b₃} : Set G) := Subgroup.subset_closure (by simp)

omit [Finite G] in
theorem mem_closure_cab201_b : b₃ ∈ Subgroup.closure ({b₁, b₂, b₃} : Set G) := Subgroup.subset_closure (by simp)

omit [Finite G] in
theorem mem_closure_cab201_c : b₁ ∈ Subgroup.closure ({b₁, b₂, b₃} : Set G) := Subgroup.subset_closure (by simp)

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem le_normalizer_inf' {X A B : Subgroup G} (hA : X ≤ Subgroup.normalizer (A : Set G))
    (hB : X ≤ Subgroup.normalizer (B : Set G)) :
    X ≤ Subgroup.normalizer ((A ⊓ B : Subgroup G) : Set G) :=
  (le_inf hA hB).trans Subgroup.inf_normalizer_le_normalizer_inf

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem normalizer_inf_le_inf (A B : Subgroup G) :
    Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (B : Set G) ≤
      Subgroup.normalizer ((A ⊓ B : Subgroup G) : Set G) := by
  rintro x ⟨hA, hB⟩
  rw [Subgroup.mem_normalizer_iff]
  intro y
  rw [Subgroup.mem_inf, Subgroup.mem_inf, ← Subgroup.mem_normalizer_iff.mp hA,
    ← Subgroup.mem_normalizer_iff.mp hB]

omit [Finite G] in
theorem tmOver_commute_of_inf_eq_bot {A B : Subgroup G} (hAB : A ≤ Subgroup.normalizer (B : Set G))
    (hBA : B ≤ Subgroup.normalizer (A : Set G)) (h : A ⊓ B = ⊥) :
    ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
  intro a ha b hb
  have h1 : a * b * a⁻¹ * b⁻¹ ∈ A ⊓ B := by
    refine ⟨?_, ?_⟩
    · have := A.mul_mem ha ((Subgroup.mem_normalizer_iff.mp (hBA hb) a⁻¹).mp (A.inv_mem ha))
      rwa [show a * (b * a⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹ by group] at this
    · exact B.mul_mem ((Subgroup.mem_normalizer_iff.mp (hAB ha) b).mp hb) (B.inv_mem hb)
  rw [h, Subgroup.mem_bot] at h1
  calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
    _ = b * a := by rw [h1, one_mul]

end

section

open scoped Pointwise
variable {X : Type*} [Group X]

theorem commute_of_inf_eq_bot' {A B : Subgroup X} (hA : ∀ b ∈ B, ∀ a ∈ A, b * a * b⁻¹ ∈ A)
    (hB : ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ B) (h : A ⊓ B = ⊥) {a b : X} (ha : a ∈ A)
    (hb : b ∈ B) : a * b = b * a := by
  have hc : a * b * a⁻¹ * b⁻¹ ∈ A ⊓ B := by
    refine ⟨?_, B.mul_mem (hB a ha b hb) (B.inv_mem hb)⟩
    have : a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) := by group
    rw [this]
    exact A.mul_mem ha (hA b hb _ (A.inv_mem ha))
  rw [h, Subgroup.mem_bot] at hc
  calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
    _ = b * a := by rw [hc, one_mul]

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G]

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem le_normalizer_inf_of_le_normalizer {Z X : Subgroup G}
    (hZX : Z ≤ Subgroup.normalizer (X : Set G)) :
    Z ≤ Subgroup.normalizer ((Z ⊓ X : Subgroup G) : Set G) :=
  (le_inf Subgroup.le_normalizer hZX).trans Subgroup.inf_normalizer_le_normalizer_inf

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem le_normalizer_closure {N : Subgroup G} {S : Set G}
    (hS : ∀ n ∈ N, ∀ s ∈ S, n * s * n⁻¹ ∈ S) : N ≤ normalizer (closure S : Set G) := by
  have fwd : ∀ n ∈ N, ∀ y ∈ closure S, n * y * n⁻¹ ∈ closure S := by
    intro n hn y hy
    have hle : closure S ≤ (closure S).comap (MulAut.conj n).toMonoidHom :=
      (closure_le _).mpr fun s hs => by
        show (MulAut.conj n).toMonoidHom s ∈ closure S
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        exact subset_closure (hS n hn s hs)
    have := hle hy
    rw [mem_comap] at this
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using this
  intro n hn
  rw [mem_normalizer_iff]
  intro y
  refine ⟨fun hy => fwd n hn y hy, fun hy => ?_⟩
  have := fwd n⁻¹ (N.inv_mem hn) _ hy
  rwa [show n⁻¹ * (n * y * n⁻¹) * n⁻¹⁻¹ = y by group] at this

theorem normalizer_inf_le_normalizer_inf (A B : Subgroup G) :
    normalizer (A : Set G) ⊓ normalizer (B : Set G) ≤
      normalizer ((A ⊓ B : Subgroup G) : Set G) := by
  intro x hx
  rw [mem_normalizer_iff]
  intro y
  rw [mem_inf, mem_inf, mem_normalizer_iff.1 hx.1 y, mem_normalizer_iff.1 hx.2 y]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem mul_self_eq_one_of_mem_closure {k : Set G} (hcomm : k.Pairwise Commute)
    (hk : ∀ x ∈ k, x * x = 1) {x : G} (hx : x ∈ closure k) : x * x = 1 := by
  have hc := Subgroup.isMulCommutative_closure hcomm
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hk x hx
  | one => exact mul_one 1
  | mul x y hx hy ihx ihy =>
    have hxy : x * y = y * x := congrArg Subtype.val (hc.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
    calc x * y * (x * y) = x * (y * x) * y := by group
      _ = x * x * (y * y) := by rw [← hxy]; group
      _ = 1 := by rw [ihx, ihy, one_mul]
  | inv x hx ihx =>
    rw [← _root_.mul_inv_rev, ihx, inv_one]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] {z : G} {g : G}

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G}

end

section

open scoped commutatorElement
open Subgroup
variable {P : Type} [Group P] [Finite P]

omit [Finite P] in
theorem closure_comm_sq {s : Set P} (hc : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a)
    (hs : ∀ a ∈ s, a * a = 1) :
    (∀ a ∈ closure s, ∀ b ∈ closure s, a * b = b * a) ∧ (∀ a ∈ closure s, a * a = 1) := by
  have hcomm : ∀ a ∈ closure s, ∀ b ∈ closure s, a * b = b * a := by
    intro a ha b hb
    have hle : closure s ≤ centralizer s := by
      rw [Subgroup.closure_le]
      intro x hx
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro y hy
      exact (hc y hy x hx)
    have h1 : a ∈ centralizer s := hle ha
    have h2 : a ∈ centralizer (closure s : Set P) := by rwa [Subgroup.centralizer_closure]
    exact ((Subgroup.mem_centralizer_iff.1 h2) b hb).symm
  refine ⟨hcomm, ?_⟩
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx => exact hs x hx
  | one => simp
  | mul x y hx hy hx1 hy1 =>
    have hxy := hcomm x hx y hy
    calc x * y * (x * y) = x * (y * x) * y := by simp only [mul_assoc]
      _ = x * (x * y) * y := by rw [← hxy]
      _ = (x * x) * (y * y) := by simp only [mul_assoc]
      _ = 1 := by rw [hx1, hy1, one_mul]
  | inv x hx hx1 =>
    have : x⁻¹ * x⁻¹ = (x * x)⁻¹ := by group
    rw [this, hx1, inv_one]

end

section

open scoped commutatorElement
open Subgroup
variable {Q : Type*} [Group Q]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem commute_of_mem_closure_pairwise {S : Set G} (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b)
    {g h : G} (hg : g ∈ Subgroup.closure S) (hh : h ∈ Subgroup.closure S) : Commute g h := by
  have h1 : Subgroup.closure S ≤ Subgroup.centralizer S := by
    rw [Subgroup.closure_le]
    intro a ha
    exact Subgroup.mem_centralizer_iff.mpr fun b hb => (hS b hb a ha).eq
  have h2 : Subgroup.closure S ≤ Subgroup.centralizer {g} := by
    rw [Subgroup.closure_le]
    intro a ha
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_iff.mp (h1 hg) a ha)
  exact (Subgroup.mem_centralizer_singleton_iff.mp (h2 hh)).symm

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem le_normalizer_borel {A X P : Subgroup G} (hAX : A ≤ Subgroup.normalizer (X : Set G))
    (hAP : A ≤ Subgroup.normalizer (P : Set G)) :
    A ≤ Subgroup.normalizer ((X ⊓ Subgroup.normalizer (P : Set G) : Subgroup G) : Set G) :=
  fun _ ha => Subgroup.inf_normalizer_le_normalizer_inf ⟨hAX ha, Subgroup.le_normalizer (hAP ha)⟩

end

section

open scoped commutatorElement
variable {X : Type} [Group X]

theorem fzfus_mem_four {z t g : X} (hz : z * z = 1) (ht : t * t = 1) (hzt : z * t = t * z)
    (hg : g ∈ Subgroup.closure ({z, t} : Set X)) : g = 1 ∨ g = z ∨ g = t ∨ g = z * t := by
  have c : t * z = z * t := hzt.symm
  have s1 : ∀ b, z * (z * b) = b := fun b => by rw [← mul_assoc, hz, one_mul]
  have c' : ∀ b, t * (z * b) = z * (t * b) := fun b => by rw [← mul_assoc, c, mul_assoc]
  have i1 : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz
  have i2 : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  refine Subgroup.closure_induction
    (p := fun g _ => g = 1 ∨ g = z ∨ g = t ∨ g = z * t) ?_ ?_ ?_ ?_ hg
  · intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with hu | hu <;> subst hu <;> simp
  · simp
  · rintro a b - - (ha | ha | ha | ha) (hb | hb | hb | hb) <;> subst ha <;> subst hb <;>
      simp [mul_assoc, hz, ht, s1, c, c']
  · rintro a - (ha | ha | ha | ha) <;> subst ha <;> simp [i1, i2, c]

end

section

open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

theorem mul_comm_of_inf_eq_bot {S K : Subgroup Γ} (hS : S ≤ Subgroup.normalizer (K : Set Γ))
    (hK : K ≤ Subgroup.normalizer (S : Set Γ)) (h : S ⊓ K = ⊥) {s k : Γ} (hs : s ∈ S)
    (hk : k ∈ K) : s * k = k * s := by
  have h1 : s * k * s⁻¹ * k⁻¹ ∈ S ⊓ K := by
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    · have h2 := (Subgroup.mem_normalizer_iff.mp (hK hk) s⁻¹).mp (inv_mem hs)
      have h3 := mul_mem hs h2
      simpa [mul_assoc] using h3
    · have h2 := (Subgroup.mem_normalizer_iff.mp (hS hs) k).mp hk
      exact mul_mem h2 (inv_mem hk)
  rw [h, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
  exact h1

end

section

open scoped commutatorElement Matrix
variable {G : Type} [Group G]

theorem mem_closure_insert_involution {S : Set G} {c : G} (hc : c * c = 1)
    (hcS : ∀ s ∈ S, c * s = s * c) {x : G} (hx : x ∈ Subgroup.closure (insert c S)) :
    x ∈ Subgroup.closure S ∨ ∃ g ∈ Subgroup.closure S, x = g * c := by
  set F : Subgroup G := Subgroup.closure S with hF
  have hFc : F ≤ Subgroup.centralizer ({c} : Set G) := by
    rw [hF, Subgroup.closure_le]
    intro s hs
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    exact (hcS s hs).symm
  have hcF : ∀ x ∈ F, c * x = x * c := fun x hx =>
    (Subgroup.mem_centralizer_singleton_iff.mp (hFc hx)).symm
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact Or.inr ⟨1, F.one_mem, by simp⟩
    · exact Or.inl (Subgroup.subset_closure hy)
  | one => exact Or.inl F.one_mem
  | mul y w _ _ hy hw =>
    rcases hy with hy | ⟨g, hg, rfl⟩ <;> rcases hw with hw | ⟨g', hg', rfl⟩
    · exact Or.inl (F.mul_mem hy hw)
    · exact Or.inr ⟨y * g', F.mul_mem hy hg', by group⟩
    · refine Or.inr ⟨g * w, F.mul_mem hg hw, ?_⟩
      calc g * c * w = g * (c * w) := by group
        _ = g * (w * c) := by rw [hcF w hw]
        _ = g * w * c := by group
    · refine Or.inl ?_
      have e : g * c * (g' * c) = g * g' := by
        calc g * c * (g' * c) = g * (c * g') * c := by group
          _ = g * (g' * c) * c := by rw [hcF g' hg']
          _ = g * g' * (c * c) := by group
          _ = g * g' := by rw [hc]; group
      rw [e]
      exact F.mul_mem hg hg'
  | inv y _ hy =>
    rcases hy with hy | ⟨g, hg, rfl⟩
    · exact Or.inl (F.inv_mem hy)
    · refine Or.inr ⟨g⁻¹, F.inv_mem hg, ?_⟩
      have h1 : c * g⁻¹ = g⁻¹ * c := hcF g⁻¹ (F.inv_mem hg)
      calc (g * c)⁻¹ = c⁻¹ * g⁻¹ := by group
        _ = c * g⁻¹ := by rw [hcinv]
        _ = g⁻¹ * c := h1

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem mul_comm_of_mem_bot {a b : G} (h : a * b * a⁻¹ * b⁻¹ ∈ (⊥ : Subgroup G)) :
    a * b = b * a :=
  (commutatorElement_eq_one_iff_mul_comm (g₁ := a) (g₂ := b)).1 (mem_bot.1 h)

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem inf_normalizer_inf (T K : Subgroup X) : T ⊓ normalizer (K : Set X) ⊓ K = T ⊓ K := by
  rw [inf_assoc, inf_of_le_right (le_normalizer : K ≤ normalizer (K : Set X))]

end

section

open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

theorem mem_normalizer_inf_of_mem {A B : Subgroup G} {g : G}
    (hA : g ∈ Subgroup.normalizer (A : Set G)) (hB : g ∈ Subgroup.normalizer (B : Set G)) :
    g ∈ Subgroup.normalizer ((A ⊓ B : Subgroup G) : Set G) :=
  Subgroup.inf_normalizer_le_normalizer_inf ⟨hA, hB⟩

end

section

open scoped commutatorElement Pointwise
variable {H : Type} [Group H]

theorem aux_comm_of_mem_closure {t x y : H} (hx : t * x = x * t) (hy : t * y = y * t) {w : H}
    (hw : w ∈ Subgroup.closure {x, y}) : t * w = w * t := by
  have hle : Subgroup.closure ({x, y} : Set H) ≤ Subgroup.centralizer ({t} : Set H) := by
    rw [Subgroup.closure_le]
    intro z hz
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    rcases hz with rfl | hz
    · exact hx
    · rw [Set.mem_singleton_iff] at hz; subst hz; exact hy
  exact Subgroup.mem_centralizer_iff.mp (hle hw) t (Set.mem_singleton t)

end

section

variable {G : Type*} [Group G]

theorem closure_sq {S : Set G} (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hsq : ∀ x ∈ S, x * x = 1) : ∀ g ∈ Subgroup.closure S, g * g = 1 := by
  have h1 : ∀ g ∈ Subgroup.closure S, ∀ y ∈ S, g * y = y * g := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact fun y hy => hcomm x hx y hy
    | one => exact fun y _ => by rw [one_mul, mul_one]
    | mul a b _ _ iha ihb =>
      exact fun y hy => by rw [mul_assoc, ihb y hy, ← mul_assoc, iha y hy, mul_assoc]
    | inv a _ iha => exact fun y hy => (Commute.inv_left (iha y hy : Commute a y)).eq
  have h2 : ∀ g ∈ Subgroup.closure S, ∀ h ∈ Subgroup.closure S, g * h = h * g := by
    intro g hg h hh
    induction hh using Subgroup.closure_induction with
    | mem y hy => exact h1 g hg y hy
    | one => rw [one_mul, mul_one]
    | mul a b _ _ iha ihb => rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
    | inv a _ iha => exact (Commute.inv_right (iha : Commute g a)).eq
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hsq x hx
  | one => rw [one_mul]
  | mul a b ha hb iha ihb =>
    rw [show a * b * (a * b) = a * (b * a) * b by simp only [mul_assoc], ← h2 a ha b hb,
      show a * (a * b) * b = a * a * (b * b) by simp only [mul_assoc], iha, ihb, one_mul]
  | inv a _ iha => rw [← mul_inv_rev, iha, inv_one]

theorem mem_closure_pair_right (d c : G) : c ∈ Subgroup.closure ({d, c} : Set G) := Subgroup.subset_closure (by simp)

end

section

variable {G : Type*} [Group G] {x : G} {y : G} {z : G} (hxy : x * y = y * z * x)

include hxy in
theorem z_mem_closure : z ∈ Subgroup.closure ({x, y} : Set G) := by
  have hz' : z = y⁻¹ * (x * y) * x⁻¹ := by rw [hxy]; group
  rw [hz']
  have hx' : x ∈ Subgroup.closure ({x, y} : Set G) := Subgroup.subset_closure (by simp)
  have hy' : y ∈ Subgroup.closure ({x, y} : Set G) := Subgroup.subset_closure (by simp)
  exact mul_mem (mul_mem (inv_mem hy') (mul_mem hx' hy')) (inv_mem hx')

end

section

variable {G : Type} [Group G]

set_option linter.unusedSectionVars false in
theorem closure_pair_mul_left {z t : G} (hz : z * z = 1) :
    Subgroup.closure ({z * t, z} : Set G) = Subgroup.closure ({t, z} : Set G) := by
  have hz' : z ∈ Subgroup.closure ({t, z} : Set G) := Subgroup.subset_closure (by simp)
  have ht' : t ∈ Subgroup.closure ({t, z} : Set G) := Subgroup.subset_closure (by simp)
  have hz'' : z ∈ Subgroup.closure ({z * t, z} : Set G) := Subgroup.subset_closure (by simp)
  have hzt : z * t ∈ Subgroup.closure ({z * t, z} : Set G) := Subgroup.subset_closure (by simp)
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact Subgroup.mul_mem _ hz' ht'
    · exact hz'
  · rw [Subgroup.closure_le]
    intro y hy
    rcases hy with h | h
    · rw [h]
      have h4 : z * (z * t) ∈ Subgroup.closure ({z * t, z} : Set G) :=
        Subgroup.mul_mem _ hz'' hzt
      rwa [← mul_assoc, hz, one_mul] at h4
    · rw [h]
      exact hz''

theorem eq_of_mem_closure_two {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hxy : x * y = y * x)
    {e : G} (he : e ∈ Subgroup.closure ({x, y} : Set G)) : e = 1 ∨ e = x ∨ e = y ∨ e = x * y := by
  have hxx : x * x = 1 := by simpa [pow_two] using hx
  have hyy : y * y = 1 := by simpa [pow_two] using hy
  have hx1 : ∀ z, x * (x * z) = z := fun z => by rw [← mul_assoc, hxx, one_mul]
  have hy1 : ∀ z, y * (y * z) = z := fun z => by rw [← mul_assoc, hyy, one_mul]
  have hyxy : y * (x * y) = x := by rw [hxy, hy1]
  have hxyx : x * y * x = y := by rw [mul_assoc, ← hxy, hx1]
  have hxyy : x * y * y = x := by rw [mul_assoc, hyy, mul_one]
  have hxyxy : x * y * (x * y) = 1 := by rw [mul_assoc, hyxy, hxx]
  induction he using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | one => exact Or.inl rfl
  | mul a b _ _ ha hb =>
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [hx1, hyxy, hxyx, hxyy, hxyxy, hxx, hyy, hxy.symm]
  | inv a _ ha =>
    rcases ha with rfl | rfl | rfl | rfl
    · simp
    · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_right hxx))
    · exact Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_right hyy)))
    · right; right; right
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hxx, inv_eq_of_mul_eq_one_right hyy, hxy]

theorem fiveInv_conj_closure {S : Set G} {g : G}
    (h : ∀ y ∈ S, g * y * g⁻¹ ∈ Subgroup.closure S) {x : G} (hx : x ∈ Subgroup.closure S) :
    g * x * g⁻¹ ∈ Subgroup.closure S := by
  have : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj g).toMonoidHom :=
    (Subgroup.closure_le _).mpr fun y hy => h y hy
  simpa using this hx

theorem m42_closure_pair_zpow {e f : G} (hc : Commute e f) {x : G}
    (hx : x ∈ Subgroup.closure ({e, f} : Set G)) : ∃ i j : ℤ, x = e ^ i * f ^ j := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | one => exact ⟨0, 0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, j, rfl⟩ := hx
    obtain ⟨k, l, rfl⟩ := hy
    refine ⟨i + k, j + l, ?_⟩
    have h := (hc.zpow_zpow k j).symm.eq
    calc e ^ i * f ^ j * (e ^ k * f ^ l) = e ^ i * (f ^ j * e ^ k) * f ^ l := by group
      _ = e ^ i * (e ^ k * f ^ j) * f ^ l := by rw [← h]
      _ = e ^ (i + k) * f ^ (j + l) := by rw [zpow_add, zpow_add]; group
  | inv x _ hx =>
    obtain ⟨i, j, rfl⟩ := hx
    refine ⟨-i, -j, ?_⟩
    rw [mul_inv_rev, zpow_neg, zpow_neg]
    exact ((hc.zpow_zpow i j).inv_inv).eq.symm

theorem mem_closure_pair_of_comm {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) {x : G} (hx : x ∈ Subgroup.closure ({a, b} : Set G)) :
    x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  have hba : b * a = a * b := hab.symm
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have ha' : ∀ y, a * (a * y) = y := fun y => by rw [← mul_assoc, ha, one_mul]
  have hab' : ∀ y, b * (a * y) = a * (b * y) := fun y => by rw [← mul_assoc, hba, mul_assoc]
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> simp
  | one => simp
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [mul_assoc, ha, hb, ha', hab', hba]
  | inv x _ hx =>
    rcases hx with rfl | rfl | rfl | rfl <;> simp [mul_inv_rev, ia, ib, hba]

theorem mem_closure_pair_of_commute {x y : G} (hxy : x * y = y * x) {z : G}
    (hz : z ∈ Subgroup.closure ({x, y} : Set G)) : ∃ i j : ℤ, z = x ^ i * y ^ j := by
  induction hz using Subgroup.closure_induction with
  | mem w hw =>
    rcases hw with rfl | hw
    · exact ⟨1, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨0, 1, by simp⟩
  | one => exact ⟨0, 0, by simp⟩
  | mul u v _ _ hu hv =>
    obtain ⟨i, j, rfl⟩ := hu
    obtain ⟨k, l, rfl⟩ := hv
    refine ⟨i + k, j + l, ?_⟩
    have hcom : y ^ j * x ^ k = x ^ k * y ^ j :=
      (Commute.zpow_zpow (hxy : Commute x y) k j).eq.symm
    calc x ^ i * y ^ j * (x ^ k * y ^ l) = x ^ i * (y ^ j * x ^ k) * y ^ l := by group
      _ = x ^ i * (x ^ k * y ^ j) * y ^ l := by rw [hcom]
      _ = x ^ (i + k) * y ^ (j + l) := by rw [zpow_add, zpow_add]; group
  | inv u _ hu =>
    obtain ⟨i, j, rfl⟩ := hu
    refine ⟨-i, -j, ?_⟩
    have hcom : y ^ (-j) * x ^ (-i) = x ^ (-i) * y ^ (-j) :=
      (Commute.zpow_zpow (hxy : Commute x y) (-i) (-j)).eq.symm
    calc (x ^ i * y ^ j)⁻¹ = y ^ (-j) * x ^ (-i) := by group
      _ = x ^ (-i) * y ^ (-j) := hcom

set_option linter.unusedSectionVars false in
theorem perpP_comm_of_inf_bot {A B : Subgroup G} (hAB : A ⊓ B = ⊥) {c t : G}
    (hc : c ∈ A ⊓ Subgroup.normalizer (B : Set G))
    (ht : t ∈ B ⊓ Subgroup.normalizer (A : Set G)) : c * t = t * c := by
  obtain ⟨hcA, hcB⟩ := hc
  obtain ⟨htB, htA⟩ := ht
  have h1 : c * t * c⁻¹ * t⁻¹ ∈ B :=
    B.mul_mem ((Subgroup.mem_normalizer_iff.mp hcB t).mp htB) (B.inv_mem htB)
  have h2 : c * t * c⁻¹ * t⁻¹ ∈ A := by
    have := (Subgroup.mem_normalizer_iff.mp htA c⁻¹).mp (A.inv_mem hcA)
    have e : c * t * c⁻¹ * t⁻¹ = c * (t * c⁻¹ * t⁻¹) := by group
    rw [e]
    exact A.mul_mem hcA this
  have h3 : c * t * c⁻¹ * t⁻¹ ∈ A ⊓ B := ⟨h2, h1⟩
  rw [hAB, Subgroup.mem_bot] at h3
  have h4 : c * t * c⁻¹ = t := mul_inv_eq_one.mp h3
  calc c * t = c * t * c⁻¹ * c := by group
    _ = t * c := by rw [h4]

theorem proj_unique {C U : Subgroup G} (hCU : C ⊓ U = ⊥) {c c' u u' : G} (hc : c ∈ C) (hc' : c' ∈ C)
    (hu : u ∈ U) (hu' : u' ∈ U) (h : c * u = c' * u') : u = u' := by
  have h1 : c'⁻¹ * c = u' * u⁻¹ := by
    calc c'⁻¹ * c = c'⁻¹ * (c * u) * u⁻¹ := by group
      _ = c'⁻¹ * (c' * u') * u⁻¹ := by rw [h]
      _ = u' * u⁻¹ := by group
  have hmem : u' * u⁻¹ ∈ C ⊓ U := ⟨h1 ▸ C.mul_mem (C.inv_mem hc') hc, U.mul_mem hu' (U.inv_mem hu)⟩
  rw [hCU, Subgroup.mem_bot] at hmem
  calc u = (u' * u⁻¹)⁻¹ * u' := by group
    _ = u' := by rw [hmem]; group

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem mem_closure_fst {x y w : G} : x ∈ Subgroup.closure ({x, y, w} : Set G) :=
  Subgroup.subset_closure (by simp)

omit [Finite G] in
theorem mem_closure_snd {x y w : G} : y ∈ Subgroup.closure ({x, y, w} : Set G) :=
  Subgroup.subset_closure (by simp)

omit [Finite G] in
theorem mem_closure_thd {x y w : G} : w ∈ Subgroup.closure ({x, y, w} : Set G) :=
  Subgroup.subset_closure (by simp)

end

section

variable {K : Type} [Group K]

theorem le_normalizer_bot (B : Subgroup K) : B ≤ Subgroup.normalizer ((⊥ : Subgroup K) : Set K) := by
  intro x _
  rw [Subgroup.mem_normalizer_iff]
  intro h
  simp only [Subgroup.mem_bot]
  constructor
  · rintro rfl; simp
  · intro h'; simpa using h'

end

section

variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem comm_of_gens (S : Set K) (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, x * y = y * x := by
  have h1 : Subgroup.closure S ≤ Subgroup.centralizer S :=
    (Subgroup.closure_le _).2 fun s hs => Subgroup.mem_centralizer_iff.2 fun h hh => hS h hh s hs
  intro x hx y hy
  have hxS : ∀ s ∈ S, s * x = x * s := fun s hs => Subgroup.mem_centralizer_iff.1 (h1 hx) s hs
  have h2 : Subgroup.closure S ≤ Subgroup.centralizer ({x} : Set K) :=
    (Subgroup.closure_le _).2 fun s hs => Subgroup.mem_centralizer_iff.2 fun h hh => by
      rw [Set.mem_singleton_iff.1 hh]
      exact (hxS s hs).symm
  exact Subgroup.mem_centralizer_iff.1 (h2 hy) x rfl

end

section

variable {N : Type*} [Group N]

theorem commute_of_normal_inf_eq_bot {J R : Subgroup N} [J.Normal] [R.Normal] (h : J ⊓ R = ⊥)
    {j r : N} (hj : j ∈ J) (hr : r ∈ R) : j * r = r * j := by
  have h1 : j * r * j⁻¹ * r⁻¹ ∈ J := by
    have := (inferInstance : J.Normal).conj_mem j⁻¹ (J.inv_mem hj) r
    have h2 := J.mul_mem hj this
    simpa [mul_assoc] using h2
  have h2 : j * r * j⁻¹ * r⁻¹ ∈ R :=
    R.mul_mem ((inferInstance : R.Normal).conj_mem r hr j) (R.inv_mem hr)
  have h3 : j * r * j⁻¹ * r⁻¹ = 1 := by
    have hm : j * r * j⁻¹ * r⁻¹ ∈ J ⊓ R := ⟨h1, h2⟩
    rw [h, Subgroup.mem_bot] at hm
    exact hm
  calc j * r = (j * r * j⁻¹ * r⁻¹) * (r * j) := by group
    _ = r * j := by rw [h3, one_mul]

end

section

variable {Q : Type} [Group Q]

set_option linter.unusedSectionVars false in
theorem sq_closure {X : Set Q} (hX2 : ∀ x ∈ X, x * x = 1)
    (hXc : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x) : ∀ a ∈ Subgroup.closure X, a * a = 1 := by
  have hc : X.Pairwise Commute := fun x hx y hy _ => hXc x hx y hy
  have hab := Subgroup.isMulCommutative_closure hc
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem t ht => exact hX2 t ht
  | one => simp
  | mul a b ha hb iha ihb =>
    have hcomm : a * b = b * a := by
      have := hab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩
      exact congrArg Subtype.val this
    calc a * b * (a * b) = a * (b * a) * b := by group
      _ = a * (a * b) * b := by rw [← hcomm]
      _ = (a * a) * (b * b) := by group
      _ = 1 := by rw [iha, ihb, one_mul]
  | inv a ha iha =>
    rw [← _root_.mul_inv_rev, iha, inv_one]

end

section

variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
theorem eq_of_mul_eq_of_disjoint {V₁ V₂ : Subgroup V} (h : V₁ ⊓ V₂ = ⊥) {y y' z z' : V}
    (hy : y ∈ V₁) (hy' : y' ∈ V₁) (hz : z ∈ V₂) (hz' : z' ∈ V₂) (hyz : y * z = y' * z') :
    y = y' ∧ z = z' := by
  have h1 : y'⁻¹ * y = z' * z⁻¹ := by
    have : y'⁻¹ * y * z = z' := by
      calc y'⁻¹ * y * z = y'⁻¹ * (y * z) := by rw [mul_assoc]
        _ = y'⁻¹ * (y' * z') := by rw [hyz]
        _ = z' := by rw [inv_mul_cancel_left]
    rw [eq_mul_inv_iff_mul_eq]
    exact this
  have h2 : y'⁻¹ * y ∈ V₁ ⊓ V₂ :=
    ⟨V₁.mul_mem (V₁.inv_mem hy') hy, h1 ▸ V₂.mul_mem hz' (V₂.inv_mem hz)⟩
  rw [h, Subgroup.mem_bot] at h2
  have hyy : y = y' := by
    calc y = y' * (y'⁻¹ * y) := by rw [mul_inv_cancel_left]
      _ = y' := by rw [h2, mul_one]
  refine ⟨hyy, ?_⟩
  rw [hyy] at hyz
  exact mul_left_cancel hyz

end

section

variable {X : Type*} [Group X]

theorem eq_one_of_mem_mem {K C : Subgroup X} (hKC : K ⊓ C = ⊥) {a : X} (haK : a ∈ K)
    (haC : a ∈ C) : a = 1 := by
  have h : a ∈ K ⊓ C := ⟨haK, haC⟩
  rwa [hKC, Subgroup.mem_bot] at h

end

section

variable {Γ : Type*} [Group Γ]

theorem ne_bot_of_not_isMulCommutative {F : Subgroup Γ} (hnc : ¬ IsMulCommutative F) : F ≠ ⊥ := by
  rintro rfl
  exact hnc inferInstance

end

section

universe u

theorem a10_sq_eq_one_of_closure_comm {G : Type*} [Group G] {S : Set G}
    (hc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) (hs : ∀ x ∈ S, x ^ 2 = 1) :
    ∀ g ∈ Subgroup.closure S, g ^ 2 = 1 := by
  have h1 : ∀ g ∈ Subgroup.closure S, ∀ s ∈ S, s * g = g * s := by
    intro g hg s hs'
    have : Subgroup.closure S ≤ Subgroup.centralizer {s} := by
      rw [Subgroup.closure_le]
      intro x hx y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hc y hs' x hx
    exact this hg s rfl
  have h2 : ∀ g ∈ Subgroup.closure S, ∀ h ∈ Subgroup.closure S, h * g = g * h := by
    intro g hg h hh
    have : Subgroup.closure S ≤ Subgroup.centralizer {g} := by
      rw [Subgroup.closure_le]
      intro x hx y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact (h1 y hg x hx).symm
    exact (this hh g rfl).symm
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hs x hx
  | one => simp
  | mul x y hx hy ihx ihy =>
    have hxy : Commute x y := h2 y hy x hx
    rw [hxy.mul_pow, ihx, ihy, one_mul]
  | inv x hx ihx => rw [inv_pow, ihx, inv_one]

theorem aut_commute_of_gens {G : Type*} [Group G] {S : Set G} {τ : G}
    (h : ∀ s ∈ S, s * τ = τ * s) : ∀ x ∈ Subgroup.closure S, x * τ = τ * x := by
  have hS : S ⊆ (Subgroup.centralizer {τ} : Set G) := fun s hs =>
    Subgroup.mem_centralizer_singleton_iff.2 (h s hs)
  intro x hx
  exact Subgroup.mem_centralizer_singleton_iff.1 ((Subgroup.closure_le _).2 hS hx)

theorem bridge_eq_of_bot {Q : Type*} [Group Q] (K : Subgroup Q) (hK : K = ⊥) (a b : ↥K) :
    a = b := by
  subst hK
  exact Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)

lemma chapter2_claim15_conj_mem_closure
    {G : Type*} [Group G] {S : Set G} (g y : G)
    (hy : y ∈ Subgroup.closure S)
    (hS : ∀ x : G, x ∈ S → g * x * g⁻¹ ∈ Subgroup.closure S) :
    g * y * g⁻¹ ∈ Subgroup.closure S := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hy
  · exact hS
  · simp
  · intro a b _ha _hb hca hcb
    simpa [mul_assoc] using (Subgroup.closure S).mul_mem hca hcb
  · intro a _ha hca
    simpa [mul_assoc] using (Subgroup.closure S).inv_mem hca

theorem claim_1_exists_nontrivial_mem_of_subgroup_ne_bot
    {G : Type*} [Group G] (A : Subgroup G) (hA : A ≠ ⊥) :
    ∃ x : G, x ∈ A ∧ x ≠ 1 := by
  by_contra hnone
  apply hA
  apply le_antisymm
  · intro x hxA
    have hx1 : x = 1 := by
      by_contra hxne
      exact hnone ⟨x, hxA, hxne⟩
    simp [hx1]
  · exact bot_le

theorem closure_comm_exp {G : Type*} [Group G] {p : ℕ} (S : Set G)
    (hcomm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) (hexp : ∀ a ∈ S, a ^ p = 1) :
    (∀ a ∈ Subgroup.closure S, ∀ b ∈ Subgroup.closure S, a * b = b * a) ∧
      ∀ a ∈ Subgroup.closure S, a ^ p = 1 := by
  have h1 : ∀ a ∈ Subgroup.closure S, ∀ b ∈ S, a * b = b * a := by
    intro a ha b hb
    have hle : Subgroup.closure S ≤ Subgroup.centralizer {b} :=
      (Subgroup.closure_le _).mpr fun x hx y hy => by
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact hcomm y hb x hx
    exact (Subgroup.mem_centralizer_iff.mp (hle ha) b rfl).symm
  have h2 : ∀ a ∈ Subgroup.closure S, ∀ b ∈ Subgroup.closure S, a * b = b * a := by
    intro a ha b hb
    have hle : Subgroup.closure S ≤ Subgroup.centralizer {a} :=
      (Subgroup.closure_le _).mpr fun x hx y hy => by
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact h1 y ha x hx
    exact (Subgroup.mem_centralizer_iff.mp (hle hb) a rfl)
  refine ⟨h2, fun a ha => ?_⟩
  induction ha using Subgroup.closure_induction with
  | mem x hx => exact hexp x hx
  | one => exact one_pow p
  | mul x y hx hy ihx ihy =>
    have hc : Commute x y := h2 x hx y hy
    rw [hc.mul_pow, ihx, ihy, mul_one]
  | inv x hx ihx => rw [inv_pow, ihx, inv_one]

theorem closure_eq_of_subset {G : Type*} [Group G] {s : Set G} {l : List G}
    (h1 : ∀ y ∈ s, y ∈ Subgroup.closure {x | x ∈ l})
    (h2 : ∀ y ∈ l, y ∈ Subgroup.closure s) :
    Subgroup.closure s = Subgroup.closure {x | x ∈ l} :=
  le_antisymm ((Subgroup.closure_le _).2 h1) ((Subgroup.closure_le _).2 h2)

theorem closure_eq_top_of_le_closure {G : Type*} [Group G] {Γ : Subgroup G} {X : Set G}
    (hX : X ⊆ Γ) (h : Γ ≤ Subgroup.closure X) :
    Subgroup.closure {s : ↥Γ | (s : G) ∈ X} = ⊤ := by
  have hmap : (Subgroup.closure {s : ↥Γ | (s : G) ∈ X}).map Γ.subtype = Subgroup.closure X := by
    rw [MonoidHom.map_closure]
    congr 1
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hx
      exact ⟨⟨x, hX hx⟩, hx, rfl⟩
  rw [eq_top_iff]
  rintro γ -
  have : (γ : G) ∈ (Subgroup.closure {s : ↥Γ | (s : G) ∈ X}).map Γ.subtype := by
    rw [hmap]
    exact h γ.2
  obtain ⟨c, hc, hcγ⟩ := this
  exact (Subtype.ext hcγ : c = γ) ▸ hc

theorem closure_pair_comm_and_pow_eq_one {G : Type*} [Group G] {a b : G} (hab : a * b = b * a) {n : ℕ}
    (ha : a ^ n = 1) (hb : b ^ n = 1) :
    (∀ x ∈ Subgroup.closure ({a, b} : Set G), ∀ y ∈ Subgroup.closure ({a, b} : Set G),
      x * y = y * x) ∧ ∀ x ∈ Subgroup.closure ({a, b} : Set G), x ^ n = 1 := by
  have hc : ∀ x ∈ ({a, b} : Set G), ∀ y ∈ ({a, b} : Set G), x * y = y * x := by
    rintro x (rfl | rfl) y (rfl | rfl)
    · rfl
    · exact hab
    · exact hab.symm
    · rfl
  have h1 : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.centralizer ({a, b} : Set G) :=
    (Subgroup.closure_le _).mpr fun x hx => Subgroup.mem_centralizer_iff.mpr fun y hy =>
      hc y hy x hx
  have h2 : Subgroup.closure ({a, b} : Set G) ≤
      Subgroup.centralizer (Subgroup.closure ({a, b} : Set G) : Set G) :=
    (Subgroup.closure_le _).mpr fun x hx => Subgroup.mem_centralizer_iff.mpr fun y hy =>
      (Subgroup.mem_centralizer_iff.mp (h1 hy) x hx).symm
  have hcomm : ∀ x ∈ Subgroup.closure ({a, b} : Set G), ∀ y ∈ Subgroup.closure ({a, b} : Set G),
      x * y = y * x :=
    fun x hx y hy => Subgroup.mem_centralizer_iff.mp (h2 hy) x hx
  refine ⟨hcomm, fun x hx => ?_⟩
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ha
    · exact hb
  | one => exact one_pow n
  | mul x y hx hy ihx ihy => rw [Commute.mul_pow (hcomm x hx y hy) n, ihx, ihy, one_mul]
  | inv x _ ih => rw [inv_pow, ih, inv_one]

theorem closure_pair_commute {G : Type} [Group G] {a b : G} (hab : a * b = b * a) :
    ∀ x ∈ Subgroup.closure ({a, b} : Set G),
      ∀ y ∈ Subgroup.closure ({a, b} : Set G), x * y = y * x := by
  intro x hx y hy
  induction hx, hy using Subgroup.closure_induction₂ with
  | mem p q hp hq =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [hab]
  | one_left q hq => simp
  | one_right q hq => simp
  | mul_left p q z hp hq hz hpz hqz =>
      calc (p * q) * z = p * (q * z) := by group
        _ = p * (z * q) := by rw [hqz]
        _ = (p * z) * q := by group
        _ = (z * p) * q := by rw [hpz]
        _ = z * (p * q) := by group
  | mul_right y z x hy hz hx hxy hxz =>
      calc x * (y * z) = (x * y) * z := by group
        _ = (y * x) * z := by rw [hxy]
        _ = y * (x * z) := by group
        _ = y * (z * x) := by rw [hxz]
        _ = (y * z) * x := by group
  | inv_left p q hp hq hpq =>
      calc p⁻¹ * q = p⁻¹ * (q * p) * p⁻¹ := by group
        _ = p⁻¹ * (p * q) * p⁻¹ := by rw [hpq]
        _ = q * p⁻¹ := by group
  | inv_right p q hp hq hpq =>
      calc p * q⁻¹ = q⁻¹ * (q * p) * q⁻¹ := by group
        _ = q⁻¹ * (p * q) * q⁻¹ := by rw [hpq]
        _ = q⁻¹ * p := by group

theorem closure_prod_eq_top {G H : Type*} [Group G] [Group H] {S : Set G} {T : Set H}
    (hS : Subgroup.closure S = ⊤) (hT : Subgroup.closure T = ⊤) :
    Subgroup.closure ((fun x => (x, (1 : H))) '' S ∪ (fun y => ((1 : G), y)) '' T) = ⊤ := by
  set C := Subgroup.closure ((fun x => (x, (1 : H))) '' S ∪ (fun y => ((1 : G), y)) '' T)
  have h1 : ∀ x : G, (x, (1 : H)) ∈ C := by
    intro x
    have hx : x ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top x
    refine Subgroup.closure_induction (p := fun x _ => (x, (1 : H)) ∈ C) ?_ ?_ ?_ ?_ hx
    · intro s hs; exact Subgroup.subset_closure (Or.inl ⟨s, hs, rfl⟩)
    · exact C.one_mem
    · intro a b _ _ ha hb
      have := C.mul_mem ha hb
      simpa using this
    · intro a _ ha
      have := C.inv_mem ha
      simpa using this
  have h2 : ∀ y : H, ((1 : G), y) ∈ C := by
    intro y
    have hy : y ∈ Subgroup.closure T := hT ▸ Subgroup.mem_top y
    refine Subgroup.closure_induction (p := fun y _ => ((1 : G), y) ∈ C) ?_ ?_ ?_ ?_ hy
    · intro t ht; exact Subgroup.subset_closure (Or.inr ⟨t, ht, rfl⟩)
    · exact C.one_mem
    · intro a b _ _ ha hb
      have := C.mul_mem ha hb
      simpa using this
    · intro a _ ha
      have := C.inv_mem ha
      simpa using this
  rw [eq_top_iff]
  rintro ⟨x, y⟩ -
  have := C.mul_mem (h1 x) (h2 y)
  simpa using this

theorem closure_subtype_preimage_eq_top {G : Type*} [Group G] {K : Subgroup G} {X : Set G}
    (hX : Subgroup.closure X = K) : Subgroup.closure (K.subtype ⁻¹' X) = ⊤ := by
  subst hX
  exact Subgroup.closure_closure_coe_preimage

theorem conj_mem_closure_conj {R : Type} [Group R] (N : Subgroup R) (T : Set R) {n : R}
    (hn : n ∈ N) {c : R} (hc : c ∈ Subgroup.closure (⋃ m ∈ N, (fun s => m * s * m⁻¹) '' T)) :
    n * c * n⁻¹ ∈ Subgroup.closure (⋃ m ∈ N, (fun s => m * s * m⁻¹) '' T) := by
  refine Subgroup.closure_induction
    (p := fun c _ => n * c * n⁻¹ ∈ Subgroup.closure (⋃ m ∈ N, (fun s => m * s * m⁻¹) '' T))
    ?_ ?_ ?_ ?_ hc
  · intro u hu
    simp only [Set.mem_iUnion, Set.mem_image] at hu
    obtain ⟨m, hm, j, hj, rfl⟩ := hu
    apply Subgroup.subset_closure
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨n * m, N.mul_mem hn hm, j, hj, by group⟩
  · simp
  · intro u v _ _ ihu ihv
    simpa [mul_assoc] using Subgroup.mul_mem _ ihu ihv
  · intro u _ ihu
    simpa [mul_assoc] using Subgroup.inv_mem _ ihu

theorem conj_mem_closure_of_gen_mcl {G : Type*} [Group G] {S : Set G} (g : G)
    (h : ∀ x ∈ S, g * x * g⁻¹ ∈ Subgroup.closure S) :
    ∀ x ∈ Subgroup.closure S, g * x * g⁻¹ ∈ Subgroup.closure S := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ ihx ihy =>
    have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [this]
    exact mul_mem ihx ihy
  | inv x _ ihx =>
    have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [this]
    exact inv_mem ihx

theorem dec_mul_ne_one {G : Type} [Group G] {A B : Subgroup G} (hAB : A ⊓ B = ⊥) {x₀ y₀ : G}
    (hx : x₀ ∈ A) (hy : y₀ ∈ B) (hx1 : x₀ ≠ 1) : x₀ * y₀ ≠ 1 := by
  intro e
  have hx' : x₀ = y₀⁻¹ := eq_inv_of_mul_eq_one_left e
  have hxB : x₀ ∈ B := by
    rw [hx']
    exact B.inv_mem hy
  have hxAB : x₀ ∈ A ⊓ B := Subgroup.mem_inf.mpr ⟨hx, hxB⟩
  rw [hAB] at hxAB
  exact hx1 (Subgroup.mem_bot.mp hxAB)

theorem e6ae_conj_mem_closure {G : Type*} [Group G] {s : Set G} {H : Subgroup G} {g : G}
    (h : ∀ x ∈ s, g * x * g⁻¹ ∈ H) : ∀ x ∈ Subgroup.closure s, g * x * g⁻¹ ∈ H := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact h y hy
  | one => simp
  | mul y z hy hz ihy ihz =>
    rw [show g * (y * z) * g⁻¹ = (g * y * g⁻¹) * (g * z * g⁻¹) by group]
    exact H.mul_mem ihy ihz
  | inv y hy ihy =>
    rw [show g * y⁻¹ * g⁻¹ = (g * y * g⁻¹)⁻¹ by group]
    exact H.inv_mem ihy

theorem eq_one_or_eq_of_mem_closure_involution {E : Type} [Group E] {g t : E}
    (hg : g * g = 1) (ht : t ∈ Subgroup.closure ({g} : Set E)) : t = 1 ∨ t = g := by
  refine Subgroup.closure_induction (p := fun t _ => t = 1 ∨ t = g) ?_ ?_ ?_ ?_ ht
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact Or.inr hx
  · exact Or.inl rfl
  · intro x y hx hy ihx ihy
    rcases ihx with hx1 | hxg <;> rcases ihy with hy1 | hyg
    · exact Or.inl (by simp [hx1, hy1])
    · exact Or.inr (by simp [hx1, hyg])
    · exact Or.inr (by simp [hxg, hy1])
    · exact Or.inl (by rw [hxg, hyg]; exact hg)
  · intro x hx ih
    rcases ih with hx1 | hxg
    · exact Or.inl (by rw [hx1]; exact inv_one)
    · exact Or.inr (by rw [hxg]; exact inv_eq_of_mul_eq_one_right hg)

theorem eq_one_or_eq_of_mem_closure_singleton {W : Type*} [Group W] {s t : W} (hs : s * s = 1)
    (ht : t ∈ Subgroup.closure ({s} : Set W)) : t = 1 ∨ t = s := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.1 ht
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · left
    rw [zpow_mul]
    have : s ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hs
    rw [this, one_zpow]
  · right
    rw [zpow_add, zpow_mul]
    have : s ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hs
    rw [this, one_zpow, one_mul, zpow_one]

theorem exists_mem_of_mem_closure {G : Type*} [Group G] {K : Subgroup G} (H : Subgroup K)
    {S : Set G} (hS : ∀ A ∈ S, ∃ hA : A ∈ K, (⟨A, hA⟩ : K) ∈ H) :
    ∀ g ∈ Subgroup.closure S, ∃ hg : g ∈ K, (⟨g, hg⟩ : K) ∈ H := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem A hA => exact hS A hA
  | one => exact ⟨one_mem _, one_mem _⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨hx', hxH⟩ := ihx
    obtain ⟨hy', hyH⟩ := ihy
    exact ⟨mul_mem hx' hy', mul_mem hxH hyH⟩
  | inv x hx ih =>
    obtain ⟨hx', hxH⟩ := ih
    exact ⟨inv_mem hx', inv_mem hxH⟩

theorem forall_mul_comm_of_closure_eq_top {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hcomm : ∀ s ∈ S, ∀ t ∈ S, s * t = t * s) :
    ∀ g h : G, g * h = h * g := by
  have h1 : ∀ s ∈ S, ∀ g : G, g * s = s * g := by
    intro s hs g
    have hle : Subgroup.closure S ≤ Subgroup.centralizer ({s} : Set G) := by
      rw [Subgroup.closure_le]
      intro t ht
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro u hu
      rw [Set.mem_singleton_iff] at hu
      rw [hu]
      exact hcomm s hs t ht
    have hg : g ∈ Subgroup.centralizer ({s} : Set G) := hle (hS ▸ Subgroup.mem_top g)
    exact ((Subgroup.mem_centralizer_iff.1 hg) s rfl).symm
  intro g h
  have hle : Subgroup.closure S ≤ Subgroup.centralizer ({g} : Set G) := by
    rw [Subgroup.closure_le]
    intro t ht
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    rw [hu]
    exact h1 t ht g
  have hh : h ∈ Subgroup.centralizer ({g} : Set G) := hle (hS ▸ Subgroup.mem_top h)
  exact (Subgroup.mem_centralizer_iff.1 hh) g rfl

theorem getD_mem_closureW {M : Type*} [Group M] (gs : List M) (k : ℕ) :
    gs.getD k 1 ∈ Subgroup.closure {s | s ∈ gs} := by
  rw [List.getD_eq_getElem?_getD]
  cases h : gs[k]? with
  | none => rw [Option.getD_none]; exact Subgroup.one_mem _
  | some s => rw [Option.getD_some]; exact Subgroup.subset_closure (List.mem_of_getElem? h)

lemma ggQ2s08ar_lift_closure_gen {A : Type} [Group A] {B : Type} [Group B]
    (rel : A → B → Prop) (hR1 : rel 1 1)
    (hRmul : ∀ {a a' : A} {b b' : B}, rel a b → rel a' b' → rel (a * a') (b * b'))
    (hRinv : ∀ {a : A} {b : B}, rel a b → rel a⁻¹ b⁻¹)
    (G : Set A) (Gbar : Set B)
    (hgen : ∀ x ∈ G, ∃ b ∈ Subgroup.closure Gbar, rel x b) :
    ∀ a ∈ Subgroup.closure G, ∃ b ∈ Subgroup.closure Gbar, rel a b := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx => exact hgen x hx
  | one => exact ⟨1, (Subgroup.closure Gbar).one_mem, hR1⟩
  | mul x y _ _ ihx ihy =>
      obtain ⟨bx, hbx, hbxr⟩ := ihx
      obtain ⟨byy, hby, hbyr⟩ := ihy
      exact ⟨bx * byy, (Subgroup.closure Gbar).mul_mem hbx hby, hRmul hbxr hbyr⟩
  | inv x _ ihx =>
      obtain ⟨bx, hbx, hbxr⟩ := ihx
      exact ⟨bx⁻¹, (Subgroup.closure Gbar).inv_mem hbx, hRinv hbxr⟩

open scoped commutatorElement in
open Subgroup in
theorem ggQ2tbc_mem_normalizer_inf {G : Type} [Group G] {O C : Subgroup G} {x : G}
    (hxC : x ∈ C) (hxO : x ∈ normalizer (O : Set G)) :
    x ∈ normalizer ((O ⊓ C : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff] at hxO ⊢
  intro h
  rw [Subgroup.mem_inf, Subgroup.mem_inf, hxO h]
  refine and_congr Iff.rfl ⟨fun hh => C.mul_mem (C.mul_mem hxC hh) (C.inv_mem hxC), fun hh => ?_⟩
  have h1 := C.mul_mem (C.mul_mem (C.inv_mem hxC) hh) hxC
  have h2 : x⁻¹ * (x * h * x⁻¹) * x = h := by group
  rwa [h2] at h1

open Subgroup in
theorem k330cMemClosurePair {M : Type*} [Group M] {a b : M} (ha : a ^ 3 = 1)
    (hb : b ^ 3 = 1) (hab : a * b = b * a) (x : M) :
    x ∈ Subgroup.closure ({a, b} : Set M) ↔ ∃ i j, i < 3 ∧ j < 3 ∧ x = a ^ i * b ^ j := by
  have hc : Commute a b := hab
  have hmod : ∀ (c : M), c ^ 3 = 1 → ∀ n : ℕ, c ^ n = c ^ (n % 3) := by
    intro c hc3 n
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hc3, one_pow, one_mul]
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, 0, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, by norm_num, by norm_num, by simp⟩
    | one => exact ⟨0, 0, by norm_num, by norm_num, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨i, j, hi, hj, rfl⟩ := hx
      obtain ⟨i', j', hi', hj', rfl⟩ := hy
      refine ⟨(i + i') % 3, (j + j') % 3, Nat.mod_lt _ (by norm_num),
        Nat.mod_lt _ (by norm_num), ?_⟩
      rw [← hmod a ha, ← hmod b hb, pow_add, pow_add]
      have h1 : b ^ j * a ^ i' = a ^ i' * b ^ j := (hc.pow_pow i' j).symm.eq
      calc a ^ i * b ^ j * (a ^ i' * b ^ j') = a ^ i * (b ^ j * a ^ i') * b ^ j' := by group
        _ = a ^ i * (a ^ i' * b ^ j) * b ^ j' := by rw [h1]
        _ = a ^ i * a ^ i' * (b ^ j * b ^ j') := by group
    | inv x _ hx =>
      obtain ⟨i, j, hi, hj, rfl⟩ := hx
      refine ⟨(3 - i) % 3, (3 - j) % 3, Nat.mod_lt _ (by norm_num),
        Nat.mod_lt _ (by norm_num), ?_⟩
      rw [← hmod a ha, ← hmod b hb]
      have hai : (a ^ i)⁻¹ = a ^ (3 - i) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_add, Nat.add_sub_cancel' hi.le, ha]
      have hbj : (b ^ j)⁻¹ = b ^ (3 - j) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_add, Nat.add_sub_cancel' hj.le, hb]
      rw [mul_inv_rev, hai, hbj]
      exact (hc.pow_pow (3 - i) (3 - j)).symm.eq
  · rintro ⟨i, j, -, -, rfl⟩
    exact mul_mem (pow_mem (subset_closure (by simp)) i)
      (pow_mem (subset_closure (by simp)) j)

theorem mem_conj_closure_of_mem_conj_gens {G : Type*} [Group G] (s : Set G)
    (H : Subgroup G) (c : G) (hH : H = Subgroup.closure s)
    (hgen : ∀ x ∈ s, c * x * c⁻¹ ∈ H) : ∀ t ∈ H, c * t * c⁻¹ ∈ H := by
  intro t ht
  rw [hH] at ht
  induction ht using Subgroup.closure_induction with
  | mem y hy => exact hgen y hy
  | one => simp
  | mul y z _ _ ihy ihz =>
      rw [show c * (y * z) * c⁻¹ = (c * y * c⁻¹) * (c * z * c⁻¹) by group]
      exact mul_mem ihy ihz
  | inv y _ ihy =>
      rw [show c * y⁻¹ * c⁻¹ = (c * y * c⁻¹)⁻¹ by group]
      exact inv_mem ihy

theorem outer_commute_closure {G : Type*} [Group G] {S T : Set G}
    (h : ∀ s ∈ S, ∀ t ∈ T, Commute s t) :
    ∀ a ∈ Subgroup.closure S, ∀ b ∈ Subgroup.closure T, Commute a b := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem s hs =>
    intro b hb
    induction hb using Subgroup.closure_induction with
    | mem t ht => exact h s hs t ht
    | one => exact Commute.one_right s
    | mul x y _ _ ihx ihy => exact ihx.mul_right ihy
    | inv x _ ihx => exact ihx.inv_right
  | one => intro b _; exact Commute.one_left b
  | mul x y _ _ ihx ihy => intro b hb; exact (ihx b hb).mul_left (ihy b hb)
  | inv x _ ihx => intro b hb; exact (ihx b hb).inv_left

theorem pow_eq_one_of_mem_closure_of_pairwise_commute {J : Type*} [Group J] {S : Set J}
    (hS : S.Pairwise Commute) {m : ℕ} (hgen : ∀ y ∈ S, y ^ m = 1) {y : J}
    (hy : y ∈ Subgroup.closure S) : y ^ m = 1 := by
  have : IsMulCommutative (Subgroup.closure S) := Subgroup.isMulCommutative_closure hS
  refine Subgroup.closure_induction (p := fun y _ => y ^ m = 1) hgen (by simp)
    (fun a b ha hb iha ihb => ?_) (fun a ha ih => by rw [inv_pow, ih, inv_one]) hy
  have hab : a * b = b * a :=
    congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : Subgroup.closure S) ⟨b, hb⟩)
  rw [Commute.mul_pow hab, iha, ihb, one_mul]

theorem pow_three_eq_one_of_mem_closure {G : Type*} [Group G] {s : Set G}
    (hcomm : s.Pairwise Commute) (h3 : ∀ x ∈ s, x ^ 3 = 1) :
    ∀ x ∈ Subgroup.closure s, x ^ 3 = 1 := by
  have : IsMulCommutative ↥(Subgroup.closure s) := Subgroup.isMulCommutative_closure hcomm
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h3 x hx
  | one => simp
  | mul x y hx hy ihx ihy =>
      have hc : Commute x y := setLike_mul_comm (s := Subgroup.closure s) hx hy
      rw [hc.mul_pow 3, ihx, ihy, mul_one]
  | inv x hx ih => rw [inv_pow, ih, inv_one]

open scoped commutatorElement in
open Subgroup in
theorem s12_closure_preimage_eq_top {Y : Type*} [Group Y] {X : Subgroup Y} {E : Set Y}
    (h : X = closure E) : closure (Subtype.val ⁻¹' E : Set X) = ⊤ := by
  subst h
  exact closure_closure_coe_preimage

theorem s1611e3_eq_of_mul_eq_mul_of_inf_bot {W : Type} [CommGroup W]
    {A B : Subgroup W} (h : A ⊓ B = ⊥) {u u' v v' : W} (hu : u ∈ A) (hu' : u' ∈ B)
    (hv : v ∈ A) (hv' : v' ∈ B) (hmul : u * u' = v * v') : u = v ∧ u' = v' := by
  have h1 : v⁻¹ * u = v' * u'⁻¹ := by
    calc v⁻¹ * u = v⁻¹ * (u * u') * u'⁻¹ := by group
      _ = v⁻¹ * (v * v') * u'⁻¹ := by rw [hmul]
      _ = v' * u'⁻¹ := by group
  have hmem : v⁻¹ * u ∈ A ⊓ B :=
    ⟨A.mul_mem (A.inv_mem hv) hu, by rw [h1]; exact B.mul_mem hv' (B.inv_mem hu')⟩
  rw [h, Subgroup.mem_bot] at hmem
  have huv : u = v := (inv_mul_eq_one.mp hmem).symm
  subst huv
  exact ⟨rfl, mul_left_cancel hmul⟩

theorem s1611e3_mem_closure_pair_union {G : Type*} [Group G] (H : Subgroup G) {y : G}
    (hy : y * y = 1) (hH : ∀ h ∈ H, y * h * y ∈ H) {g : G}
    (hg : g ∈ Subgroup.closure ((H : Set G) ∪ {y})) :
    g ∈ H ∨ ∃ h ∈ H, g = y * h := by
  have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have hmid : ∀ a : G, y * (y * a * y) = a * y := by
    intro a
    rw [show y * (y * a * y) = (y * y) * (a * y) by group, hy, one_mul]
  let S : Subgroup G :=
    { carrier := (H : Set G) ∪ {x | ∃ h ∈ H, x = y * h}
      one_mem' := Or.inl H.one_mem
      mul_mem' := by
        rintro a b (ha | ⟨a', ha', rfl⟩) (hb | ⟨b', hb', rfl⟩)
        · exact Or.inl (H.mul_mem ha hb)
        · refine Or.inr ⟨(y * a * y) * b', H.mul_mem (hH a ha) hb', ?_⟩
          rw [show a * (y * b') = (a * y) * b' by group, ← hmid a]
          group
        · exact Or.inr ⟨a' * b, H.mul_mem ha' hb, by group⟩
        · exact Or.inl (by
            rw [show (y * a') * (y * b') = (y * a' * y) * b' by group]
            exact H.mul_mem (hH a' ha') hb')
      inv_mem' := by
        rintro a (ha | ⟨a', ha', rfl⟩)
        · exact Or.inl (H.inv_mem ha)
        · refine Or.inr ⟨y * a'⁻¹ * y, hH a'⁻¹ (H.inv_mem ha'), ?_⟩
          rw [show (y * a')⁻¹ = a'⁻¹ * y by rw [mul_inv_rev, hyinv], ← hmid a'⁻¹] }
  have hle : Subgroup.closure ((H : Set G) ∪ {y}) ≤ S := by
    rw [Subgroup.closure_le]
    rintro z (hz | hz)
    · exact Or.inl hz
    · exact Or.inr ⟨1, H.one_mem, by rw [Set.mem_singleton_iff.mp hz, mul_one]⟩
  exact hle hg

theorem s8FacX_prod_decomp_unique {G : Type} [Group G] {H K : Subgroup G}
    (hbot : H ⊓ K = ⊥) {a₁ a₂ : G} (ha₁ : a₁ ∈ H) (ha₂ : a₂ ∈ H) {b₁ b₂ : G}
    (hb₁ : b₁ ∈ K) (hb₂ : b₂ ∈ K) (heq : a₁ * b₁ = a₂ * b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
    calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
      _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [heq]
      _ = b₂ * b₁⁻¹ := by group
  have hmem : a₂⁻¹ * a₁ ∈ H ⊓ K :=
    ⟨H.mul_mem (H.inv_mem ha₂) ha₁, h1 ▸ K.mul_mem hb₂ (K.inv_mem hb₁)⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  refine ⟨?_, ?_⟩
  · calc a₁ = a₂ * (a₂⁻¹ * a₁) := by group
      _ = a₂ := by rw [hmem]; group
  · have h2 : b₂ * b₁⁻¹ = 1 := by rw [← h1]; exact hmem
    have h3 : b₂ = b₁ := by
      calc b₂ = (b₂ * b₁⁻¹) * b₁ := by group
        _ = 1 * b₁ := by rw [h2]
        _ = b₁ := by group
    exact h3.symm

theorem sq_eq_one_of_mem_closure_of_comm {G : Type*} [Group G] {S : Set G}
    (hS : ∀ s ∈ S, s ^ 2 = 1)
    (hc : ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, x * y = y * x) {x : G}
    (hx : x ∈ Subgroup.closure S) : x ^ 2 = 1 := by
  induction hx using Subgroup.closure_induction with
  | mem s hs => exact hS s hs
  | one => exact one_pow 2
  | mul x y hx hy ihx ihy =>
    have hxy : Commute x y := hc x hx y hy
    rw [hxy.mul_pow, ihx, ihy, one_mul]
  | inv x hx ihx => rw [inv_pow, ihx, inv_one]

theorem subgroup_isMulCommutative_closure {G : Type*} [Group G] {s : Set G}
    (hcomm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) : IsMulCommutative (Subgroup.closure s) :=
  Subgroup.isMulCommutative_closure (fun a ha b hb _ => hcomm a ha b hb)

theorem subnormal_mem_fst_comm {A B : Type*} [Group A] [Group B]
    (N : Subgroup (A × B)) [hN : N.Normal] {a : A} {b : B} (h : ((a, b) : A × B) ∈ N)
    (g : A) :
    ((g * a * g⁻¹ * a⁻¹ : A), (1 : B)) ∈ N := by
  have h1 : ((g, (1 : B)) * (a, b) * (g, (1 : B))⁻¹ : A × B) ∈ N :=
    hN.conj_mem _ h _
  have h2 := N.mul_mem h1 (N.inv_mem h)
  have heq : ((g * a * g⁻¹ * a⁻¹ : A), (1 : B)) =
      (g, (1 : B)) * (a, b) * (g, (1 : B))⁻¹ * (a, b)⁻¹ := by
    ext <;> simp
  rw [heq]
  exact h2

theorem subnormal_mem_snd_comm {A B : Type*} [Group A] [Group B]
    (N : Subgroup (A × B)) [hN : N.Normal] {a : A} {b : B} (h : ((a, b) : A × B) ∈ N)
    (g : B) :
    ((1 : A), (g * b * g⁻¹ * b⁻¹ : B)) ∈ N := by
  have h1 : (((1 : A), g) * (a, b) * ((1 : A), g)⁻¹ : A × B) ∈ N :=
    hN.conj_mem _ h _
  have h2 := N.mul_mem h1 (N.inv_mem h)
  have heq : ((1 : A), (g * b * g⁻¹ * b⁻¹ : B)) =
      ((1 : A), g) * (a, b) * ((1 : A), g)⁻¹ * (a, b)⁻¹ := by
    ext <;> simp
  rw [heq]
  exact h2

theorem sz5e1_kfo_two_gen_cyclic {R : Type} [Group R] [IsCyclic R] :
    ∃ x y : R, ∀ r : R, r ∈ Subgroup.closure ({x, y} : Set R) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := R)
  refine ⟨g, g, fun r => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg r)
  exact zpow_mem (Subgroup.subset_closure (by simp)) k

theorem sz5e1_kfo_two_gen_map {R E : Type} [Group R] [Group E] (f : R →* E)
    (hf : Function.Surjective f)
    (h : ∃ x y : R, ∀ r : R, r ∈ Subgroup.closure ({x, y} : Set R)) :
    ∃ u v : E, ∀ e : E, e ∈ Subgroup.closure ({u, v} : Set E) := by
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨f x, f y, fun e => ?_⟩
  obtain ⟨r, rfl⟩ := hf e
  have := Subgroup.mem_map_of_mem f (hxy r)
  rwa [MonoidHom.map_closure, Set.image_pair] at this

theorem uc22r3e5c_normalizer_inf_of_mem {G : Type} [Group G] {A B : Subgroup G} {g : G}
    (hA : g ∈ Subgroup.normalizer (A : Set G)) (hB : g ∈ B) :
    g ∈ Subgroup.normalizer ((A ⊓ B : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff] at hA ⊢
  intro x
  have hB' : g * x * g⁻¹ ∈ B ↔ x ∈ B := by
    constructor
    · intro h
      have := B.mul_mem (B.mul_mem (B.inv_mem hB) h) hB
      simpa [mul_assoc] using this
    · intro h
      exact B.mul_mem (B.mul_mem hB h) (B.inv_mem hB)
  rw [Subgroup.mem_inf, Subgroup.mem_inf, hA x, hB']

section

open Matrix Module
variable {K : Type} [Field K] [Finite K] [CharP K 2] {p : ℕ}

omit [Finite K] [CharP K 2] in
theorem closure_comm_pow {G : Type*} [Group G] {S : Set G}
    (hc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) (hp : ∀ x ∈ S, x ^ p = 1) :
    (∀ a ∈ Subgroup.closure S, ∀ b ∈ Subgroup.closure S, a * b = b * a) ∧
      ∀ a ∈ Subgroup.closure S, a ^ p = 1 := by
  have hcomm : IsMulCommutative (Subgroup.closure S) :=
    Subgroup.isMulCommutative_closure fun x hx y hy _ => hc x hx y hy
  have hc' : ∀ a ∈ Subgroup.closure S, ∀ b ∈ Subgroup.closure S, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (hcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  refine ⟨hc', fun x hx => ?_⟩
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hp x hx
  | one => exact one_pow p
  | mul x y hx hy ihx ihy =>
    rw [(show Commute x y from hc' x hx y hy).mul_pow, ihx, ihy, one_mul]
  | inv x hx ihx => rw [inv_pow, ihx, inv_one]

end

section

open Subgroup
variable {E : Type} [Group E]

theorem conj_eqOn_of_closure_pair {Q : Subgroup E} {s u a b : E}
    (hQ : Q = Subgroup.closure ({a, b} : Set E))
    (ha : s * a * s⁻¹ = u * a * u⁻¹) (hb : s * b * s⁻¹ = u * b * u⁻¹) :
    ∀ x ∈ Q, s * x * s⁻¹ = u * x * u⁻¹ := by
  have hf : Set.EqOn ((MulAut.conj s).toMonoidHom) ((MulAut.conj u).toMonoidHom)
      ({a, b} : Set E) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using ha
    · simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using hb
  have h2 := MonoidHom.eqOn_closure hf
  intro x hx
  have hx' : x ∈ Subgroup.closure ({a, b} : Set E) := hQ ▸ hx
  simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using h2 hx'

end

section

open Subgroup
variable {G : Type} [Group G]

theorem closure_triple_swap (x y z : G) : closure {x, y, z} = closure {x, z, y} := by
  congr 1
  ext w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma s11s_mem_closure_pair_inv {u w : G} (hu : u * u = 1) (hw : w * w = 1) {x : G}
    (hx : x ∈ Subgroup.closure ({u, w} : Set G)) :
    ∃ k : ℤ, x = (u * w) ^ k ∨ x = (u * w) ^ k * u := by
  have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_left hu
  have hwinv : w⁻¹ = w := inv_eq_of_mul_eq_one_left hw
  have hconj : ∀ b : ℤ, u * (u * w) ^ b = (u * w) ^ (-b) * u := by
    intro b
    have h1 : u * (u * w) * u⁻¹ = (u * w)⁻¹ := by
      rw [huinv, mul_inv_rev, huinv, hwinv, ← mul_assoc, hu, one_mul]
    have h2 : u * (u * w) ^ b * u⁻¹ = (u * w) ^ (-b) := by
      rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, h1, inv_zpow']
    calc u * (u * w) ^ b = u * (u * w) ^ b * u⁻¹ * u := by group
      _ = (u * w) ^ (-b) * u := by rw [h2]
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ⟨0, Or.inr (by simp)⟩
    · refine ⟨-1, Or.inr ?_⟩
      rw [zpow_neg_one, mul_inv_rev, huinv, hwinv, mul_assoc, hu, mul_one]
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, ha | ha⟩ := hy <;> obtain ⟨b, hb | hb⟩ := hz <;> subst ha <;> subst hb
    · exact ⟨a + b, Or.inl (zpow_add _ _ _).symm⟩
    · exact ⟨a + b, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · refine ⟨a - b, Or.inr ?_⟩
      rw [mul_assoc, hconj, ← mul_assoc, ← zpow_add, sub_eq_add_neg]
    · refine ⟨a - b, Or.inl ?_⟩
      rw [mul_assoc, ← mul_assoc u, hconj, mul_assoc, hu, mul_one, ← zpow_add, sub_eq_add_neg]
  | inv y _ hy =>
    obtain ⟨a, ha | ha⟩ := hy <;> subst ha
    · exact ⟨-a, Or.inl (zpow_neg _ _).symm⟩
    · refine ⟨a, Or.inr ?_⟩
      rw [mul_inv_rev, huinv, ← zpow_neg, hconj, neg_neg]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem fail614_le_normalizer_inf {B S T : Subgroup G}
    (hBT : B ≤ normalizer (T : Set G)) (hBS : B ≤ normalizer (S : Set G)) :
    B ≤ normalizer ((T ⊓ normalizer (S : Set G) : Subgroup G) : Set G) :=
  (le_inf hBT (hBS.trans le_normalizer)).trans inf_normalizer_le_normalizer_inf

end

section

open Subgroup
variable {S : Type*} [Group S]

theorem pow_two_eq_one_of_mem_closure {X : Set S} (hcomm : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x)
    (hsq : ∀ x ∈ X, x ^ 2 = 1) {t : S} (ht : t ∈ closure X) : t ^ 2 = 1 := by
  have hX : X ⊆ centralizer X := fun x hx y hy => (hcomm y hy x hx)
  have hle : closure X ≤ centralizer X :=
    (closure_le_centralizer_centralizer X).trans (centralizer_le hX)
  have hcc : ∀ s ∈ closure X, ∀ t ∈ closure X, s * t = t * s := by
    intro s hs t ht
    have : s ∈ centralizer (closure X : Set S) := by
      rw [centralizer_closure]
      exact hle hs
    exact (mem_centralizer_iff.1 this t ht).symm
  induction ht using Subgroup.closure_induction with
  | mem x hx => exact hsq x hx
  | one => simp
  | mul a b ha hb iha ihb =>
    have hab := hcc b hb a ha
    calc (a * b) ^ 2 = a * (b * a) * b := by rw [pow_two]; simp only [mul_assoc]
      _ = a * (a * b) * b := by rw [hab]
      _ = a ^ 2 * b ^ 2 := by rw [pow_two, pow_two]; simp only [mul_assoc]
      _ = 1 := by rw [iha, ihb, mul_one]
  | inv a ha iha =>
    rw [inv_pow, iha, inv_one]

end

section

open Subgroup
variable {X : Type} [Group X] {S₁ : Subgroup X} {S₂ : Subgroup X}

end

section

open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G]

theorem res822_closure_conj {S : Set G} {m : G} (hS : ∀ x ∈ S, m * x * m⁻¹ ∈ S) (y : G)
    (hy : y ∈ Subgroup.closure S) : m * y * m⁻¹ ∈ Subgroup.closure S := by
  have hle : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj m).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure (hS x hx)
  exact hle hy

end

section

open scoped Pointwise
open Subgroup
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
theorem u4x_top_le_normalizer {H : Subgroup Q} (hN : H.Normal) : ⊤ ≤ normalizer (H : Set Q) :=
  fun g _ => Subgroup.mem_normalizer_iff.2 fun h =>
    ⟨fun hh => hN.conj_mem h hh g, fun hh => by simpa [mul_assoc] using hN.conj_mem _ hh g⁻¹⟩

end

section

open scoped Pointwise
variable {G : Type} [Group G]

set_option linter.unusedSectionVars false in
theorem eq_left_of_mul_eq {A B : Subgroup G} (hAB : A ⊓ B = ⊥) {x₁ x₂ y₁ y₂ : G}
    (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B) (h : x₁ * y₁ = x₂ * y₂) :
    x₁ = x₂ := by
  have e : x₂⁻¹ * x₁ = y₂ * y₁⁻¹ := by
    calc x₂⁻¹ * x₁ = x₂⁻¹ * (x₁ * y₁) * y₁⁻¹ := by group
      _ = x₂⁻¹ * (x₂ * y₂) * y₁⁻¹ := by rw [h]
      _ = y₂ * y₁⁻¹ := by group
  have hmem : x₂⁻¹ * x₁ ∈ A ⊓ B := by
    refine ⟨A.mul_mem (A.inv_mem hx₂) hx₁, ?_⟩
    rw [e]
    exact B.mul_mem hy₂ (B.inv_mem hy₁)
  rw [hAB, Subgroup.mem_bot] at hmem
  calc x₁ = x₂ * (x₂⁻¹ * x₁) := by group
    _ = x₂ := by rw [hmem, mul_one]

end

section

open scoped Pointwise IsMulCommutative
open Subgroup
variable {V : Type*} [Group V] {V₁ : Subgroup V} {V₂ : Subgroup V}

lemma left_eq_of_mul_eq_mul (hinf : V₁ ⊓ V₂ = ⊥) {a a' b b' : V}
    (ha : a ∈ V₁) (ha' : a' ∈ V₁) (hb : b ∈ V₂) (hb' : b' ∈ V₂)
    (heq : a * b = a' * b') : a = a' := by
  have h : b * b'⁻¹ = a⁻¹ * a' := by
    have h1 : a⁻¹ * (a * b) * b'⁻¹ = a⁻¹ * (a' * b') * b'⁻¹ := by rw [heq]
    have h2 : a⁻¹ * (a * b) * b'⁻¹ = b * b'⁻¹ := by group
    have h3 : a⁻¹ * (a' * b') * b'⁻¹ = a⁻¹ * a' := by
      group
    rw [← h2, h1, h3]
  have hmem₁ : a⁻¹ * a' ∈ V₁ := V₁.mul_mem (V₁.inv_mem ha) ha'
  have hmem₂ : b * b'⁻¹ ∈ V₂ := V₂.mul_mem hb (V₂.inv_mem hb')
  have hbot : a⁻¹ * a' ∈ (⊥ : Subgroup V) := by
    rw [← hinf]
    exact ⟨hmem₁, h ▸ hmem₂⟩
  have hone : a⁻¹ * a' = 1 := by simpa using hbot
  exact eq_of_inv_mul_eq_one hone

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

lemma fzl59c_conj_closure {S : Set G} {K : Subgroup G} {x : G}
    (hgen : ∀ y ∈ S, x * y * x⁻¹ ∈ K) :
    ∀ c ∈ Subgroup.closure S, x * c * x⁻¹ ∈ K := by
  have hle : Subgroup.closure S ≤ K.comap (MulAut.conj x).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro y hy
    exact Subgroup.mem_comap.mpr (show x * y * x⁻¹ ∈ K from hgen y hy)
  intro c hc
  exact Subgroup.mem_comap.mp (hle hc)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma eq_of_mul_eq_mul_of_inf_bot {A B : Subgroup G} (hinf : A ⊓ B = ⊥)
    {a1 a2 b1 b2 : G} (ha1 : a1 ∈ A) (hb1 : b1 ∈ B) (ha2 : a2 ∈ A) (hb2 : b2 ∈ B)
    (h : a1 * b1 = a2 * b2) : a1 = a2 ∧ b1 = b2 := by
  have h' : a2⁻¹ * a1 = b2 * b1⁻¹ := by
    calc a2⁻¹ * a1 = a2⁻¹ * (a1 * b1) * b1⁻¹ := by group
      _ = a2⁻¹ * (a2 * b2) * b1⁻¹ := by rw [h]
      _ = b2 * b1⁻¹ := by group
  have hmem : a2⁻¹ * a1 ∈ A ⊓ B :=
    ⟨A.mul_mem (A.inv_mem ha2) ha1, h'.symm ▸ B.mul_mem hb2 (B.inv_mem hb1)⟩
  rw [hinf, Subgroup.mem_bot] at hmem
  have ha : a1 = a2 := by
    calc a1 = a2 * (a2⁻¹ * a1) := by group
      _ = a2 := by rw [hmem, mul_one]
  have hb : b1 = b2 := by
    rw [ha] at h
    exact mul_left_cancel h
  exact ⟨ha, hb⟩

end

section

open scoped commutatorElement
open Subgroup
variable {H : Type} [Group H] [Finite H] {y : H}

omit [Finite H] in
theorem m11_mem_closure_pair_iff {a b x : H} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) :
    x ∈ Subgroup.closure ({a, b} : Set H) ↔ x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  have ha' : ∀ y, a * (a * y) = y := fun y => by rw [← mul_assoc, ha, one_mul]
  have hba : ∀ y, b * (a * y) = a * (b * y) := fun y => by rw [← mul_assoc, ← hab, mul_assoc]
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | one => exact Or.inl rfl
    | mul x y _ _ hx hy =>
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [mul_assoc, ha, hb, ha', hba, hab.symm, mul_one, one_mul, true_or, or_true]
    | inv x _ hx =>
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp only [inv_one, hai, hbi, mul_inv_rev, hab.symm, true_or, or_true]
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · exact mul_mem (subset_closure (by simp)) (subset_closure (by simp))

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G] {W₁ : Subgroup G} {W₂ : Subgroup G}

omit [Finite G] in
theorem mul_eq_mul_iff {W₁ W₂ : Subgroup G} (hinf : W₁ ⊓ W₂ = ⊥)
    {a₁ a₂ b₁ b₂ : G} (ha₁ : a₁ ∈ W₁) (ha₂ : a₂ ∈ W₂) (hb₁ : b₁ ∈ W₁) (hb₂ : b₂ ∈ W₂) :
    a₁ * a₂ = b₁ * b₂ ↔ a₁ = b₁ ∧ a₂ = b₂ := by
  constructor
  · intro h
    have hmem : b₁⁻¹ * a₁ = b₂ * a₂⁻¹ := by
      calc b₁⁻¹ * a₁ = b₁⁻¹ * (a₁ * a₂) * a₂⁻¹ := by group
        _ = b₁⁻¹ * (b₁ * b₂) * a₂⁻¹ := by rw [h]
        _ = b₂ * a₂⁻¹ := by group
    have h1 : b₁⁻¹ * a₁ ∈ W₁ := W₁.mul_mem (W₁.inv_mem hb₁) ha₁
    have h2 : b₂ * a₂⁻¹ ∈ W₂ := W₂.mul_mem hb₂ (W₂.inv_mem ha₂)
    have hbot : b₁⁻¹ * a₁ = 1 := by
      have : b₁⁻¹ * a₁ ∈ W₁ ⊓ W₂ := ⟨h1, by rw [hmem]; exact h2⟩
      rw [hinf] at this
      exact Subgroup.mem_bot.mp this
    have ha₁eq : a₁ = b₁ := by
      have h' : b₁ * (b₁⁻¹ * a₁) = b₁ * 1 := congrArg (fun t => b₁ * t) hbot
      calc a₁ = b₁ * (b₁⁻¹ * a₁) := by group
        _ = b₁ * 1 := h'
        _ = b₁ := by rw [mul_one]
    have h2' : a₁ * a₂ = a₁ * b₂ := by rw [h, ha₁eq]
    exact ⟨ha₁eq, mul_left_cancel h2'⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end

section

variable {G : Type u} [Group G]

theorem closure_pair_subtype_eq_top {U : Subgroup G} {x y : G} (hx : x ∈ U) (hy : y ∈ U)
    (hcl : Subgroup.closure {x, y} = U) :
    Subgroup.closure {(⟨x, hx⟩ : U), ⟨y, hy⟩} = ⊤ := by
  apply Subgroup.map_injective U.subtype_injective
  rw [MonoidHom.map_closure, Set.image_pair, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact hcl

end

section

variable {G : Type*} [Group G]

end

section

variable {Q : Type*} [Group Q]

theorem eq_one_or_eq_of_mem_closure_single {d : Q} (h2 : d * d = 1) {x : Q}
    (hx : x ∈ Subgroup.closure ({d} : Set Q)) : x = 1 ∨ x = d := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact Or.inr (Set.mem_singleton_iff.mp hx)
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (by rw [hx, hy, one_mul])
    · exact Or.inr (by rw [hx, hy, one_mul])
    · exact Or.inr (by rw [hx, hy, mul_one])
    · exact Or.inl (by rw [hx, hy, h2])
  | inv x _ hx =>
    rcases hx with hx | hx
    · exact Or.inl (by rw [hx, inv_one])
    · exact Or.inr (by rw [hx, inv_eq_of_mul_eq_one_right h2])

end

end

end CFSG

end

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155L143
variable {S : Type*} [Group S]

public theorem closure_pow_three {T : Set S} (hT : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hT3 : ∀ a ∈ T, a ^ 3 = 1) {e : S} (he : e ∈ Subgroup.closure T) : e ^ 3 = 1 := by
  induction he using Subgroup.closure_induction with
  | mem a ha => exact hT3 a ha
  | one => exact one_pow 3
  | mul a b ha hb iha ihb =>
    rw [Commute.mul_pow (closure_comm hT ha hb) 3, iha, ihb, one_mul]
  | inv a _ iha => rw [inv_pow, iha, inv_one]

end CFSG.RankThree.PartTwo.Sec15.Sylow155L143

namespace CFSG.Monster.B.GSide
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem natCard_closure_pair {a b : G} (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hne : a ≠ b) :
    Nat.card (Subgroup.closure ({a, b} : Set G)) = 4 := by
  have hab1 : a * b ≠ 1 := fun h => hne (by
    rw [mul_eq_one_iff_eq_inv] at h
    rw [h, inv_eq_of_mul_eq_one_right hb])
  have hab2 : a * b ≠ a := fun h => hb1 (by simpa using h)
  have hab3 : a * b ≠ b := fun h => ha1 (by simpa using h)
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, coe_closure_pair ha hb hab,
    Set.ncard_insert_of_notMem (by simp [ha1.symm, hb1.symm, hab1.symm]),
    Set.ncard_insert_of_notMem (by simp [hne, hab2.symm]),
    Set.ncard_insert_of_notMem (by simp [hab3.symm]), Set.ncard_singleton]

end CFSG.Monster.B.GSide
