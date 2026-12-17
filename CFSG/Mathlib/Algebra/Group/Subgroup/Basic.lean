module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.Algebra.Group.Subgroup.Map
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.BasicAux
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Subtype.Basic
public import Init.Data.Zero
public import Init.GetElem
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.SizeOf
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Tactic.NormNum.NatFactorial
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Subgroup.Basic`

Lemmas about notions from `Mathlib.Algebra.Group.Subgroup.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u v

namespace CFSG

theorem burnsideF411a_map_map_congr {G H : Type*} [Group G] [Group H] (χ : G ≃* H)
    (φ : MulAut G) (L : Subgroup G) :
    (L.map χ.toMonoidHom).map (MulAut.congr χ φ).toMonoidHom =
      (L.map φ.toMonoidHom).map χ.toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  exact MonoidHom.ext fun x => by simp [MulAut.congr_apply]

theorem burnsideJ4NP_normalizer_map_conj {G : Type*} [Group G] (X : Subgroup G) (c : G) :
    Subgroup.normalizer ((X.map (MulAut.conj c).toMonoidHom : Subgroup G) : Set G) =
      (Subgroup.normalizer (X : Set G)).map (MulAut.conj c).toMonoidHom :=
  (Subgroup.map_equiv_normalizer_eq X (MulAut.conj c)).symm

theorem characteristic_map_mem {G : Type*} [Group G] (H : Subgroup G) [H.Characteristic]
    (β : MulAut G) {s : G} (hs : s ∈ H) : β s ∈ H :=
  (Subgroup.characteristic_iff_map_le.mp inferInstance β)
    (Subgroup.mem_map_of_mem β.toMonoidHom hs)

theorem characteristic_map_mulEquiv {A B : Type*} [Group A] [Group B] {K : Subgroup A}
    (hK : K.Characteristic) (e : A ≃* B) : (K.map e.toMonoidHom).Characteristic := by
  refine Subgroup.characteristic_iff_map_eq.mpr fun φ => ?_
  have h := Subgroup.characteristic_iff_map_eq.mp hK ((e.trans φ).trans e.symm)
  rw [Subgroup.map_map]
  calc K.map (φ.toMonoidHom.comp e.toMonoidHom)
      = (K.map ((e.trans φ).trans e.symm).toMonoidHom).map e.toMonoidHom := by
        rw [Subgroup.map_map]; congr 1; ext x; simp
    _ = K.map e.toMonoidHom := by rw [h]

theorem closure_centralizers_eq_top_of_map_conj {G : Type*} [Group G] (g : G) (E : Subgroup G)
    (h : Subgroup.closure {k | ∃ x ∈ E.map (MulAut.conj g).toMonoidHom, x ≠ 1 ∧ Commute k x} = ⊤) :
    Subgroup.closure {k | ∃ x ∈ E, x ≠ 1 ∧ Commute k x} = ⊤ := by
  set φ : G →* G := (MulAut.conj g).toMonoidHom with hφ
  have himg : {k | ∃ x ∈ E.map φ, x ≠ 1 ∧ Commute k x} =
      φ '' {k | ∃ x ∈ E, x ≠ 1 ∧ Commute k x} := by
    ext k
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hx1, hkx⟩
      refine ⟨g⁻¹ * k * g, ⟨x, hx, fun h => hx1 (by rw [h, map_one]), ?_⟩, ?_⟩
      · have h := hkx.map (MulAut.conj g⁻¹).toMonoidHom
        simpa [hφ, MulAut.conj_apply, mul_assoc] using h
      · simp [hφ, MulAut.conj_apply, mul_assoc]
    · rintro ⟨k', ⟨x, hx, hx1, hkx⟩, rfl⟩
      refine ⟨φ x, ⟨x, hx, rfl⟩, fun h => hx1 ?_, hkx.map φ⟩
      exact (MulAut.conj g).injective (h.trans (map_one φ).symm)
  rw [himg, ← MonoidHom.map_closure] at h
  rw [eq_top_iff]
  intro k _
  have hk : φ k ∈ (Subgroup.closure {k | ∃ x ∈ E, x ≠ 1 ∧ Commute k x}).map φ := by
    rw [h]
    exact Subgroup.mem_top _
  obtain ⟨k', hk', hkk⟩ := hk
  rwa [(MulAut.conj g).injective hkk] at hk'

theorem commutator_mem_inn_of_mulEquiv {J P : Type*} [Group J] [Group P] (e : J ≃* P)
    (hP : ∀ α β : MulAut P, α * β * α⁻¹ * β⁻¹ ∈ (MulAut.conj : P →* MulAut P).range)
    (α β : MulAut J) : α * β * α⁻¹ * β⁻¹ ∈ (MulAut.conj : J →* MulAut J).range := by
  have h1 := hP (MulAut.congr e α) (MulAut.congr e β)
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at h1
  obtain ⟨p, hp⟩ := h1
  refine ⟨e.symm p, ?_⟩
  ext j
  have h2 := congrArg (fun φ : MulAut P => e.symm (φ (e j))) hp
  simp only [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulAut.conj_apply] at h2
  rw [MulAut.conj_apply, ← h2, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply]

theorem compT_map_conj_eq_self {Γ : Type*} [Group Γ] {A : Subgroup Γ} {z : Γ}
    (h : ∀ l ∈ A, z * l = l * z) : A.map (MulAut.conj z).toMonoidHom = A := by
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    have h1 : z * l * z⁻¹ = l := by rw [h l hl]; group
    show z * l * z⁻¹ ∈ A
    rw [h1]
    exact hl
  · intro hx
    refine ⟨x, hx, ?_⟩
    show z * x * z⁻¹ = x
    rw [h x hx]
    group

theorem congr_mem_range_conj_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) (β : MulAut G) :
    MulAut.congr e β ∈ (MulAut.conj : H →* MulAut H).range ↔
      β ∈ (MulAut.conj : G →* MulAut G).range := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, MulEquiv.ext fun g => e.injective ?_⟩
    have h1 := congrArg (fun γ : MulAut H => γ (e g)) hy
    simp only [MulAut.conj_apply, MulAut.congr_apply] at h1
    simp [MulAut.conj_apply, h1]
  · rintro ⟨y, rfl⟩
    refine ⟨e y, MulEquiv.ext fun g => ?_⟩
    simp [MulAut.conj_apply, MulAut.congr_apply]

theorem congr_mem_range_iff {A B : Type} [Group A] [Group B] (e : A ≃* B) (α : MulAut A) :
    MulAut.congr e α ∈ (MulAut.conj : B →* MulAut B).range ↔
      α ∈ (MulAut.conj : A →* MulAut A).range := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, MulEquiv.ext fun x => ?_⟩
    have := congrArg (fun φ : MulAut B => e.symm (φ (e x))) hy
    simpa [MulAut.congr_apply, MulAut.conj_apply] using this
  · rintro ⟨g, rfl⟩
    refine ⟨e g, MulEquiv.ext fun x => ?_⟩
    simp [MulAut.congr_apply, MulAut.conj_apply]

theorem conj_mem_of_map_conj {G : Type*} [Group G] {A B : Subgroup G} {g : G}
    (h : A.map (MulAut.conj g).toMonoidHom = B) {y : G} (hy : y ∈ B) : g⁻¹ * y * g ∈ A := by
  rw [← h] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simpa [MulAut.conj_apply, mul_assoc] using hx

theorem conj_mem_of_map_conj_eq_swapRow {G : Type*} [Group G] {H H' : Subgroup G} {g : G}
    (e : H.map (MulAut.conj g).toMonoidHom = H') {x : G} (hx : x ∈ H) : g * x * g⁻¹ ∈ H' :=
  e ▸ ⟨x, hx, rfl⟩

theorem conjg_one {G : Type*} [Group G] (H : Subgroup G) :
    H.map (MulAut.conj (1 : G)⁻¹).toMonoidHom = H := by
  ext x
  simp

theorem conjugatesOfSet_eq_iUnion {G : Type*} [Group G] (S : Set G) :
    Group.conjugatesOfSet S = ⋃ g : G, (fun x => g⁻¹ * x * g) '' S := by
  ext x
  simp only [Group.mem_conjugatesOfSet_iff, Set.mem_iUnion, Set.mem_image, isConj_iff]
  constructor
  · rintro ⟨a, ha, c, rfl⟩
    exact ⟨c⁻¹, a, ha, by group⟩
  · rintro ⟨g, a, ha, rfl⟩
    exact ⟨a, ha, g⁻¹, by group⟩

theorem ct2_map_map {G : Type*} [Group G] (g h : G) (S : Subgroup G) :
    (S.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      S.map (MulAut.conj (g * h)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

theorem eq_map_conj_inv_of_map_conj_eq {H : Type*} [Group H] {A U : Subgroup H} {g : H}
    (h : A.map (MulAut.conj g).toMonoidHom = U) : A = U.map (MulAut.conj g⁻¹).toMonoidHom := by
  rw [← h, Subgroup.map_map]
  conv_lhs => rw [← Subgroup.map_id A]
  congr 1
  refine MonoidHom.ext fun x => ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MonoidHom.id_apply]
  group

theorem eq_one_of_commute_of_irr {V : Type} [CommGroup V] (hV : ∀ v : V, v ^ 2 = 1)
    {L : Subgroup (MulAut V)}
    (hirr : ∀ J : Subgroup V, (∀ l ∈ L, ∀ v ∈ J, l v ∈ J) → J = ⊥ ∨ J = ⊤)
    {a : MulAut V} (ha2 : a ^ 2 = 1) (hcomm : ∀ l ∈ L, a * l = l * a) : a = 1 := by
  let C : Subgroup V :=
    { carrier := {v | a v = v}
      one_mem' := map_one a
      mul_mem' := fun {x y} hx hy => by
        show a (x * y) = x * y
        rw [map_mul, show a x = x from hx, show a y = y from hy]
      inv_mem' := fun {x} hx => by
        show a x⁻¹ = x⁻¹
        rw [map_inv, show a x = x from hx] }
  have hinv : ∀ l ∈ L, ∀ v ∈ C, l v ∈ C := by
    intro l hl v hv
    show a (l v) = l v
    have h1 : a (l v) = l (a v) := by
      have := congrArg (fun f : MulAut V => f v) (hcomm l hl)
      simpa [MulAut.mul_apply] using this
    rw [h1, show a v = v from hv]
  have hinvol : ∀ v : V, a (a v) = v := by
    intro v
    have : (a * a) v = v := by rw [← pow_two, ha2]; rfl
    simpa [MulAut.mul_apply] using this
  have hsq : ∀ w : V, w⁻¹ = w := fun w =>
    inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hV w)
  rcases hirr C hinv with hC | hC
  · refine MulEquiv.ext fun v => ?_
    have hmem : a v * v⁻¹ ∈ C := by
      show a (a v * v⁻¹) = a v * v⁻¹
      rw [map_mul, map_inv, hinvol, hsq (a v), hsq v, mul_comm]
    rw [hC, Subgroup.mem_bot, mul_inv_eq_one] at hmem
    exact hmem
  · refine MulEquiv.ext fun v => ?_
    have hv : v ∈ C := by rw [hC]; trivial
    exact hv

theorem exists_aut_of_ker {K M : Type*} [Group K] [Group M] (ψ : K →* M) (hψ : Function.Surjective ψ)
    (φ : MulAut K) (hφ : ψ.ker.map φ.toMonoidHom = ψ.ker) :
    ∃ α : MulAut M, ∀ k : K, α (ψ k) = ψ (φ k) := by
  let e : K ⧸ ψ.ker ≃* M := QuotientGroup.quotientKerEquivOfSurjective ψ hψ
  let f : (K ⧸ ψ.ker) ≃* (K ⧸ ψ.ker) := QuotientGroup.congr ψ.ker ψ.ker φ hφ
  refine ⟨e.symm.trans (f.trans e), fun k => ?_⟩
  have h1 : e.symm (ψ k) = (k : K ⧸ ψ.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  show e (f (e.symm (ψ k))) = ψ (φ k)
  rw [h1]
  rfl

theorem exists_centralizing_pGroup_aux_conjAut_pow {Y : Type} [Group Y] {K : Subgroup Y} {y : Y}
    {α : MulAut ↥K} (hα : ∀ k : ↥K, ((α k : ↥K) : Y) = y * (k : Y) * y⁻¹) (n : ℕ) (k : ↥K) :
    (((α ^ n) k : ↥K) : Y) = y ^ n * (k : Y) * (y ^ n)⁻¹ := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MulAut.mul_apply, ih, hα, pow_succ, mul_inv_rev]
    group

theorem ffTorus_mem_map_conj_iff {G : Type*} [Group G] (H : Subgroup G) (g x : G) :
    x ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

theorem gamma_le_of_le_lift_aux_mem_map_conj {N : Type} [Group N] (K : Subgroup N) (a x : N) :
    x ∈ K.map (MulAut.conj a).toMonoidHom ↔ a⁻¹ * x * a ∈ K := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

theorem getD_one_mem_of {H : Subgroup (Equiv.Perm (Fin 2300))} {l : List (Equiv.Perm (Fin 2300))}
    (hl : ∀ g ∈ l, g ∈ H) (i : ℕ) : l.getD i 1 ∈ H := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact H.one_mem
  | some g => exact hl g (List.mem_of_getElem? h)

theorem ggInn_normal (M : Type) [Group M] : ((MulAut.conj : M →* MulAut M).range).Normal := by
  refine ⟨fun a ha β => ?_⟩
  obtain ⟨l, rfl⟩ := ha
  refine ⟨β l, ?_⟩
  ext x
  simp [MulAut.conj_apply]

theorem inv_mul_mem_normalizer_of_map_conjHom_eq {Y : Type*} [Group Y] {L : Subgroup Y} {a b : Y}
    (h : L.map (MulAut.conj a).toMonoidHom = L.map (MulAut.conj b).toMonoidHom) :
    a⁻¹ * b ∈ Subgroup.normalizer (L : Set Y) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have e : ∀ c d : Y, (L.map (MulAut.conj d).toMonoidHom).map (MulAut.conj c).toMonoidHom =
      L.map (MulAut.conj (c * d)).toMonoidHom := by
    intro c d
    rw [Subgroup.map_map]
    congr 1
    ext x
    simp [MulAut.conj_apply, mul_assoc]
  change L.map (MulAut.conj (a⁻¹ * b)).toMonoidHom = L
  rw [← e, ← h, e, inv_mul_cancel]
  ext x
  simp

theorem inv_mul_mem_normalizer_of_map_eq {X : Type*} [Group X] {J : Subgroup X} {m m' : X}
    (hmm : J.map (MulAut.conj m).toMonoidHom = J.map (MulAut.conj m').toMonoidHom) :
    m'⁻¹ * m ∈ Subgroup.normalizer (J : Set X) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have h1 : m * x * m⁻¹ ∈ J.map (MulAut.conj m').toMonoidHom :=
      hmm ▸ Subgroup.mem_map_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp h1
    have : m'⁻¹ * m * x * (m'⁻¹ * m)⁻¹ = y := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyx
      rw [show y = m'⁻¹ * (m' * y * m'⁻¹) * m' by group, hyx]
      group
    rw [this]
    exact hy
  · intro hx
    have h1 : m' * (m'⁻¹ * m * x * (m'⁻¹ * m)⁻¹) * m'⁻¹ ∈ J.map (MulAut.conj m).toMonoidHom :=
      hmm.symm ▸ Subgroup.mem_map_of_mem (MulAut.conj m').toMonoidHom hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp h1
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyx
    have : x = y := by
      have h2 : m * y * m⁻¹ = m * x * m⁻¹ := by rw [hyx]; group
      exact (mul_left_cancel (mul_right_cancel h2)).symm
    rw [this]
    exact hy

theorem k2_mem_normalizer_map_conj {Q : Type} [Group Q] {A : Subgroup Q} {s : Q} (g : Q)
    (hs : s ∈ Subgroup.normalizer (A : Set Q)) :
    g * s * g⁻¹ ∈
      Subgroup.normalizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup Q) : Set Q) := by
  rw [Subgroup.mem_normalizer_iff]
  intro z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨s * x * s⁻¹, (Subgroup.mem_normalizer_iff.mp hs x).mp hx, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  · rintro ⟨x, hx, hxe⟩
    refine ⟨s⁻¹ * x * s, (Subgroup.mem_normalizer_iff''.mp hs x).mp hx, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hxe ⊢
    have : z = (g * s * g⁻¹)⁻¹ * (g * x * g⁻¹) * (g * s * g⁻¹) := by
      rw [hxe]
      group
    rw [this]
    group

theorem l31_mem_conjMap_iff {G : Type} [Group G] (c : G) (K : Subgroup G) (y : G) :
    y ∈ K.map (MulAut.conj c⁻¹).toMonoidHom ↔ ∃ x ∈ K, y = c⁻¹ * x * c := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩

theorem le_normalizer_of_pair_char {X : Type} [Group X] {T K : Subgroup X} (hKT : K ≤ T)
    (hc : (K.subgroupOf T).Characteristic) : T ≤ Subgroup.normalizer (K : Set X) := by
  have key : ∀ t ∈ T, ∀ k ∈ K, t * k * t⁻¹ ∈ K := by
    intro t ht k hk
    have h := Subgroup.characteristic_iff_le_comap.mp hc (MulAut.conj (⟨t, ht⟩ : ↥T))
      (show (⟨k, hKT hk⟩ : ↥T) ∈ K.subgroupOf T from hk)
    have h' : (MulAut.conj (⟨t, ht⟩ : ↥T)) ⟨k, hKT hk⟩ ∈ K.subgroupOf T := h
    simpa using Subgroup.mem_subgroupOf.mp h'
  intro t ht
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨fun hy => key t ht y hy, fun hy => ?_⟩
  have := key t⁻¹ (T.inv_mem ht) _ hy
  simpa [mul_assoc] using this

theorem liftOfSurjective_apply' {G H K : Type*} [Group G] [Group H] [Group K] (f : G →* H)
    (hf : Function.Surjective f) (g : G →* K) (hg : f.ker ≤ g.ker) (x : G) :
    (MonoidHom.liftOfSurjective f hf ⟨g, hg⟩) (f x) = g x := by
  simp [MonoidHom.liftOfSurjective]

open Subgroup in
theorem linodd_mem_normalizer_of_map_eq {G : Type*} [Group G] {n : G} {A : Subgroup G}
    (h : A.map (MulAut.conj n).toMonoidHom = A) : n ∈ normalizer (A : Set G) := by
  rw [mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have : n * x * n⁻¹ ∈ A.map (MulAut.conj n).toMonoidHom :=
      ⟨x, hx, by simp [MulAut.conj_apply]⟩
    rwa [h] at this
  · intro hx
    rw [← h] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := by simpa [MulAut.conj_apply] using hyx
    rwa [← this]

theorem mag568_conj_mem_normalizer_map {G : Type*} [Group G] {Q : Subgroup G} {g : G} (γ : G)
    (hg : g ∈ Subgroup.normalizer (Q : Set G)) :
    γ * g * γ⁻¹ ∈ Subgroup.normalizer
      ((Q.map (MulAut.conj γ).toMonoidHom : Subgroup G) : Set G) := by
  have key : ∀ y, y ∈ Q.map (MulAut.conj γ).toMonoidHom ↔ γ⁻¹ * y * γ ∈ Q := by
    intro y
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  rw [Subgroup.mem_normalizer_iff] at hg ⊢
  intro x
  rw [key, key]
  have := hg (γ⁻¹ * x * γ)
  have e : γ⁻¹ * (γ * g * γ⁻¹ * x * (γ * g * γ⁻¹)⁻¹) * γ = g * (γ⁻¹ * x * γ) * g⁻¹ := by group
  rw [e]
  exact this

theorem map_aut_eq_of_iff {X : Type*} [Group X] {S : Subgroup X} {σ : MulAut X}
    (h : ∀ x, x ∈ S ↔ σ x ∈ S) : S.map σ.toMonoidHom = S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).1 hx
  · intro hy
    refine ⟨σ.symm y, ?_, by simp⟩
    exact (h _).2 (by simpa using hy)

theorem map_coe_mulAut_mul {P : Type*} [Group P] (φ ψ : MulAut P) (H : Subgroup P) :
    H.map ((φ * ψ : MulAut P) : P →* P) = (H.map (ψ : P →* P)).map (φ : P →* P) := by
  rw [Subgroup.map_map]
  rfl

theorem map_comm_equiv {X X' : Type*} [Group X] [Group X'] (e : X ≃* X') (α' : MulAut X')
    (P : Subgroup X) :
    (P.map e.toMonoidHom).map α'.toMonoidHom =
      (P.map (e.trans (α'.trans e.symm)).toMonoidHom).map e.toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp

theorem map_congr_inn {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    (MulAut.conj : A →* MulAut A).range.map (MulAut.congr e).toMonoidHom =
      (MulAut.conj : B →* MulAut B).range := by
  ext φ
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨e a, ?_⟩
    ext x
    simp [MulAut.congr_apply, MulAut.conj_apply]
  · rintro ⟨b, rfl⟩
    refine ⟨MulAut.conj (e.symm b), ⟨e.symm b, rfl⟩, ?_⟩
    ext x
    simp [MulAut.congr_apply, MulAut.conj_apply]

theorem map_congr_symm {W W' : Type} [CommGroup W] [CommGroup W'] (e : W ≃* W')
    (H : Subgroup (MulAut W)) :
    (H.map (MulAut.congr e).toMonoidHom).map (MulAut.congr e.symm).toMonoidHom = H := by
  rw [Subgroup.map_map]
  have : (MulAut.congr e.symm).toMonoidHom.comp (MulAut.congr e).toMonoidHom =
      MonoidHom.id (MulAut W) := by
    ext a v
    simp [MulAut.congr_apply]
  rw [this, Subgroup.map_id]

theorem map_conj_cancel {K : Type} [Group K] (E : Subgroup K) (g : K) :
    (E.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom = E := by
  rw [Subgroup.map_map]
  have : (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom = MonoidHom.id K := by
    ext x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      MonoidHom.id_apply]
    group
  rw [this, Subgroup.map_id]

theorem map_conj_closure_pair {T : Type*} [Group T] (g a b : T) :
    (Subgroup.closure ({a, b} : Set T)).map (MulAut.conj g).toMonoidHom =
      Subgroup.closure ({g * a * g⁻¹, g * b * g⁻¹} : Set T) := by
  rw [MonoidHom.map_closure, Set.image_pair]
  rfl

theorem map_conj_eq_of_forall {G : Type*} [Group G] {P : G} (hP : P * P = 1) {Y : Subgroup G}
    (h : ∀ y ∈ Y, P * y * P⁻¹ ∈ Y) : Y.map (MulAut.conj P).toMonoidHom = Y := by
  have hPinv : P⁻¹ = P := (eq_inv_of_mul_eq_one_left hP).symm
  refine le_antisymm ?_ fun y hy => ⟨P * y * P⁻¹, h y hy, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  · change P * (P * y * P⁻¹) * P⁻¹ = y
    rw [hPinv]
    calc P * (P * y * P) * P = (P * P) * y * (P * P) := by group
      _ = y := by rw [hP, one_mul, mul_one]

theorem map_conj_eq_of_forall_mem {G : Type*} [Group G] (S E : Subgroup G)
    (h : ∀ x ∈ E, ∀ y ∈ S, x * y * x⁻¹ ∈ S) :
    ∀ x ∈ E, S.map (MulAut.conj x).toMonoidHom = S := by
  intro x hx
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact h x hx y hy
  · intro hz
    refine ⟨x⁻¹ * z * x, ?_, ?_⟩
    · simpa using h x⁻¹ (inv_mem hx) z hz
    · simp [MulAut.conj_apply, mul_assoc]

theorem map_conj_eq_of_mem_of_normal {A : Type*} [Group A] {L Y : Subgroup A}
    (hLY : L ≤ Y) (hLn : (L.subgroupOf Y).Normal) {g : A} (hg : g ∈ Y) :
    L.map (MulAut.conj g).toMonoidHom = L := by
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact (Subgroup.normal_subgroupOf_iff hLY).mp hLn y g hy hg
  · intro x hx
    refine ⟨g⁻¹ * x * g, ?_, ?_⟩
    · simpa using (Subgroup.normal_subgroupOf_iff hLY).mp hLn x g⁻¹ hx (Y.inv_mem hg)
    · simp [MulAut.conj_apply, mul_assoc]

theorem map_conj_equiv {A B : Type} [Group A] [Group B] (e : A ≃* B) (a : A) (Z : Subgroup A) :
    (Z.map (MulAut.conj a).toMonoidHom).map e.toMonoidHom =
      (Z.map e.toMonoidHom).map (MulAut.conj (e a)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

theorem map_conj_inv_eq {M : Type*} [Group M] {H J : Subgroup M} {w : M}
    (h : H.map (MulAut.conj w).toMonoidHom = J) :
    J.map (MulAut.conj w⁻¹).toMonoidHom = H := by
  rw [← h, Subgroup.map_map]
  conv_rhs => rw [← Subgroup.map_id H]
  congr 1
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem map_conj_map_conj_inv_self {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    (H.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom = H := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa [mul_assoc] using hy
  · intro hx
    exact ⟨g⁻¹ * x * g, ⟨x, hx, by simp [mul_assoc]⟩, by simp [mul_assoc]⟩

theorem map_conj_map_conj_of_mul_self {H : Type*} [Group H] {τ : H} (hτ : τ * τ = 1) (A : Subgroup H) :
    (A.map (MulAut.conj τ).toMonoidHom).map (MulAut.conj τ).toMonoidHom = A := by
  have hinv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right hτ
  have hcc : (MulAut.conj τ).toMonoidHom.comp (MulAut.conj τ).toMonoidHom = MonoidHom.id H := by
    ext x
    show τ * (τ * x * τ⁻¹) * τ⁻¹ = x
    rw [hinv]
    calc τ * (τ * x * τ) * τ = (τ * τ) * x * (τ * τ) := by group
      _ = x := by rw [hτ]; group
  rw [Subgroup.map_map, hcc, Subgroup.map_id]

theorem map_conj_map_equiv {K L : Type*} [Group K] [Group L] (e : K ≃* L) (S : Subgroup K) (c : K) :
    (S.map (MulAut.conj c).toMonoidHom).map e.toMonoidHom =
      (S.map e.toMonoidHom).map (MulAut.conj (e c)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

theorem map_conj_of_normal {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal) (g : G) :
    N.map (MulAut.conj g).toMonoidHom = N := by
  apply le_antisymm
  · rintro _ ⟨n, hn, rfl⟩
    exact hN.conj_mem n hn g
  · intro n hn
    refine ⟨g⁻¹ * n * g, ?_, ?_⟩
    · simpa using hN.conj_mem n hn g⁻¹
    · simp [mul_assoc]

theorem map_conj_self_of_mem {Γ : Type*} [Group Γ] {H : Subgroup Γ} {x : Γ} (hx : x ∈ H) :
    H.map (MulAut.conj x).toMonoidHom = H := by
  refine le_antisymm ?_ fun y hy => ⟨x⁻¹ * y * x, H.mul_mem (H.mul_mem (H.inv_mem hx) hy) hx, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)
  · simp [MulAut.conj_apply, mul_assoc]

theorem map_eq_of_fix {G : Type*} [Group G] {α : MulAut G} {R : Subgroup G}
    (hfix : ∀ x ∈ R, α x = x) : R.map α.toMonoidHom = R := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change α y ∈ R
    rw [hfix y hy]
    exact hy
  · intro hx
    exact ⟨x, hx, hfix x hx⟩

theorem map_map_congr {Q Q' : Type} [Group Q] [Group Q'] (e : Q ≃* Q') (α : MulAut Q)
    (X : Subgroup Q) :
    (X.map e.toMonoidHom).map (MulAut.congr e α).toMonoidHom =
      (X.map α.toMonoidHom).map e.toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.congr_apply]

theorem map_map_conj_comm {G H : Type*} [Group G] [Group H] (f : G →* H) (g : G) (L : Subgroup G) :
    (L.map (MulAut.conj g).toMonoidHom).map f = (L.map f).map (MulAut.conj (f g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp

theorem map_map_conj_eq_mulAut {G : Type*} [Group G] (α : MulAut G) (x : G) (H : Subgroup G) :
    (H.map (MulAut.conj x).toMonoidHom).map α.toMonoidHom =
      (H.map α.toMonoidHom).map (MulAut.conj (α x)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext h
  simp [map_mul, map_inv]

theorem map_map_conj_hom {S Q : Type} [Group S] [Group Q] (φ : S →* Q) (K : Subgroup S) (s : S) :
    (K.map (MulAut.conj s).toMonoidHom).map φ =
      (K.map φ).map (MulAut.conj (φ s)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

theorem map_map_inv {W : Type} [CommGroup W] (c : MulAut W) (U : Subgroup W) :
    (U.map c.toMonoidHom).map (c⁻¹ : MulAut W).toMonoidHom = U := by
  rw [Subgroup.map_map]
  have h : (c⁻¹ : MulAut W).toMonoidHom.comp c.toMonoidHom = MonoidHom.id W := by
    ext x
    simp
  rw [h, Subgroup.map_id]

theorem map_mem_of_map_eq {Q : Type*} [Group Q] {e : MulAut Q} {K : Subgroup Q}
    (h : K.map e.toMonoidHom = K) {k : Q} (hk : k ∈ K) : e k ∈ K := by
  have : e k ∈ K.map e.toMonoidHom := ⟨k, hk, rfl⟩
  rwa [h] at this

theorem map_mulAut_mul {G : Type*} [Group G] (α β : MulAut G) (H : Subgroup G) :
    H.map (α * β).toMonoidHom = (H.map β.toMonoidHom).map α.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

theorem map_mul_aut {X : Type} [Group X] (a b : MulAut X) (R : Subgroup X) :
    R.map (a * b).toMonoidHom = (R.map b.toMonoidHom).map a.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

theorem map_mul_toMonoidHom {P : Type*} [Group P] (H : Subgroup P) (a b : MulAut P) :
    H.map (a * b).toMonoidHom = (H.map b.toMonoidHom).map a.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

theorem map_subtype_conj {G : Type*} [Group G] {L : Subgroup G} (A : Subgroup L) (g : L) :
    ((A.map (MulAut.conj g).toMonoidHom).map L.subtype : Subgroup G) =
      (A.map L.subtype).map (MulAut.conj (g : G)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

theorem mem_conj_map_iff {G : Type} [Group G] (σ : G) (E : Subgroup G) (y : G) :
    y ∈ E.map (MulAut.conj σ).toMonoidHom ↔ σ⁻¹ * y * σ ∈ E := by
  rw [Subgroup.mem_map_equiv]
  simp [MulAut.conj_symm_apply]

theorem mem_iff_conj_mem_of_map_eq {G : Type*} [Group G] {H H' : Subgroup G} {g : G}
    (h : H.map (MulAut.conj g).toMonoidHom = H') (y : G) : y ∈ H ↔ g * y * g⁻¹ ∈ H' := by
  rw [← h, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  group

theorem mem_iff_of_map_eq {A : Type} [Group A] (P : Subgroup A) (α : MulAut A)
    (h : P.map α.toMonoidHom = P) (x : A) : α x ∈ P ↔ x ∈ P := by
  constructor
  · intro hx
    rw [← h] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    have : z = x := α.injective hzx
    rwa [← this]
  · intro hx
    have : α x ∈ P.map α.toMonoidHom := ⟨x, hx, rfl⟩
    rwa [h] at this

theorem mem_normalizer_of_aN {W : Type} [CommGroup W] {L : Subgroup (MulAut W)}
    {a : MulAut W} (haN : ∀ k ∈ L, a * k * a⁻¹ ∈ L) (ha2 : a ^ 2 = 1) :
    a ∈ Subgroup.normalizer (L : Set (MulAut W)) := by
  have haa : a * a = 1 := by rw [← pow_two]; exact ha2
  have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right haa
  rw [Subgroup.mem_normalizer_iff]
  intro k
  refine ⟨fun hk => haN k hk, fun hk => ?_⟩
  have h1 := haN _ hk
  have e : a * (a * k * a⁻¹) * a⁻¹ = k := by
    rw [hinv]
    calc a * (a * k * a) * a = (a * a) * k * (a * a) := by group
      _ = k := by rw [haa, one_mul, mul_one]
  rwa [e] at h1

theorem mem_normalizer_of_conjg_eq {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (h : H.map (MulAut.conj g⁻¹).toMonoidHom = H) : g ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  calc H.map (MulAut.conj g).toMonoidHom
      = (H.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom := by rw [h]
    _ = H := by
        rw [Subgroup.map_map]
        have hcomp : (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom =
            MonoidHom.id G := by
          ext x
          simp [MulAut.conj_apply, mul_assoc]
        rw [hcomp, Subgroup.map_id]

theorem mem_normalizer_of_map_conj {G : Type*} [Group G] (Q : Subgroup G) (g : G)
    (h : Q.map (MulAut.conj g).toMonoidHom = Q) : g ∈ Subgroup.normalizer (Q : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  conv_rhs => rw [← h]
  rw [Subgroup.mem_map]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = x := (MulAut.conj g).injective hyx
    rwa [← this]

theorem mem_normalizer_of_map_conj_eq' {G : Type*} [Group G] {H : Subgroup G} {x : G}
    (h : H.map (MulAut.conj x).toMonoidHom = H) : x ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff_conj_image_eq]
  have h' := congrArg SetLike.coe h
  rw [Subgroup.coe_map] at h'
  exact h'

theorem mem_of_commute_of_transitive {V : Type*} [Group V] {J : Subgroup (MulAut V)}
    (hJ : ∀ a ∈ J, ∀ b ∈ J, a * b = b * a)
    (htrans : ∀ v w : V, v ≠ 1 → w ≠ 1 → ∃ a ∈ J, a v = w) {g : MulAut V}
    (hg : ∀ a ∈ J, g * a = a * g) : g ∈ J := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : g = 1 := MulEquiv.ext fun v => Subsingleton.elim _ _
    rw [this]
    exact one_mem _
  obtain ⟨v₀, hv₀⟩ := exists_ne (1 : V)
  have hgv : g v₀ ≠ 1 := fun e => hv₀ (by rw [← map_one g] at e; exact g.injective e)
  obtain ⟨a, ha, hav⟩ := htrans v₀ (g v₀) hv₀ hgv
  have hb : a⁻¹ * g = 1 := by
    ext v
    rw [MulAut.one_apply]
    by_cases hv : v = 1
    · rw [hv, map_one]
    obtain ⟨c, hc, rfl⟩ := htrans v₀ v hv₀ hv
    have h1 : (a⁻¹ * g) * c = c * (a⁻¹ * g) := by
      rw [mul_assoc, hg c hc, ← mul_assoc, ← mul_assoc]
      congr 1
      have := hJ a ha c hc
      calc a⁻¹ * c = a⁻¹ * (c * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * c) * a⁻¹ := by rw [this]
        _ = c * a⁻¹ := by group
    have h2 : (a⁻¹ * g) v₀ = v₀ := by
      rw [MulAut.mul_apply, ← hav, ← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]
    rw [← MulAut.mul_apply, h1, MulAut.mul_apply, h2]
  rw [inv_mul_eq_one] at hb
  rw [← hb]
  exact ha

theorem mem_range_conj_of_congr {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) {α : MulAut X}
    (h : MulAut.congr e α ∈ (MulAut.conj : Y →* MulAut Y).range) :
    α ∈ (MulAut.conj : X →* MulAut X).range := by
  obtain ⟨y, hy⟩ := h
  refine ⟨e.symm y, MulEquiv.ext fun x => e.injective ?_⟩
  have h1 := congrArg (fun β : MulAut Y => β (e x)) hy
  simp only [MulAut.conj_apply, MulAut.congr_apply, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply] at h1
  simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]
  exact h1

theorem mem_range_conj_of_equiv_mem {T H : Type*} [Group T] [Group H] (e : T ≃* H) (β : MulAut T)
    (h : MulAut.congr e β ∈ (MulAut.conj : H →* MulAut H).range) :
    β ∈ (MulAut.conj : T →* MulAut T).range := by
  obtain ⟨c, hc⟩ := h
  refine ⟨e.symm c, MulEquiv.ext fun t => ?_⟩
  have h1 := congrArg (fun γ : MulAut H => γ (e t)) hc
  change c * e t * c⁻¹ = e (β (e.symm (e t))) at h1
  rw [MulEquiv.symm_apply_apply] at h1
  rw [MulAut.conj_apply, ← e.symm_apply_apply (β t), ← h1]
  simp

theorem mem_range_conj_of_mulEquiv {X G : Type*} [Group X] [Group G] (φ : X ≃* G)
    (h : ∀ β : MulAut G, β ^ 3 = 1 → β ∈ (MulAut.conj : G →* MulAut G).range)
    (α : MulAut X) (hα : α ^ 3 = 1) : α ∈ (MulAut.conj : X →* MulAut X).range := by
  obtain ⟨g, hg⟩ := h (MulAut.congr φ α) (by rw [← map_pow, hα, map_one])
  refine ⟨φ.symm g, ?_⟩
  ext x
  have := congrArg (fun β : MulAut G => φ.symm (β (φ x))) hg
  simpa [MulAut.congr_apply, MulAut.conj_apply] using this

theorem mulAut_conj_range_normal {K : Type*} [Group K] : ((MulAut.conj : K →* MulAut K).range).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨k, rfl⟩ φ
  refine ⟨φ k, ?_⟩
  ext y
  simp [MulAut.conj_apply]

theorem mulAut_mem_range_conj_of_equiv {R G : Type*} [Group R] [Group G] (e : R ≃* G)
    (h : ∀ ψ : MulAut G, ψ ∈ (MulAut.conj : G →* MulAut G).range) (φ : MulAut R) :
    φ ∈ (MulAut.conj : R →* MulAut R).range := by
  obtain ⟨g, hg⟩ := h ((e.symm.trans φ).trans e)
  refine ⟨e.symm g, ?_⟩
  ext x
  have h1 := congrArg (fun χ : MulAut G => χ (e x)) hg
  simp only [MulAut.conj_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h1
  rw [MulAut.conj_apply]
  apply e.injective
  rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, h1]

theorem mul_comm_of_mem_map_conj_D4 {M : Type*} [Group M] {Γ : Subgroup M}
    (hΓc : ∀ γ ∈ Γ, ∀ δ ∈ Γ, γ * δ = δ * γ) (x : M) :
    ∀ γ ∈ Γ.map (MulAut.conj x).toMonoidHom, ∀ δ ∈ Γ.map (MulAut.conj x).toMonoidHom,
      γ * δ = δ * γ := by
  rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
  change x * g * x⁻¹ * (x * h * x⁻¹) = x * h * x⁻¹ * (x * g * x⁻¹)
  rw [show x * g * x⁻¹ * (x * h * x⁻¹) = x * (g * h) * x⁻¹ by group, hΓc g hg h hh]
  group

theorem normalCore_eq_bot_of_cells {G : Type*} [Group G] (B U : Subgroup G)
    (hUnorm : ∀ b ∈ B, ∀ u ∈ U, b * u * b⁻¹ ∈ U) (c₀ : G)
    (hmeet : ∀ u ∈ U, c₀ * u * c₀⁻¹ ∈ B → u = 1)
    (hKC : ∀ k ∈ B, (∀ u ∈ U, k * u = u * k) → k ∈ U) : B.normalCore = ⊥ := by
  have hKU : ∀ u ∈ U, u ∈ B.normalCore → u = 1 := fun u hu hK => hmeet u hu (hK c₀)
  refine eq_bot_iff.mpr fun k hk => ?_
  have hkB : k ∈ B := Subgroup.normalCore_le B hk
  have hcomm : ∀ u ∈ U, k * u = u * k := by
    intro u hu
    have h1 : k * u * k⁻¹ * u⁻¹ ∈ B.normalCore := by
      have h2 : u * k⁻¹ * u⁻¹ ∈ B.normalCore :=
        (Subgroup.normalCore_normal B).conj_mem k⁻¹ (B.normalCore.inv_mem hk) u
      simpa [mul_assoc] using B.normalCore.mul_mem hk h2
    have h3 : k * u * k⁻¹ * u⁻¹ ∈ U := U.mul_mem (hUnorm k hkB u hu) (U.inv_mem hu)
    have h4 := hKU _ h3 h1
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h4
    exact h4
  exact Subgroup.mem_bot.mpr (hKU k (hKC k hkB hcomm) hk)

theorem normal_map_of_characteristic {X : Type*} [Group X] {N : Subgroup X} [N.Normal]
    (K : Subgroup ↥N) [hK : K.Characteristic] : (K.map N.subtype).Normal := by
  constructor
  rintro _ ⟨k, hk, rfl⟩ g
  have hfix := hK.fixed (MulAut.conjNormal g)
  have hk' : k ∈ K.comap (MulAut.conjNormal g).toMonoidHom := by rw [hfix]; exact hk
  exact ⟨_, hk', MulAut.conjNormal_apply g k⟩

theorem normal_range_conj (M : Type*) [Group M] : ((MulAut.conj : M →* MulAut M).range).Normal := by
  refine ⟨fun n hn φ => ?_⟩
  obtain ⟨m, rfl⟩ := hn
  refine ⟨φ m, ?_⟩
  refine MulEquiv.ext fun g => ?_
  simp [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply]

theorem normalizer_prod_eq {A B : Type} [Group A] [Group B]
    (S : Subgroup A) (T : Subgroup B) :
    Subgroup.normalizer (S.prod T : Set (A × B)) =
      (Subgroup.normalizer (S : Set A)).prod (Subgroup.normalizer (T : Set B)) := by
  ext x
  rw [Subgroup.mem_prod]
  constructor
  · intro hx
    rw [Subgroup.mem_normalizer_iff] at hx
    constructor
    · rw [Subgroup.mem_normalizer_iff]
      intro s
      constructor
      · intro hs
        have h2 := (hx (s, 1)).mp (Subgroup.mem_prod.mpr ⟨hs, Subgroup.one_mem T⟩)
        exact (Subgroup.mem_prod.mp h2).1
      · intro hs
        have h2 : x * (s, 1) * x⁻¹ ∈ S.prod T :=
          Subgroup.mem_prod.mpr ⟨hs, by simp⟩
        exact (Subgroup.mem_prod.mp ((hx (s, 1)).mpr h2)).1
    · rw [Subgroup.mem_normalizer_iff]
      intro t
      constructor
      · intro ht
        have h2 := (hx (1, t)).mp (Subgroup.mem_prod.mpr ⟨Subgroup.one_mem S, ht⟩)
        exact (Subgroup.mem_prod.mp h2).2
      · intro ht
        have h2 : x * (1, t) * x⁻¹ ∈ S.prod T :=
          Subgroup.mem_prod.mpr ⟨by simp, ht⟩
        exact (Subgroup.mem_prod.mp ((hx (1, t)).mpr h2)).2
  · rintro ⟨ha, hb⟩
    rw [Subgroup.mem_normalizer_iff]
    intro p
    constructor
    · intro hp
      obtain ⟨s, t⟩ := p
      obtain ⟨hs, ht⟩ := Subgroup.mem_prod.mp hp
      exact Subgroup.mem_prod.mpr ⟨(ha s).mp hs, (hb t).mp ht⟩
    · intro hp
      obtain ⟨s, t⟩ := p
      obtain ⟨hs, ht⟩ := Subgroup.mem_prod.mp hp
      exact Subgroup.mem_prod.mpr ⟨(ha s).mpr hs, (hb t).mpr ht⟩

theorem pairMap_conj_conj_inv {L : Type} [Group L] (g : L) (A' : Subgroup L) :
    (A'.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom = A' := by
  rw [Subgroup.map_map]
  convert Subgroup.map_id A'
  refine MonoidHom.ext fun x => ?_
  change g * (g⁻¹ * x * g⁻¹⁻¹) * g⁻¹ = x
  group

theorem pow_apply_eq_of_forall {G : Type*} [Group G] {J : Subgroup G} {γ : MulAut G}
    (hγ : ∀ y ∈ J, γ y = y) (m : ℕ) : ∀ y ∈ J, (γ ^ m) y = y := by
  induction m with
  | zero => intro y _; rfl
  | succ m ih => intro y hy; rw [pow_succ, MulAut.mul_apply, hγ y hy, ih y hy]

theorem pow_apply_mem_of_inv {T : Type} [Group T] {β : MulAut T} {U : Subgroup T}
    (h : ∀ u ∈ U, β u ∈ U) (k : ℕ) : ∀ u ∈ U, (β ^ k) u ∈ U := by
  induction k with
  | zero => intro u hu; simpa using hu
  | succ k ih =>
    intro u hu
    rw [pow_succ, MulAut.mul_apply]
    exact ih _ (h u hu)

theorem s16e_two_map_injective {W : Type} [CommGroup W] (x : MulAut W) :
    Function.Injective (fun I : Subgroup W => I.map x.toMonoidHom) := by
  intro I I' h
  have h1 := congrArg (Subgroup.map (x⁻¹).toMonoidHom) h
  rw [Subgroup.map_map, Subgroup.map_map] at h1
  have hcomp : (x⁻¹).toMonoidHom.comp x.toMonoidHom = MonoidHom.id W := by ext w; simp
  rwa [hcomp, Subgroup.map_id, Subgroup.map_id] at h1

theorem sec38b_mem_map_conj {G : Type*} [Group G] (g : G) (Y : Subgroup G) (x : G) :
    x ∈ Y.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ Y := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

theorem subgroupOf_map_conj {G : Type*} [Group G] (Γ X : Subgroup G) (n : Γ) :
    (X.subgroupOf Γ).map (MulAut.conj n).toMonoidHom =
      (X.map (MulAut.conj (n : G)).toMonoidHom).subgroupOf Γ := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x : G), hx, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    have hx' : x = (n : G)⁻¹ * (y : G) * n := by
      rw [← hxy]
      change x = (n : G)⁻¹ * ((n : G) * x * (n : G)⁻¹) * n
      group
    refine ⟨(n⁻¹ * y * n : Γ), ?_, ?_⟩
    · rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← hx']
      exact hx
    · apply Subtype.ext
      change (n : G) * ((n : G)⁻¹ * (y : G) * n) * (n : G)⁻¹ = y
      group

theorem szz_map_conj_inj {H : Type*} [Group H] {A B : Subgroup H} (g : H)
    (h : A.map (MulAut.conj g).toMonoidHom = B.map (MulAut.conj g).toMonoidHom) : A = B :=
  Subgroup.map_injective (MulAut.conj g).injective h

theorem szz_map_conj_mul {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    (H.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom =
      H.map (MulAut.conj (a * b)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

theorem uc22s2122np_normalizer_prod_eq_of_isJ1 {A B : Type} [Group A] [Group B]
    {P₁ : Subgroup A} {P₂ : Subgroup B} :
    Subgroup.normalizer ((P₁.prod P₂ : Subgroup (A × B)) : Set (A × B)) =
      (Subgroup.normalizer (P₁ : Set A)).prod (Subgroup.normalizer (P₂ : Set B)) := by
  suffices hgoal : Subgroup.normalizer ((P₁.prod P₂ : Subgroup (A × B)) : Set (A × B)) =
      (Subgroup.normalizer (P₁ : Set A)).prod (Subgroup.normalizer (P₂ : Set B)) from
    Classical.byContradiction (fun h => h hgoal)
  have hfst : Subgroup.map (MonoidHom.fst A B) (P₁.prod P₂) = P₁ := by
    ext a
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp.1
    · intro ha
      exact ⟨(a, 1), ⟨ha, P₂.one_mem⟩, rfl⟩
  have hsnd : Subgroup.map (MonoidHom.snd A B) (P₁.prod P₂) = P₂ := by
    ext b
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp.2
    · intro hb
      exact ⟨(1, b), ⟨P₁.one_mem, hb⟩, rfl⟩
  apply le_antisymm
  · intro n hn
    rw [Subgroup.mem_prod]
    constructor
    · have h := Subgroup.le_normalizer_map (H := P₁.prod P₂) (MonoidHom.fst A B)
        (Subgroup.mem_map.mpr ⟨n, hn, rfl⟩)
      rwa [hfst] at h
    · have h := Subgroup.le_normalizer_map (H := P₁.prod P₂) (MonoidHom.snd A B)
        (Subgroup.mem_map.mpr ⟨n, hn, rfl⟩)
      rwa [hsnd] at h
  · intro n hn
    rw [Subgroup.mem_prod] at hn
    rw [Subgroup.mem_normalizer_iff]
    intro q
    constructor
    · intro hq
      rw [Subgroup.mem_prod] at hq ⊢
      exact ⟨(Subgroup.mem_normalizer_iff.mp hn.1 q.1).mp hq.1,
        (Subgroup.mem_normalizer_iff.mp hn.2 q.2).mp hq.2⟩
    · intro hq
      rw [Subgroup.mem_prod] at hq ⊢
      exact ⟨(Subgroup.mem_normalizer_iff.mp hn.1 q.1).mpr hq.1,
        (Subgroup.mem_normalizer_iff.mp hn.2 q.2).mpr hq.2⟩

section

open Module
variable {V : Type} [CommGroup V]

theorem map_mul_map (g h : MulAut V) (X : Subgroup V) :
    (X.map h.toMonoidHom).map g.toMonoidHom = X.map (g * h).toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem burnsideJ4NP_map_conj_inf (X Y : Subgroup G) (g : G) :
    (X ⊓ Y).map (MulAut.conj g).toMonoidHom =
      X.map (MulAut.conj g).toMonoidHom ⊓ Y.map (MulAut.conj g).toMonoidHom :=
  map_inf_eq _ _ _ (MulAut.conj g).injective

theorem conj_mem_map {K : Subgroup G} {g y : G} (hy : y ∈ K) :
    g * y * g⁻¹ ∈ K.map (MulAut.conj g).toMonoidHom :=
  ⟨y, hy, rfl⟩

theorem conj_mem_normalizer_map_conj {Q : Subgroup G} {g n : G} (hn : n ∈ normalizer (Q : Set G)) :
    g * n * g⁻¹ ∈ normalizer ((Q.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := (mem_normalizer_iff.mp hn x).mp hx
    exact ⟨n * x * n⁻¹, h1, by simp [mul_assoc]⟩
  · rintro ⟨x, hx, hxy⟩
    have hy : y = g * (n⁻¹ * x * n) * g⁻¹ := by
      have h1 : g * n * g⁻¹ * y * (g * n * g⁻¹)⁻¹ = g * x * g⁻¹ := by
        simpa using hxy.symm
      calc y = (g * n * g⁻¹)⁻¹ * (g * n * g⁻¹ * y * (g * n * g⁻¹)⁻¹) * (g * n * g⁻¹) := by group
        _ = (g * n * g⁻¹)⁻¹ * (g * x * g⁻¹) * (g * n * g⁻¹) := by rw [h1]
        _ = _ := by group
    have h2 : n⁻¹ * x * n ∈ Q := by
      have := (mem_normalizer_iff.mp (inv_mem hn) x).mp hx
      simpa using this
    exact ⟨n⁻¹ * x * n, h2, by rw [hy]; simp⟩

theorem diag_mem_map_conj_iff {t : G} (ht2 : t * t = 1) {H : Subgroup G} {y : G} :
    y ∈ H.map (MulAut.conj t).toMonoidHom ↔ t * y * t⁻¹ ∈ H := by
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, hti]

theorem map_conj_eq_of_mem_normalizer' {H : Subgroup G} {g : G}
    (hg : g ∈ normalizer (H : Set G)) : H.map (MulAut.conj g).toMonoidHom = H :=
  mem_normalizer_iff_map_conj_eq.1 hg

theorem map_conj_le_map_conj_iff {H K : Subgroup G} (g : G) :
    H.map (MulAut.conj g).toMonoidHom ≤ K.map (MulAut.conj g).toMonoidHom ↔ H ≤ K :=
  map_le_map_iff_of_injective (MulAut.conj g).injective

theorem mem_normalizer_iff_map_eq (K : Subgroup G) (g : G) :
    g ∈ normalizer (K : Set G) ↔ K.map (MulAut.conj g).toMonoidHom = K :=
  mem_normalizer_iff_map_conj_eq

theorem mem_normalizer_map_conj_of_mem_normalizer {H : Subgroup G} {r x : G}
    (hx : r⁻¹ * x * r ∈ normalizer (H : Set G)) :
    x ∈ normalizer ((H.map (MulAut.conj r).toMonoidHom : Subgroup G) : Set G) := by
  rw [← map_equiv_normalizer_eq]
  exact ⟨_, hx, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem mem_normalizer_of_map_conj_eq_self_k {A : Subgroup G} {a : G}
    (h : A.map (MulAut.conj a : G →* G) = A) : a ∈ normalizer (A : Set G) := by
  rw [mem_normalizer_iff_conj_image_eq]
  have hh := congrArg (fun S : Subgroup G => (S : Set G)) h
  simpa [Subgroup.coe_map] using hh

end

section

open Subgroup
variable {G : Type*} [Group G] {A : Subgroup G}

theorem conj_mem_iff {g : G} (hg : g ∈ A) : ∀ y, MulAut.conj g y ∈ A ↔ y ∈ A := by
  intro y
  rw [MulAut.conj_apply]
  refine ⟨fun h => ?_, fun h => A.mul_mem (A.mul_mem hg h) (A.inv_mem hg)⟩
  have h1 := A.mul_mem (A.mul_mem (A.inv_mem hg) h) hg
  have e : g⁻¹ * (g * y * g⁻¹) * g = y := by group
  rwa [e] at h1

end

section

open Subgroup
variable {G : Type*} [Group G] {K : Type*} [Group K]

theorem map_conj_map_mulEquiv (e : G ≃* K) (H : Subgroup G) (g : G) :
    (H.map (MulAut.conj g).toMonoidHom).map e.toMonoidHom =
      (H.map e.toMonoidHom).map (MulAut.conj (e g)).toMonoidHom := by
  rw [map_map, map_map]
  congr 1
  ext x
  simp

end

section

open Subgroup
variable {G : Type*} [Group G] {M : Subgroup G}

end

section

open Subgroup
variable {G : Type} [Group G]

theorem a6vi_map_conj_mul (g h : G) (K : Subgroup G) :
    (K.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      K.map (MulAut.conj (g * h)).toMonoidHom := by
  rw [map_map]
  congr 1
  ext x
  simp [mul_assoc]

theorem conj_map_one (K : Subgroup G) : K.map (MulAut.conj (1 : G)).toMonoidHom = K := by
  ext x
  simp

theorem exists_sylow_le_normalizer_aux_mem {K : Subgroup G} (g x : G) :
    x ∈ K.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ K := by
  rw [Subgroup.mem_map_equiv]
  simp

theorem map_conj_conj_of_sq {t : G} (ht : t * t = 1) (X : Subgroup G) :
    (X.map (MulAut.conj t).toMonoidHom).map (MulAut.conj t).toMonoidHom = X := by
  have hid : (MulAut.conj t).toMonoidHom.comp (MulAut.conj t).toMonoidHom = MonoidHom.id G := by
    ext y
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, MonoidHom.id_apply]
    calc t * (t * y * t⁻¹) * t⁻¹ = (t * t) * y * (t * t)⁻¹ := by group
      _ = y := by rw [ht]; group
  rw [map_map, hid, map_id]

theorem map_conj_le_of_mem_normalizer {Q L : Subgroup G} {g : G} (hg : g ∈ normalizer (Q : Set G))
    (hL : L ≤ Q) : L.map (MulAut.conj g).toMonoidHom ≤ Q := by
  rintro _ ⟨w, hw, rfl⟩
  exact (mem_normalizer_iff.mp hg w).mp (hL hw)

omit [Group G] in
theorem map_conj_subgroupOf_eq [Group G] {H Z : Subgroup G} (g : H) :
    (Z.subgroupOf H).map (MulAut.conj g).toMonoidHom =
      (Z.map (MulAut.conj (g : G)).toMonoidHom).subgroupOf H := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp⟩
  · rintro ⟨z, hz, hzx⟩
    have hz' : (g : G)⁻¹ * (x : G) * g = z := by rw [← hzx]; group
    refine ⟨(g⁻¹ * x * g : H), ?_, ?_⟩
    · have : (((g⁻¹ * x * g : H)) : G) = z := by
        rw [← hz']
        simp
      rw [this]
      exact hz
    · apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem characteristic_subgroupOf_map {Gs S : Subgroup G} (hS : S ≤ Gs) {S₀ : Subgroup ↥Gs}
    (_hS₀ : S₀ ≤ S.subgroupOf Gs) (h : (S₀.subgroupOf (S.subgroupOf Gs)).Characteristic) :
    ((S₀.map Gs.subtype).subgroupOf S).Characteristic := by
  clear _hS₀
  set e : ↥(S.subgroupOf Gs) ≃* ↥S := Subgroup.subgroupOfEquivOfLe hS
  have key : ∀ y : ↥S, y ∈ (S₀.map Gs.subtype).subgroupOf S ↔
      e.symm y ∈ S₀.subgroupOf (S.subgroupOf Gs) := by
    intro y
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hx' : x = (e.symm y).1 := Subtype.ext hxy
      rw [← hx']
      exact hx
    · intro hz
      exact ⟨(e.symm y).1, hz, rfl⟩
  refine ⟨fun ϕ => ?_⟩
  ext y
  set ψ : ↥(S.subgroupOf Gs) ≃* ↥(S.subgroupOf Gs) := e.trans (ϕ.trans e.symm) with hψdef
  have hψ := h.fixed ψ
  have hmem : ∀ x : ↥(S.subgroupOf Gs), ψ x ∈ S₀.subgroupOf (S.subgroupOf Gs) ↔
      x ∈ S₀.subgroupOf (S.subgroupOf Gs) := by
    intro x
    have hx : x ∈ (S₀.subgroupOf (S.subgroupOf Gs)).comap ψ.toMonoidHom ↔
        x ∈ S₀.subgroupOf (S.subgroupOf Gs) := by
      rw [hψ]
    exact hx
  have hψy : ψ (e.symm y) = e.symm (ϕ y) := by
    rw [hψdef, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.trans_apply]
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, key (ϕ y), key y, ← hψy]
  exact hmem (e.symm y)

omit [Finite G] in
theorem map_normalizer (g : G) (A : Subgroup G) :
    (Subgroup.normalizer (A : Set G)).map (MulAut.conj g).toMonoidHom =
      Subgroup.normalizer ((A.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) :=
  Subgroup.map_equiv_normalizer_eq A (MulAut.conj g)

omit [Finite G] in
theorem mem_conjMap_iff {X : Subgroup G} (g z : G) :
    z ∈ X.map (MulAut.conj g⁻¹).toMonoidHom ↔ g * z * g⁻¹ ∈ X := by
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [mul_assoc] using hx
  · intro h
    exact ⟨g * z * g⁻¹, h, by group⟩

omit [Finite G] in
theorem mem_normalizer_iff_conj_eq (E : Subgroup G) (h : G) :
    h ∈ normalizer (E : Set G) ↔ E.map (MulAut.conj h).toMonoidHom = E := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h1
    ext y
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h1 x).1 hx
    · intro hy
      refine ⟨h⁻¹ * y * h, ?_, by simp [MulAut.conj_apply]; group⟩
      have := (h1 (h⁻¹ * y * h)).2
      exact this (by simpa [mul_assoc] using hy)
  · intro h1 x
    constructor
    · intro hx
      rw [← h1]
      exact ⟨x, hx, by simp [MulAut.conj_apply]⟩
    · intro hx
      rw [← h1] at hx
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hx
      have : y = x := by
        have : h * y * h⁻¹ = h * x * h⁻¹ := by simpa [MulAut.conj_apply] using hyx
        simpa using this
      rwa [← this]

omit [Finite G] in
theorem sps_conj_hom (J H : Subgroup G) (hH : H ≤ Subgroup.normalizer (J : Set G)) :
    ∃ ι : H →* MulAut J, ∀ (c : H) (j : J), ((ι c j : J) : G) = (c : G) * j * (c : G)⁻¹ := by
  let f : ∀ c : G, c ∈ Subgroup.normalizer (J : Set G) → MulAut J := fun c hc =>
    { toFun := fun j => ⟨c * j * c⁻¹, (Subgroup.mem_normalizer_iff.mp hc j).mp j.2⟩
      invFun := fun j => ⟨c⁻¹ * j * c, by
        simpa using (Subgroup.mem_normalizer_iff.mp (inv_mem hc) j).mp j.2⟩
      left_inv := fun j => by ext; simp [mul_assoc]
      right_inv := fun j => by ext; simp [mul_assoc]
      map_mul' := fun a b => by ext; simp [mul_assoc] }
  refine ⟨{ toFun := fun c => f c (hH c.2), map_one' := ?_, map_mul' := ?_ }, fun c j => rfl⟩
  · ext j; simp [f]
  · intro a b; ext j; simp [f, mul_assoc]

end

section

open Subgroup
variable {G : Type} [Group G] {X : Subgroup G} {m : G}

theorem map_conj_eq_self (hm : m ∈ normalizer (X : Set G)) :
    X.map (MulAut.conj m).toMonoidHom = X :=
  mem_normalizer_iff_map_conj_eq.mp hm

end

section

open Subgroup
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
theorem cc_map_conj_eq_iff (L : Subgroup H) (g : H) :
    L.map (MulAut.conj g).toMonoidHom = L ↔ g ∈ normalizer (L : Set H) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MulEquiv.toMonoidHom_eq_coe]

end

section

open Subgroup
variable {H : Type} [Group H] {K₁ : Subgroup H} {K₂ : Subgroup H}

theorem mem_of_map {t : H} (hK : K₁.map (MulAut.conj t).toMonoidHom = K₂) {a : H} (ha : a ∈ K₁) :
    t * a * t⁻¹ ∈ K₂ := by
  rw [← hK]
  exact ⟨a, ha, rfl⟩

end

section

open Subgroup
variable {K : Type*} [Group K] [Finite K]

end

section

open Subgroup
variable {Q : Type} [Group Q]

theorem map_conj_inv {X Y : Subgroup Q} {g : Q} (h : X.map (MulAut.conj g).toMonoidHom = Y) :
    Y.map (MulAut.conj g⁻¹).toMonoidHom = X := by
  rw [← h, Subgroup.map_map]
  convert Subgroup.map_id X
  ext x
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MulAut.conj_apply,
    MonoidHom.id_apply]
  group

end

section

open Subgroup
variable {S : Type} [Group S] [Finite S]

omit [Finite S] in
theorem burnsideJ410_normalizer_conj (x : S) (H : Subgroup S) :
    normalizer ((H.map (MulAut.conj x).toMonoidHom : Subgroup S) : Set S) =
      (normalizer (H : Set S)).map (MulAut.conj x).toMonoidHom :=
  (Subgroup.map_equiv_normalizer_eq H (MulAut.conj x)).symm

end

section

open Subgroup
variable {X : Type*} [Group X]

theorem map_conj_inj (p : X) {A B : Subgroup X}
    (h : A.map (MulAut.conj p).toMonoidHom = B.map (MulAut.conj p).toMonoidHom) : A = B :=
  Subgroup.map_injective (MulAut.conj p).injective h

end

section

open Subgroup
variable {Y : Type} [Group Y]

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem conj_map_mem {U : Subgroup Y} {a v : Y} :
    v ∈ U.map (MulAut.conj a).toMonoidHom ↔ ∃ u ∈ U, a * u * a⁻¹ = v := by
  simp [Subgroup.mem_map]

end

section

open scoped Classical
variable {G : Type*} [Group G]

theorem isConj_coe {H : Subgroup G} {x y : H} (h : IsConj x y) : IsConj (x : G) (y : G) :=
  H.subtype.map_isConj h

end

section

open scoped IsMulCommutative
open Subgroup
variable {G : Type} [Group G] [Finite G]

end

section

open scoped IsMulCommutative
variable {V : Type*} [CommGroup V] [Finite V]

omit [Finite V] in
theorem map_conj_one_mulAut (M : Subgroup (MulAut V)) :
    M.map (MulAut.conj (1 : MulAut V)).toMonoidHom = M := by
  ext g
  simp

end

section

open scoped IsMulCommutative Matrix
variable {G : Type} [Group G]

theorem le_normalizer_map_conj_of_mem {L X : Subgroup G} {t : G}
    (hLX : L ≤ Subgroup.normalizer (X : Set G)) (htL : t ∈ Subgroup.normalizer (L : Set G)) :
    L ≤ Subgroup.normalizer ((X.map (MulAut.conj t).toMonoidHom : Subgroup G) : Set G) := by
  rw [← Subgroup.map_equiv_normalizer_eq]
  intro ℓ hℓ
  refine ⟨t⁻¹ * ℓ * t, hLX ?_, ?_⟩
  · have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ htL) ℓ).mp hℓ
    simpa using this
  · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

end

section

open scoped Matrix
variable {G : Type} [Group G]

theorem swap_map_conj_mul (g h : G) (H : Subgroup G) :
    H.map (MulAut.conj (g * h)).toMonoidHom =
      (H.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

end

section

open scoped Matrix Pointwise
open Subgroup
variable {G : Type} [Group G]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem map_conj_mul_eq (H : Subgroup G) (a b : G) :
    H.map (MulAut.conj (a * b)).toMonoidHom =
      (H.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom := by
  rw [Subgroup.map_map, map_mul]
  rfl

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem shapeConj_map_normalizer (H : Subgroup G) (g : G) :
    (Subgroup.normalizer (H : Set G)).map (MulAut.conj g).toMonoidHom =
      Subgroup.normalizer ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) :=
  Subgroup.map_equiv_normalizer_eq H (MulAut.conj g)

end

section

open scoped Pointwise
open Subgroup
variable {X : Type*} [Group X]

theorem conj_mem_of_map_conj_eq {P : Subgroup X} {m : X}
    (h : P.map (MulAut.conj m).toMonoidHom = P) {p : X} (hp : p ∈ P) : m * p * m⁻¹ ∈ P := by
  rw [← h]
  exact ⟨p, hp, rfl⟩

end

section

open scoped Pointwise
open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem mem_of_map_eq {K : Subgroup Y} {g : Y} (h : K.map (MulAut.conj g).toMonoidHom = K)
    {y : Y} (hy : y ∈ K) : g * y * g⁻¹ ∈ K := by
  rw [← h]
  exact ⟨y, hy, rfl⟩

end

section

open scoped Pointwise
variable {A : Type} [Group A]

theorem ggRCS_map_conj_eq_of_mem {Y : Subgroup A} {g : A} (hg : g ∈ Y) :
    Y.map (MulAut.conj g).toMonoidHom = Y :=
  Subgroup.mem_normalizer_iff_map_conj_eq.1 (Subgroup.le_normalizer hg)

end

section

open scoped Pointwise
variable {G : Type u} [Group G]

theorem map_conj_map_subtype (K : Subgroup G) (P : Subgroup K) (c : K) :
    (P.map (MulAut.conj c).toMonoidHom).map K.subtype =
      (P.map K.subtype).map (MulAut.conj (c : G)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem burnsideJ27_mem_map_conj {t x : G} {K : Subgroup G} :
    x ∈ K.map (MulAut.conj t).toMonoidHom ↔ t⁻¹ * x * t ∈ K := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

theorem mem_map_conj_inv {N : Subgroup G} {c y : G} :
    y ∈ N.map (MulAut.conj c⁻¹).toMonoidHom ↔ c * y * c⁻¹ ∈ N := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    simpa [mul_assoc] using hn
  · intro hy
    refine ⟨c * y * c⁻¹, hy, ?_⟩
    simp [mul_assoc]

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem mem_normalizer_of_map_conj_eq_self {X : Subgroup G} {g : G}
    (hg : X.map (MulAut.conj g).toMonoidHom = X) : g ∈ Subgroup.normalizer (X : Set G) :=
  Subgroup.mem_normalizer_iff_map_conj_eq.mpr hg

omit [Finite G] in
theorem normalizer_le_of_map_conj_le {M Q : Subgroup G} {m : G} (hm : m ∈ M)
    (h : Subgroup.normalizer ((Q.map (MulAut.conj m).toMonoidHom : Subgroup G) : Set G) ≤ M) :
    Subgroup.normalizer (Q : Set G) ≤ M := by
  intro g hg
  have himage : (MulAut.conj m) g ∈ M := by
    apply h
    rw [← Subgroup.map_equiv_normalizer_eq Q (MulAut.conj m)]
    exact Subgroup.mem_map_of_mem _ hg
  have hprod := M.mul_mem (M.mul_mem (M.inv_mem hm) himage) hm
  simpa [MulAut.conj_apply, mul_assoc] using hprod

end

section

open scoped Pointwise
variable {M : Type} {M' : Type} [Group M] [Group M']

theorem mem_range_conj_congr (e : M ≃* M') {α : MulAut M}
    (h : α ∈ (MulAut.conj : M →* MulAut M).range) :
    MulAut.congr e α ∈ (MulAut.conj : M' →* MulAut M').range := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨e m, MulEquiv.ext fun x => ?_⟩
  change e m * x * (e m)⁻¹ = e (m * e.symm x * m⁻¹)
  rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem map_conj_map_conj_mulAut (a b : G) (H : Subgroup G) :
    (H.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      H.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

end

section

open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

end

section

open scoped Pointwise commutatorElement
variable {X : Type} [Group X]

theorem mem_normalizer_map_subtype_of_characteristic {G : Subgroup X} (A : Subgroup G)
    [hA : A.Characteristic] {t : X} (ht : t ∈ Subgroup.normalizer (G : Set X)) :
    t ∈ Subgroup.normalizer ((A.map G.subtype : Subgroup X) : Set X) := by
  have hG := Subgroup.mem_normalizer_iff_map_conj_eq.mp ht
  let φ : G ≃* G := ((MulAut.conj t).subgroupMap G).trans (MulEquiv.subgroupCongr hG)
  have hAφ : A.map φ.toMonoidHom = A := Subgroup.characteristic_iff_map_eq.mp hA φ
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_map]
  have hcomp : (MulAut.conj t : X →* X).comp G.subtype = G.subtype.comp φ.toMonoidHom := by
    ext g
    rfl
  rw [hcomp, ← Subgroup.map_map, hAφ]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem exists_le_map_eq_of_le_map (α : MulAut G) {H Y : Subgroup G}
    (hY : Y ≤ H.map α.toMonoidHom) : ∃ Y' : Subgroup G, Y' ≤ H ∧ Y'.map α.toMonoidHom = Y := by
  refine ⟨Y.comap α.toMonoidHom, fun y hy => ?_, map_comap_eq_self_of_surjective α.surjective Y⟩
  obtain ⟨h, hh, hhy⟩ := hY (show α y ∈ Y from hy)
  rwa [← α.injective hhy]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] {t : G} {K₀ : Subgroup G}

theorem conj_mem_map_conj_t {x : G} (hx : x ∈ K₀) : t * x * t⁻¹ ∈ K₀.map (MulAut.conj t).toMonoidHom :=
  ⟨x, hx, rfl⟩

end

section

open scoped commutatorElement
open Subgroup
variable {W : Type} [Group W]

theorem y2l_map_conj (N : Subgroup W) [N.Normal] (g : W) :
    N.map (MulAut.conj g).toMonoidHom = N := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using (inferInstance : N.Normal).conj_mem y hy g
  · intro hx
    refine ⟨g⁻¹ * x * g, ?_, by show g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩
    simpa using (inferInstance : N.Normal).conj_mem x hx g⁻¹

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X]

theorem map_conj_eq_of_forall_commute {K : Subgroup X} {a : X} (haK : ∀ k ∈ K, a * k = k * a) :
    K.map (MulAut.conj a).toMonoidHom = K := by
  ext x
  simp only [mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [haK k hk, mul_inv_cancel_right]
    exact hk
  · intro hx
    exact ⟨x, hx, by rw [haK x hx, mul_inv_cancel_right]⟩

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem exists_mem_normalizer_move_of_ambient {Γ : Subgroup G} {S₀ A : Subgroup Γ} {n : G}
    (hnΓ : n ∈ Γ) (hn : n ∈ Subgroup.normalizer ((S₀.map Γ.subtype : Subgroup G) : Set G))
    (hmove : (A.map Γ.subtype).map (MulAut.conj n).toMonoidHom ≠ A.map Γ.subtype) :
    ∃ m ∈ Subgroup.normalizer (S₀ : Set Γ), A.map (MulAut.conj m).toMonoidHom ≠ A := by
  refine ⟨⟨n, hnΓ⟩, ?_, fun heq => hmove ?_⟩
  · rw [Subgroup.mem_normalizer_iff]
    intro x
    have h1 := Subgroup.mem_normalizer_iff.1 hn (x : G)
    have e1 : (x ∈ S₀) ↔ ((x : G) ∈ S₀.map Γ.subtype) :=
      (Subgroup.mem_map_iff_mem Γ.subtype_injective).symm
    have e2 : (⟨n, hnΓ⟩ * x * ⟨n, hnΓ⟩⁻¹ ∈ S₀) ↔
        (((⟨n, hnΓ⟩ * x * ⟨n, hnΓ⟩⁻¹ : Γ) : G) ∈ S₀.map Γ.subtype) :=
      (Subgroup.mem_map_iff_mem Γ.subtype_injective).symm
    rw [e1, e2]
    exact h1
  · ext g
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      have : (⟨n, hnΓ⟩ * a * ⟨n, hnΓ⟩⁻¹ : Γ) ∈ A.map (MulAut.conj (⟨n, hnΓ⟩ : Γ)).toMonoidHom :=
        ⟨a, ha, by simp [MulAut.conj_apply]⟩
      rw [heq] at this
      exact ⟨_, this, by simp⟩
    · rintro ⟨a, ha, rfl⟩
      have hn' : (⟨n, hnΓ⟩⁻¹ * a * ⟨n, hnΓ⟩ : Γ) ∈ A := by
        have : a ∈ A.map (MulAut.conj (⟨n, hnΓ⟩ : Γ)).toMonoidHom := by rw [heq]; exact ha
        obtain ⟨b, hb, hba⟩ := this
        have : b = ⟨n, hnΓ⟩⁻¹ * a * ⟨n, hnΓ⟩ := by
          rw [← hba]; simp [MulAut.conj_apply, mul_assoc]
        rw [← this]; exact hb
      refine ⟨_, ⟨(⟨n, hnΓ⟩⁻¹ * a * ⟨n, hnΓ⟩ : Γ), hn', rfl⟩, ?_⟩
      simp [MulAut.conj_apply, mul_assoc]

theorem map_conj_one' (A : Subgroup G) : A.map (MulAut.conj (1 : G)).toMonoidHom = A := by
  ext a
  simp

theorem map_map_map (ε : MulAut G) (hε3 : ε ^ 3 = 1) (S : Subgroup G) :
    ((S.map ε.toMonoidHom).map ε.toMonoidHom).map ε.toMonoidHom = S := by
  have h3 : ∀ x, ε (ε (ε x)) = x := fun x => by
    have := congrArg (fun f : MulAut G => f x) hε3
    simpa [pow_succ, MulAut.mul_apply] using this
  ext x
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    simpa [h3] using hy
  · intro hx
    exact ⟨ε (ε x), ⟨ε x, ⟨x, hx, rfl⟩, rfl⟩, h3 x⟩

theorem pa450010_map_conj_inv {A : Subgroup G} {x : G} (hx : A.map (MulAut.conj x).toMonoidHom = A) :
    A.map (MulAut.conj x⁻¹).toMonoidHom = A := by
  conv_lhs => rw [← hx]
  rw [Subgroup.map_map]
  convert Subgroup.map_id A using 2
  ext a
  simp [mul_assoc]

theorem zjr_conj_mem_map {S : Subgroup G} {K : Subgroup S}
    (hK : K.Characteristic) {g : G} (hg : g ∈ Subgroup.normalizer (S : Set G)) {w : G}
    (hw : w ∈ K.map S.subtype) : g * w * g⁻¹ ∈ K.map S.subtype := by
  obtain ⟨k, hk, rfl⟩ := hw
  let φ : MulAut S := Subgroup.normalizerMonoidHom S ⟨g, hg⟩
  have hφ : φ k ∈ K := (Subgroup.characteristic_iff_le_comap.mp hK) φ hk
  exact ⟨φ k, hφ, rfl⟩

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem map_subtype_map_conj {H : Subgroup G} (K : Subgroup ↥H) (a : ↥H) :
    (K.map (MulAut.conj a).toMonoidHom).map H.subtype =
      (K.map H.subtype).map (MulAut.conj (a : G)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem ggQ2_trivialLine_conj_normalizer {P K : Subgroup G} {n : G}
    (hn : n ∈ Subgroup.normalizer (P : Set G)) (hPK : P ≤ Subgroup.normalizer (K : Set G)) :
    P ≤ Subgroup.normalizer ((K.map (MulAut.conj n).toMonoidHom : Subgroup G) : Set G) := by
  intro q hq
  have hq' : n⁻¹ * q * n ∈ P := by
    have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hn) q).mp hq
    rwa [inv_inv] at this
  have hK : K.map (MulAut.conj (n⁻¹ * q * n)).toMonoidHom = K :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hPK hq')
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change (K.map (MulAut.conj n).toMonoidHom).map (MulAut.conj q).toMonoidHom = _
  rw [Subgroup.map_conj_map_conj]
  have e : q * n = n * (n⁻¹ * q * n) := by group
  rw [e, ← Subgroup.map_conj_map_conj, hK]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {T : Subgroup G}

omit [Finite G] in
theorem map_conj_le_of_le {X : Subgroup G} (hXT : X ≤ T) {g : G}
    (hg : g ∈ Subgroup.normalizer (T : Set G)) : X.map (MulAut.conj g).toMonoidHom ≤ T := by
  rintro _ ⟨x, hx, rfl⟩
  exact (Subgroup.mem_normalizer_iff.mp hg x).mp (hXT hx)

end

section

open scoped commutatorElement
variable {M : Type*} [Group M]

theorem conjAct_pow {X : Subgroup M} {α : MulAut X} {u : M}
    (hα : ∀ m : X, ((α m : X) : M) = u * m * u⁻¹) (n : ℕ) (m : X) :
    (((α ^ n) m : X) : M) = u ^ n * m * (u ^ n)⁻¹ := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MulAut.mul_apply, ih, hα, pow_succ]
    group

end

section

open scoped commutatorElement
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
theorem le_normalizer_of_conj' {J K : Subgroup (MulAut V)}
    (hn : ∀ x ∈ J, ∀ k ∈ K, x * k * x⁻¹ ∈ K) : J ≤ Subgroup.normalizer (K : Set (MulAut V)) :=
  fun x hx => Subgroup.mem_normalizer_iff.mpr fun k =>
    ⟨fun hk => hn x hx k hk, fun hk => by
      have := hn x⁻¹ (J.inv_mem hx) _ hk
      simpa [mul_assoc] using this⟩

omit [Finite V] in
theorem s16n9b_map_conj_of_mem {H : Subgroup (MulAut V)} {x : MulAut V} (hx : x ∈ H) :
    H.map (MulAut.conj x).toMonoidHom = H := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)
  · intro hz
    refine ⟨x⁻¹ * z * x, H.mul_mem (H.mul_mem (H.inv_mem hx) hz) hx, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

theorem map_comap_conj {D : Subgroup (MulAut X)}
    (hD : D ≤ (MulAut.conj : X →* MulAut X).range) :
    (D.comap (MulAut.conj : X →* MulAut X)).map (MulAut.conj : X →* MulAut X) = D :=
  Subgroup.map_comap_eq_self hD

end

section

open scoped commutatorElement Matrix
variable {X : Type} [CommGroup X] [Finite X]

omit [Finite X] in
theorem map_map_mulAut (U : Subgroup X) (a b : MulAut X) :
    (U.map a.toMonoidHom).map b.toMonoidHom = U.map (b * a).toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem map_conj_eq_of_conj_mem {Q : Subgroup G} {m : G} (h1 : ∀ q ∈ Q, m * q * m⁻¹ ∈ Q)
    (h2 : ∀ q ∈ Q, m⁻¹ * q * m ∈ Q) : Q.map (MulAut.conj m).toMonoidHom = Q := by
  ext x
  rw [mem_map_equiv, MulAut.conj_symm_apply]
  constructor
  · intro hx
    have h3 := h1 _ hx
    rwa [show m * (m⁻¹ * x * m) * m⁻¹ = x by group] at h3
  · exact h2 x

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

theorem mem_normalizer_map_conj_inv_of_conj_mem {U : Subgroup G} {a y : G}
    (hy : a * y * a⁻¹ ∈ Subgroup.normalizer (U : Set G)) :
    y ∈ Subgroup.normalizer ((U.map (MulAut.conj a⁻¹).toMonoidHom : Subgroup G) : Set G) := by
  rw [← Subgroup.map_equiv_normalizer_eq]
  refine ⟨a * y * a⁻¹, hy, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  group

end

section

variable {D : Type*} [Group D] [Finite D]

omit [Finite D] in
theorem mem_map_conj_iff' {K : Subgroup D} {g y : D} :
    y ∈ K.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * y * g ∈ K := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

end

section

variable {D : Type} [Group D]

theorem conj_range_normal : ((MulAut.conj : D →* MulAut D).range).Normal := by
  refine ⟨fun x hx φ => ?_⟩
  obtain ⟨d, rfl⟩ := hx
  refine ⟨φ d, ?_⟩
  ext y
  simp [MulAut.conj_apply]

theorem map_aut_map_inv (φ : MulAut D) (M : Subgroup D) :
    (M.map φ.toMonoidHom).map φ⁻¹.toMonoidHom = M := by
  ext g
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    simpa using hm
  · intro hg
    exact ⟨φ g, ⟨g, hg, rfl⟩, by simp⟩

end

section

variable {G : Type u} [Group G]

end

section

variable {G : Type*} [Group G]

theorem conjSub_le_of_mem {P A : Subgroup G} {g : G} (hg : g ∈ P) (hA : A ≤ P) :
    A.map (MulAut.conj g).toMonoidHom ≤ P := by
  rintro _ ⟨a, ha, rfl⟩
  exact mul_mem (mul_mem hg (hA ha)) (inv_mem hg)

theorem forall_iff_of_map_eq {α : MulAut G} {H : Subgroup G} (hα : H.map α.toMonoidHom = H)
    (y : G) : α y ∈ H ↔ y ∈ H := by
  conv_lhs => rw [← hα]
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

theorem map_conjHom_eq_iff_mem_normalizer {H : Subgroup G} {a : G} :
    H.map (MulAut.conj a).toMonoidHom = H ↔ a ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MulEquiv.toMonoidHom_eq_coe]

theorem map_conj_eq_self_of_commute {H : Subgroup G} {g : G} (hg : ∀ x ∈ H, Commute g x) :
    H.map (MulAut.conj g).toMonoidHom = H := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, (hg y hy).eq, mul_inv_cancel_right]
    exact hy
  · intro hx
    exact ⟨x, hx, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, (hg x hx).eq,
      mul_inv_cancel_right]⟩

theorem map_conj_pow_eq {H : Subgroup G} {h : G} (hH : H.map (MulAut.conj h).toMonoidHom = H)
    (j : ℕ) : H.map (MulAut.conj (h ^ j)).toMonoidHom = H := by
  induction j with
  | zero =>
    rw [pow_zero, map_one]
    exact Subgroup.map_id _
  | succ j ih =>
    have e : (MulAut.conj (h ^ (j + 1))).toMonoidHom =
        (MulAut.conj (h ^ j)).toMonoidHom.comp (MulAut.conj h).toMonoidHom := by
      rw [pow_succ, map_mul]
      rfl
    rw [e, ← Subgroup.map_map, hH, ih]

theorem normalizer_le_normalizer_of_characteristic_subgroupOf {S R : Subgroup G} (hRS : R ≤ S)
    (hchar : (R.subgroupOf S).Characteristic) :
    Subgroup.normalizer (S : Set G) ≤ Subgroup.normalizer (R : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  have hfix := hchar.fixed (S.normalizerMonoidHom ⟨g, hg⟩)
  have key : ∀ x : G, x ∈ S → (x ∈ R ↔ g * x * g⁻¹ ∈ R) := by
    intro x hxS
    have hmem : (⟨x, hxS⟩ : S) ∈ R.subgroupOf S ↔
        (S.normalizerMonoidHom ⟨g, hg⟩ ⟨x, hxS⟩ : S) ∈ R.subgroupOf S := by
      have h1 : (⟨x, hxS⟩ : S) ∈ (R.subgroupOf S).comap
          (S.normalizerMonoidHom ⟨g, hg⟩).toMonoidHom ↔ (⟨x, hxS⟩ : S) ∈ R.subgroupOf S := by
        rw [hfix]
      rw [Subgroup.mem_comap] at h1
      exact h1.symm
    simpa [Subgroup.mem_subgroupOf, Subgroup.normalizerMonoidHom_apply_apply_coe] using hmem
  intro x
  have hSx : x ∈ S ↔ g * x * g⁻¹ ∈ S := Subgroup.mem_normalizer_iff.mp hg x
  constructor
  · intro hx
    exact (key x (hRS hx)).mp hx
  · intro hx
    exact (key x (hSx.mpr (hRS hx))).mpr hx

end

section

variable {G : Type*} [Group G] {S : Subgroup G}

theorem conjAct_mul {α α' : MulAut S} {c c' : G} (h : ∀ m : S, (α m : G) = c * m * c⁻¹)
    (h' : ∀ m : S, (α' m : G) = c' * m * c'⁻¹) :
    ∀ m : S, ((α * α') m : G) = (c * c') * m * (c * c')⁻¹ := by
  intro m
  rw [MulAut.mul_apply, h, h']
  group

end

section

variable {G : Type} [Group G]

theorem conj_mem_normalizer_map {X : Subgroup G} {r : G}
    (hr : r ∈ Subgroup.normalizer (X : Set G)) (y : G) :
    y * r * y⁻¹ ∈ Subgroup.normalizer ((X.map (MulAut.conj y).toMonoidHom : Subgroup G) :
      Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro z
  have hmem : ∀ w : G, w ∈ X.map (MulAut.conj y).toMonoidHom ↔ y⁻¹ * w * y ∈ X := by
    intro w
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [MulAut.conj_apply, mul_assoc] using hx
    · intro hw
      exact ⟨y⁻¹ * w * y, hw, by simp [MulAut.conj_apply, mul_assoc]⟩
  rw [hmem, hmem]
  have e : y⁻¹ * (y * r * y⁻¹ * z * (y * r * y⁻¹)⁻¹) * y = r * (y⁻¹ * z * y) * r⁻¹ := by group
  rw [e]
  exact Subgroup.mem_normalizer_iff.mp hr _

theorem map_conj_closure_three (g a b c : G) :
    (Subgroup.closure ({a, b, c} : Set G)).map (MulAut.conj g).toMonoidHom =
      Subgroup.closure ({g * a * g⁻¹, g * b * g⁻¹, g * c * g⁻¹} : Set G) := by
  rw [MonoidHom.map_closure]
  congr 1
  simp [Set.image_insert_eq, Set.image_singleton]

theorem mem_conj_map {K : Subgroup G} {s x : G} :
    x ∈ K.map (MulAut.conj s).toMonoidHom ↔ s⁻¹ * x * s ∈ K := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem conj_mem_normalizer_of_mem_normalizer_map {X : Subgroup G} {s x : G}
    (hx : x ∈ Subgroup.normalizer
      ((X.map (MulAut.conj s⁻¹).toMonoidHom : Subgroup G) : Set G)) :
    s * x * s⁻¹ ∈ Subgroup.normalizer (X : Set G) := by
  have key : ∀ m : G, m ∈ X.map (MulAut.conj s⁻¹).toMonoidHom ↔ s * m * s⁻¹ ∈ X := by
    intro m
    constructor
    · rintro ⟨y, hy, rfl⟩
      change s * (s⁻¹ * y * s⁻¹⁻¹) * s⁻¹ ∈ X
      rwa [show s * (s⁻¹ * y * s⁻¹⁻¹) * s⁻¹ = y by group]
    · intro hm
      exact ⟨s * m * s⁻¹, hm, by
        change s⁻¹ * (s * m * s⁻¹) * s⁻¹⁻¹ = m
        group⟩
  rw [Subgroup.mem_normalizer_iff] at hx ⊢
  intro n
  have h1 := hx (s⁻¹ * n * s)
  rw [key, key] at h1
  rwa [show s * (s⁻¹ * n * s) * s⁻¹ = n by group,
    show s * (x * (s⁻¹ * n * s) * x⁻¹) * s⁻¹ = s * x * s⁻¹ * n * (s * x * s⁻¹)⁻¹ by group] at h1

omit [Finite G] in
theorem eq_map_conj_of_forall {P P' : Subgroup G} {k : G}
    (hk : ∀ x : G, x ∈ P' ↔ k⁻¹ * x * k ∈ P) : P' = P.map (MulAut.conj k).toMonoidHom := by
  ext x
  rw [hk x]
  constructor
  · intro hx
    refine ⟨k⁻¹ * x * k, hx, ?_⟩
    change k * (k⁻¹ * x * k) * k⁻¹ = x
    group
  · rintro ⟨y, hy, rfl⟩
    change k⁻¹ * (k * y * k⁻¹) * k ∈ P
    simpa [mul_assoc] using hy

omit [Finite G] in
theorem normalizer_le_normalizer_of_characteristic {S C : Subgroup G} (hCS : C ≤ S)
    (hchar : (C.subgroupOf S).Characteristic) :
    Subgroup.normalizer (S : Set G) ≤ Subgroup.normalizer (C : Set G) := by
  have hmaps : ∀ n ∈ Subgroup.normalizer (S : Set G), ∀ c ∈ C, n * c * n⁻¹ ∈ C := by
    intro n hn c hc
    have hfix := (Subgroup.characteristic_iff_map_eq.mp hchar)
      (S.normalizerMonoidHom ⟨n, hn⟩)
    have hmem : (S.normalizerMonoidHom ⟨n, hn⟩) ⟨c, hCS hc⟩ ∈ C.subgroupOf S := by
      rw [← hfix]
      exact Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr hc)
    exact Subgroup.mem_subgroupOf.mp hmem
  intro n hn
  refine Subgroup.mem_normalizer_iff.mpr fun c => ⟨hmaps n hn c, fun hc => ?_⟩
  have h := hmaps n⁻¹ (Subgroup.inv_mem _ hn) _ hc
  rwa [show n⁻¹ * (n * c * n⁻¹) * n⁻¹⁻¹ = c by group] at h

omit [Finite G] in
theorem normalizer_map_conj_le {X M : Subgroup G} (g : G)
    (h : Subgroup.normalizer (X : Set G) ≤ M) :
    Subgroup.normalizer ((X.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) ≤
      M.map (MulAut.conj g).toMonoidHom := by
  rw [← Subgroup.map_equiv_normalizer_eq X (MulAut.conj g)]
  exact Subgroup.map_mono h

end

section

variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

end

section

variable {H : Type u} [Group H]

theorem fusion_map_conj {A : Type*} [Group A] (P : Subgroup A) (ι : A →* H) (a : A) :
    (P.map (MulAut.conj a).toMonoidHom).map ι = (P.map ι).map (MulAut.conj (ι a)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]

end

section

variable {H : Type u} {G : Type v} [Group H] [Group G]

theorem characteristic_comap_equiv (e : H ≃* G) (L : Subgroup G)
    (hL : L.Characteristic) : (L.comap e.toMonoidHom).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro alpha x hx
  let beta : G ≃* G := (e.symm.trans alpha).trans e
  have hfixed := Subgroup.characteristic_iff_le_comap.mp hL beta hx
  change beta (e x) ∈ L at hfixed
  change e (alpha x) ∈ L
  simpa only [beta, MulEquiv.trans_apply, e.symm_apply_apply] using hfixed

end

section

variable {H : Type*} [Group H] [Finite H] {G : Type*} [Group G] (ψ : H →* G)

omit [Finite H] in
theorem subgroup_map_conjugate (A : Subgroup H) (h : H) :
    (A.map (MulAut.conj h).toMonoidHom).map ψ = (A.map ψ).map (MulAut.conj (ψ h)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

end

section

variable {H : Type} [Group H]

theorem mem_normalizer_of_characteristic {S U : Subgroup H} (hUS : U ≤ S)
    (hchar : (U.subgroupOf S).Characteristic) {g : H} (hg : g ∈ Subgroup.normalizer (S : Set H)) :
    g ∈ Subgroup.normalizer (U : Set H) := by
  have key : ∀ k ∈ Subgroup.normalizer (S : Set H), ∀ u ∈ U, k * u * k⁻¹ ∈ U := by
    intro k hk u hu
    have hkS : ∀ s ∈ S, k * s * k⁻¹ ∈ S := fun s hs => (Subgroup.mem_normalizer_iff.mp hk s).mp hs
    let φ : S ≃* S :=
      { toFun := fun s => ⟨k * s * k⁻¹, hkS s s.2⟩
        invFun := fun s => ⟨k⁻¹ * s * k, by
          have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hk) s.1).mp s.2
          simpa using this⟩
        left_inv := fun s => by ext; simp [mul_assoc]
        right_inv := fun s => by ext; simp [mul_assoc]
        map_mul' := fun x y => by ext; simp [mul_assoc] }
    have h1 : Subgroup.comap φ.toMonoidHom (U.subgroupOf S) = U.subgroupOf S := hchar.fixed φ
    have h2 : (⟨u, hUS hu⟩ : S) ∈ Subgroup.comap φ.toMonoidHom (U.subgroupOf S) := by
      rw [h1]
      exact hu
    exact h2
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key g hg x, fun hx => ?_⟩
  have := key g⁻¹ (Subgroup.inv_mem _ hg) _ hx
  simpa [mul_assoc] using this

end

section

variable {Q : Type} [Group Q]

theorem mem_of_map_inv {A B : Subgroup Q} {s : Q}
    (h : A.map (MulAut.conj s).toMonoidHom = B) {b : Q} (hb : b ∈ B) : s⁻¹ * b * s ∈ A := by
  rw [← h] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  simpa [MulAut.conj_apply, mul_assoc] using ha

end

section

variable {R : Type*} {R' : Type*} [Group R] [Group R']

theorem map_congr_symm_map_congr (e : R ≃* R') (A : Subgroup (MulAut R)) :
    (A.map (MulAut.congr e).toMonoidHom).map (MulAut.congr e.symm).toMonoidHom = A := by
  rw [Subgroup.map_map]
  convert Subgroup.map_id A
  ext φ x
  simp [MulAut.congr]

end

section

variable {V : Type} [Group V] [Finite V]

omit [Finite V] in
theorem mulAut_pow_apply_mem_of_stable {B : Subgroup V} {σ : MulAut V} (hσB : ∀ b ∈ B, σ b ∈ B) (j : ℕ) :
    ∀ b ∈ B, (σ ^ j) b ∈ B := by
  induction j with
  | zero => intro b hb; simpa using hb
  | succ j ih =>
    intro b hb
    rw [pow_succ', MulAut.mul_apply]
    exact hσB _ (ih b hb)

end

section

variable {W : Type*} [Group W]

theorem mem_map_mulAut {U : Subgroup W} {τ : MulAut W} {w : W} :
    w ∈ U.map τ.toMonoidHom ↔ τ⁻¹ w ∈ U := by
  rw [Subgroup.mem_map_equiv]
  rfl

end

section

variable {W : Type} [CommGroup W]

theorem pow_stable {X : MulAut W} {S : Subgroup W} (hSX : ∀ s ∈ S, X s ∈ S) :
    ∀ (k : ℕ), ∀ s ∈ S, (X ^ k) s ∈ S := by
  intro k
  induction k with
  | zero => intro s hs; simpa using hs
  | succ k ih => intro s hs; rw [pow_succ, MulAut.mul_apply]; exact ih _ (hSX s hs)

end

section

variable {X : Type*} {X' : Type*} [Group X] [Group X']

theorem nonempty_eqLocus_congr (e : X ≃* X') (α : MulAut X) :
    Nonempty (α.toMonoidHom.eqLocus (MonoidHom.id X) ≃*
      (MulAut.congr e α).toMonoidHom.eqLocus (MonoidHom.id X')) := by
  have hmap : (α.toMonoidHom.eqLocus (MonoidHom.id X)).map e.toMonoidHom =
      (MulAut.congr e α).toMonoidHom.eqLocus (MonoidHom.id X') := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : α y = y := hy
      show e (α (e.symm (e y))) = e y
      rw [MulEquiv.symm_apply_apply, hy']
    · intro hz
      have hz' : e (α (e.symm z)) = z := hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      show α (e.symm z) = e.symm z
      apply e.injective
      rw [MulEquiv.apply_symm_apply]
      exact hz'
  exact ⟨(e.subgroupMap _).trans (MulEquiv.subgroupCongr hmap)⟩

end

section

variable {X : Type} [Group X]

theorem a6vi_map_conj_injective (g : X) :
    Function.Injective (fun K : Subgroup X => K.map (MulAut.conj g).toMonoidHom) :=
  Subgroup.map_injective (MulEquiv.injective _)

theorem conj_mem_conjMap {L : Subgroup X} {k : X} (hk : k ∈ L) (ν : X) :
    ν * k * ν⁻¹ ∈ L.map (MulAut.conj ν).toMonoidHom :=
  ⟨k, hk, rfl⟩

end

section

variable {Γ : Type u} [Group Γ] [Finite Γ]

end

section

variable {Γ : Type*} [Group Γ]

end

section

variable {Γ : Type} [Group Γ]

theorem map_normal_of_characteristic {N : Subgroup Γ} [N.Normal] (C : Subgroup ↥N)
    [C.Characteristic] : (C.map N.subtype).Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨c, hc, rfl⟩ := hx
  have hchar : C.Characteristic := inferInstance
  have hmap := Subgroup.characteristic_iff_map_eq.mp hchar (MulAut.conjNormal g : MulAut ↥N)
  have hc' : (MulAut.conjNormal g : MulAut ↥N) c ∈ C := by
    rw [← hmap]
    exact ⟨c, hc, rfl⟩
  refine ⟨_, hc', ?_⟩
  rw [Subgroup.coe_subtype, MulAut.conjNormal_apply]

end

section

lemma a8g_addAutAdditive_apply {G : Type} [Group G] {Bs : Subgroup G}
    (A : Additive ↥Bs ≃+ Additive ↥Bs) (b : ↥Bs) :
    Additive.toMul (AddAutAdditive ↥Bs A) b = Additive.toMul (A (Additive.ofMul b)) := by
  rw [← AddAutAdditive_apply_apply]
  rfl

theorem bmDPS_closure_transport {K G H : Type*} [Group K] [Group G] [Group H]
    (ι : K →* G) (s : G →* H) (hs : Function.Injective s) (X : Subgroup K) (Y : Subgroup H)
    (hY : (X.map ι).map s = Y) (u : K) :
    ((X.map (MulAut.conj u).toMonoidHom).map ι).map s =
      Subgroup.map s (Subgroup.map (MulAut.conj (ι u)).toMonoidHom (Subgroup.comap s Y)) := by
  have hcomap : Subgroup.comap s Y = X.map ι := by
    apply le_antisymm
    · intro x hx
      rw [Subgroup.mem_comap] at hx
      rw [← hY] at hx
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
      rwa [hs hyx] at hy
    · intro x hx
      rw [Subgroup.mem_comap, ← hY]
      exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
  rw [hcomap]
  simp only [Subgroup.map_map]
  congr 1
  ext x
  simp [MonoidHom.comp_apply, MulAut.conj_apply, map_mul, map_inv]

theorem bmDPS_map_conj_comap {G H : Type*} [Group G] [Group H]
    (f : G →* H) (g : G) (L : Subgroup H) :
    Subgroup.map (MulAut.conj g).toMonoidHom (Subgroup.comap f L)
      = Subgroup.comap f (Subgroup.map (MulAut.conj (f g)).toMonoidHom L) := by
  have hconj : ∀ y : G, f (MulAut.conj g y) = MulAut.conj (f g) (f y) := by
    intro y
    simp [MulAut.conj_apply, map_mul, map_inv, mul_assoc]
  have hconj_inv : ∀ y : G, f (MulAut.conj g⁻¹ y) = (MulAut.conj (f g))⁻¹ (f y) := by
    intro y
    rw [MulAut.conj_apply, MulAut.conj_inv_apply]
    simp [map_mul, map_inv, inv_inv, mul_assoc]
  have hconj_inv' : ∀ y : G, (MulAut.conj (f g))⁻¹ (f y) = f (MulAut.conj g⁻¹ y) :=
    fun y => (hconj_inv y).symm
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_comap]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨f y, hy, (hconj y).symm⟩
  · rintro ⟨z, hz, hzx⟩
    refine ⟨MulAut.conj g⁻¹ x, ?_, ?_⟩
    · have hz_eq : f (MulAut.conj g⁻¹ x) = z := by
        rw [hconj_inv x, ← hzx, MulAut.conj_inv_apply]
        simp [MulAut.conj_apply, mul_assoc]
      rwa [hz_eq]
    · simp [MulAut.conj_apply, mul_assoc]

theorem burnsideF447_map_conj_self {G : Type} [Group G] {K : Subgroup G} {x : G} (hx : x ∈ K) :
    K.map (MulAut.conj x⁻¹).toMonoidHom = K := by
  ext y
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h := K.mul_mem (K.mul_mem (K.inv_mem hx) hk) hx
    simpa [MulAut.conj_apply] using h
  · intro hy
    refine ⟨x * y * x⁻¹, K.mul_mem (K.mul_mem hx hy) (K.inv_mem hx), ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    group

theorem coe_mulAut_pow_eq_one_iff {P : Type*} [Group P] {H : Subgroup P} (σ : MulAut H) (g : H)
    (n : ℕ) : ((σ g : H) : P) ^ n = 1 ↔ (g : P) ^ n = 1 := by
  rw [← Subgroup.coe_pow, ← Subgroup.coe_pow, ← map_pow, OneMemClass.coe_eq_one,
    OneMemClass.coe_eq_one, MulEquiv.map_eq_one_iff]

theorem comm_of_trivial_series {V : Type} [CommGroup V] {W : Subgroup V} {x y : MulAut V}
    (hx : ∀ w ∈ W, x w = w) (hy : ∀ w ∈ W, y w = w)
    (hx' : ∀ v, x v * v⁻¹ ∈ W) (hy' : ∀ v, y v * v⁻¹ ∈ W) : x * y = y * x := by
  ext v
  show x (y v) = y (x v)
  have e1 : x (y v) = x v * y v * v⁻¹ := by
    have h : y v = v * (y v * v⁻¹) := by rw [mul_left_comm, mul_inv_cancel, mul_one]
    calc x (y v) = x (v * (y v * v⁻¹)) := by rw [← h]
      _ = x v * x (y v * v⁻¹) := map_mul x _ _
      _ = x v * (y v * v⁻¹) := by rw [hx _ (hy' v)]
      _ = x v * y v * v⁻¹ := by rw [mul_assoc]
  have e2 : y (x v) = y v * x v * v⁻¹ := by
    have h : x v = v * (x v * v⁻¹) := by rw [mul_left_comm, mul_inv_cancel, mul_one]
    calc y (x v) = y (v * (x v * v⁻¹)) := by rw [← h]
      _ = y v * y (x v * v⁻¹) := map_mul y _ _
      _ = y v * (x v * v⁻¹) := by rw [hy _ (hx' v)]
      _ = y v * x v * v⁻¹ := by rw [mul_assoc]
  rw [e1, e2, mul_comm (x v)]

theorem conj_map {A B : Type} [Group A] [Group B] (f : A ≃* B)
    (K : Subgroup A) (g : A) :
    ((K.map f.toMonoidHom).map (MulAut.conj (f g)).toMonoidHom) =
      (K.map (MulAut.conj g).toMonoidHom).map f.toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, map_mul]

theorem conj_mem_of_char {X : Type} [Group X] {S U : Subgroup X} (hUS : U ≤ S)
    (hc : (U.subgroupOf S).Characteristic) {b : X} (hb : b ∈ Subgroup.normalizer (S : Set X))
    {u : X} (hu : u ∈ U) : b * u * b⁻¹ ∈ U := by
  have hbS : ∀ s, s ∈ S → b * s * b⁻¹ ∈ S := fun s hs =>
    ((Subgroup.mem_normalizer_iff.mp hb) s).mp hs
  let φ : S ≃* S :=
    { toFun := fun s => ⟨b * s * b⁻¹, hbS s s.2⟩
      invFun := fun s => ⟨b⁻¹ * s * b, by
        have := ((Subgroup.mem_normalizer_iff.mp (inv_mem hb)) s.1).mp s.2
        simpa using this⟩
      left_inv := fun s => by ext; simp [mul_assoc]
      right_inv := fun s => by ext; simp [mul_assoc]
      map_mul' := fun x y => by ext; simp [mul_assoc] }
  have h1 : Subgroup.comap φ.toMonoidHom (U.subgroupOf S) = U.subgroupOf S := hc.fixed φ
  have : (⟨u, hUS hu⟩ : S) ∈ Subgroup.comap φ.toMonoidHom (U.subgroupOf S) := by
    rw [h1]; exact hu
  exact this

theorem conj_mem_range_conj' {X : Type*} [Group X] (τ : MulAut X) {x : MulAut X}
    (hx : x ∈ (MulAut.conj : X →* MulAut X).range) :
    τ * x * τ⁻¹ ∈ (MulAut.conj : X →* MulAut X).range := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨τ y, ?_⟩
  ext m
  simp [MulAut.mul_apply, map_mul, map_inv]

theorem covtwob_map_conj_le {X : Type} [Group X] {C P : Subgroup X} {d : X} (hd : d ∈ C) (hP : P ≤ C) :
    P.map (MulAut.conj d).toMonoidHom ≤ C := by
  rintro _ ⟨x, hx, rfl⟩
  exact C.mul_mem (C.mul_mem hd (hP hx)) (C.inv_mem hd)

open scoped Pointwise in
theorem e6rf_map_subgroupOf_conj {G : Type*} [Group G] {H A : Subgroup G} (hH : H ≤ A)
    (g : A) :
    (H.subgroupOf A).map (MulAut.conj g).toMonoidHom =
      (H.map (MulAut.conj (g : G)).toMonoidHom).subgroupOf A := by
  change (MulAut.conj g) • (H.subgroupOf A) = (MulAut.conj (g : G) • H).subgroupOf A
  rw [Subgroup.conj_smul_subgroupOf hH g]

theorem evenTheta_map_range_le {K K' : Type} [Group K] [Group K'] (e : K ≃* K')
    {R : Subgroup (MulAut K)} (hR : R ≤ (MulAut.conj : K →* MulAut K).range) :
    R.map (MulAut.congr e).toMonoidHom ≤ (MulAut.conj : K' →* MulAut K').range := by
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨k, rfl⟩ := hR hα
  refine ⟨e k, ?_⟩
  ext x'
  simp [MulAut.congr_apply]

theorem ff_map_conj_eq_of_iff {H : Type} [Group H] {a : H} {U Q : Subgroup H}
    (h : ∀ x : H, x ∈ Q ↔ a⁻¹ * x * a ∈ U) :
    U.map (MulAut.conj a).toMonoidHom = Q := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine (h (a * u * a⁻¹)).mpr ?_
    rwa [show a⁻¹ * (a * u * a⁻¹) * a = u by group]
  · intro hx
    refine ⟨a⁻¹ * x * a, (h x).mp hx, ?_⟩
    show MulAut.conj a (a⁻¹ * x * a) = x
    rw [MulAut.conj_apply]
    group

theorem fixed_map_congr_iff {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (A : Subgroup (MulAut X)) (b : X) :
    (∀ w ∈ A.map (MulAut.congr e).toMonoidHom, w (e b) = e b) ↔ ∀ ψ ∈ A, ψ b = b := by
  constructor
  · intro h ψ hψ
    have h1 := h _ ⟨ψ, hψ, rfl⟩
    change e (ψ (e.symm (e b))) = e b at h1
    rw [MulEquiv.symm_apply_apply] at h1
    exact e.injective h1
  · rintro h w hw
    obtain ⟨ψ, hψ, rfl⟩ := hw
    change e (ψ (e.symm (e b))) = e b
    rw [MulEquiv.symm_apply_apply, h ψ hψ]

theorem g5_conj_conj_map {C : Type*} [Group C] (S : Subgroup C) (a : C) :
    (S.map (MulAut.conj : C →* MulAut C)).map (MulAut.conj (MulAut.conj a)).toMonoidHom
      = (S.map (MulAut.conj a).toMonoidHom).map (MulAut.conj : C →* MulAut C) :=
  (Subgroup.map_map_conj S (MulAut.conj : C →* MulAut C) a).symm

lemma ggInducedBy_pow_apply {G : Type} [Group G] {Bs : Subgroup G}
    {r : MulAut ↥Bs} {n : G}
    (hnr : ∀ b : ↥Bs, ((r b : ↥Bs) : G) = n * b * n⁻¹) (k : ℕ) (b : ↥Bs) :
    (((r ^ k) b : ↥Bs) : G) = n ^ k * (b : G) * (n ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, hnr ((r ^ k) b), ih]
    group

theorem ggLeviDatum_map_conj {E : Type*} [Group E] (S : Subgroup E) (u : E) (hu : u ∈ S) :
    Subgroup.map (MulAut.conj u).toMonoidHom S = S := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hu hy) (Subgroup.inv_mem _ hu)
  · intro x hx
    refine Subgroup.mem_map.mpr ⟨u⁻¹ * x * u, ?_, ?_⟩
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hx) hu
    · show u * (u⁻¹ * x * u) * u⁻¹ = x
      group

theorem ggStBb_map_map_conj {M M' : Type*} [Group M] [Group M'] (φ : M →* M') (S : Subgroup M)
    (v : M) : (S.map φ).map (MulAut.conj (φ v)).toMonoidHom =
      (S.map (MulAut.conj v).toMonoidHom).map φ := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [map_mul, map_inv]

theorem ggTP_phi_apply_self {G : Type} [Group G] {Bs : Subgroup G} {φ : MulAut ↥Bs}
    (hφ2 : φ ^ 2 = 1) (b : ↥Bs) : φ (φ b) = b := by
  have h := congrArg (fun ψ : MulAut ↥Bs => ψ b) hφ2
  rw [pow_two, MulAut.mul_apply, MulAut.one_apply] at h
  exact h

open scoped Pointwise in
theorem hconjugate_family_unique_of_weak_ti
    {G : Type u} [Group G] (U : Subgroup G)
    (hweakTI : ∀ y : G, y ∈ U → y ≠ 1 → ∀ g : G,
      g * y * g⁻¹ ∈ U → g ∈ Subgroup.normalizer (U : Set G)) :
    ∀ x : G, x ≠ 1 → ∀ g₁ g₂,
      x ∈ U.map (MulAut.conj g₁).toMonoidHom →
      x ∈ U.map (MulAut.conj g₂).toMonoidHom →
      U.map (MulAut.conj g₁).toMonoidHom =
        U.map (MulAut.conj g₂).toMonoidHom := by
  intro x hx g₁ g₂ hx₁ hx₂
  rcases hx₁ with ⟨a, haU, ha⟩
  rcases hx₂ with ⟨b, hbU, hb⟩
  have ha' : g₁ * a * g₁⁻¹ = x := by
    simpa [MulAut.conj_apply] using ha
  have hb' : g₂ * b * g₂⁻¹ = x := by
    simpa [MulAut.conj_apply] using hb
  have ha_ne : a ≠ 1 := by
    intro ha_one
    apply hx
    rw [← ha']
    simp [ha_one]
  have hb_ne : b ≠ 1 := by
    intro hb_one
    apply hx
    rw [← hb']
    simp [hb_one]
  let g : G := g₁⁻¹ * g₂
  have hconj : g * b * g⁻¹ = a := by
    change (g₁⁻¹ * g₂) * b * (g₁⁻¹ * g₂)⁻¹ = a
    calc
      (g₁⁻¹ * g₂) * b * (g₁⁻¹ * g₂)⁻¹ =
          g₁⁻¹ * (g₂ * b * g₂⁻¹) * g₁ := by group
      _ = g₁⁻¹ * x * g₁ := by rw [hb']
      _ = a := by rw [← ha']; group
  have hgN : g ∈ Subgroup.normalizer (U : Set G) :=
    hweakTI b hbU hb_ne g (by simpa [hconj] using haU)
  have hmapg :
      U.map (MulAut.conj g).toMonoidHom = U := by
    rw [← Subgroup.conjAct_pointwise_smul_iff] at hgN
    change U.map (MulAut.conj g).toMonoidHom = U at hgN
    exact hgN
  have hgprod : g₁ * g = g₂ := by
    simp [g]
  calc
    U.map (MulAut.conj g₁).toMonoidHom =
        (U.map (MulAut.conj g).toMonoidHom).map
          (MulAut.conj g₁).toMonoidHom := by rw [hmapg]
    _ = U.map (MulAut.conj (g₁ * g)).toMonoidHom := by
      rw [Subgroup.map_map]
      congr 1
      ext y
      simp [MulAut.conj_apply, mul_assoc]
    _ = U.map (MulAut.conj g₂).toMonoidHom := by rw [hgprod]

theorem iff_of_map_eq {G : Type*} [Group G] (τ : MulAut G) {S : Subgroup G}
    (hS : S.map τ.toMonoidHom = S) (b : G) : b ∈ S ↔ τ b ∈ S := by
  constructor
  · intro hb
    rw [← hS]
    exact Subgroup.mem_map_of_mem τ.toMonoidHom hb
  · intro hb
    rw [← hS] at hb
    obtain ⟨b', hb', he⟩ := Subgroup.mem_map.mp hb
    rw [← τ.injective he]
    exact hb'

lemma l04fD4_perm_normal_abelian_bot {N : ℕ} (hN : 5 ≤ N)
    (H : Subgroup (Equiv.Perm (Fin N))) [H.Normal]
    (hab : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) : H = ⊥ := by
  by_contra hne
  have hnt : Nontrivial ↥H := (Subgroup.nontrivial_iff_ne_bot H).mpr hne
  have hle : alternatingGroup (Fin N) ≤ H :=
    Equiv.Perm.alternatingGroup_le_of_normal (α := Fin N) (N := H) (by simpa using hN)
      (inferInstance : Nontrivial ↥H)
  have : Nontrivial (Fin N) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hcomm : ⁅alternatingGroup (Fin N), alternatingGroup (Fin N)⁆ = ⊥ := by
    rw [Subgroup.commutator_self_eq_bot_iff]
    exact isMulCommutative_iff.mpr (fun (a b : ↥(alternatingGroup (Fin N))) =>
      Subtype.ext (hab a.1 (hle a.2) b.1 (hle b.2)))
  have hA : alternatingGroup (Fin N) = ⊥ := by
    have h := commutator_alternatingGroup_eq_self (α := Fin N) (by simpa using hN)
    rw [hcomm] at h
    exact h.symm
  have hfac : 120 ≤ N.factorial := by
    have h := Nat.factorial_le hN
    norm_num at h
    exact h
  have h2 := two_mul_nat_card_alternatingGroup (α := Fin N)
  rw [hA] at h2
  have hbot : Nat.card (⊥ : Subgroup (Equiv.Perm (Fin N))) = 1 := by simp
  rw [hbot, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h2
  omega

theorem l05nBL_closure_conj {E : Type} [Group E] (S : Subgroup E) (u : E) (hu : u ∈ S) :
    Subgroup.map (MulAut.conj u).toMonoidHom S = S := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hu hy) (Subgroup.inv_mem _ hu)
  · intro x hx
    refine Subgroup.mem_map.mpr ⟨u⁻¹ * x * u, ?_, ?_⟩
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hx) hu
    · show u * (u⁻¹ * x * u) * u⁻¹ = x
      group

theorem l6aR_fix_closure {E : Type*} [Group E] {S : Set (MulAut E)} {b : E}
    (hb : ∀ ψ ∈ S, ψ b = b) : ∀ ψ ∈ Subgroup.closure S, ψ b = b := by
  intro ψ hψ
  have hle : Subgroup.closure S ≤ MulAction.stabilizer (MulAut E) b := by
    rw [Subgroup.closure_le]
    exact hb
  exact hle hψ

theorem lfc_range_comp_conj {K G : Type*} [Group K] [Group G] (ψ : K →* G) (u : K) :
    (ψ.comp (MulAut.conj u).toMonoidHom).range = ψ.range := by
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (MulAut.conj u).surjective,
    Subgroup.map_top]

lemma map_automorphism_symm_map {G : Type*} [Group G] (H : Subgroup G) (e : MulAut G) :
    (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by
  rw [Subgroup.map_map]
  have h : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x
    simp
  rw [h, Subgroup.map_id]

theorem map_coe_mulAut_one {Q : Type*} [Group Q] (S : Subgroup Q) :
    Subgroup.map ((1 : MulAut Q) : Q →* Q) S = S := by
  ext x
  simp only [Subgroup.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem map_conj_inv_eq_self {X : Type} [Group X] {L : Subgroup X} {a : X}
    (h : L.map (MulAut.conj a).toMonoidHom = L) :
    L.map (MulAut.conj a⁻¹).toMonoidHom = L :=
  Subgroup.mem_normalizer_iff_map_conj_eq.1
    (inv_mem (Subgroup.mem_normalizer_iff_map_conj_eq.2 h))

theorem map_inv_of_map_eq {G : Type*} [Group G] {U : Subgroup G} {β : MulAut G}
    (h : U.map β.toMonoidHom = U) : U.map β⁻¹.toMonoidHom = U := by
  ext y
  rw [Subgroup.mem_map_equiv]
  have h1 := (Subgroup.ext_iff.mp h (β y)).symm
  rw [Subgroup.mem_map_equiv] at h1
  have h2 : (β⁻¹).symm = β := rfl
  rw [h2]
  simpa using h1

lemma map_map_symm_mulAut {H : Type} [Group H] (c : MulAut H) (U : Subgroup H) :
    (U.map c.toMonoidHom).map c.symm.toMonoidHom = U := by
  rw [Subgroup.map_map]
  have h : c.symm.toMonoidHom.comp c.toMonoidHom = MonoidHom.id H := by
    ext x
    exact MulEquiv.symm_apply_apply c x
  rw [h, Subgroup.map_id]

theorem map_mulAut_map_conj {G : Type*} [Group G] (S : Subgroup G) (g : G)
    (e : MulAut G) :
    (S.map (MulAut.conj g).toMonoidHom).map e.toMonoidHom =
      (S.map e.toMonoidHom).map (MulAut.conj (e g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

lemma mem_conj_of_map_conj_eq {W : Type} [CommGroup W] {Y : Subgroup (MulAut W)}
    {e : MulAut W} (heN : Y.map (MulAut.conj e).toMonoidHom = Y) {y : MulAut W}
    (hy : y ∈ Y) : e * y * e⁻¹ ∈ Y := by
  have h : (MulAut.conj e) y ∈ Y.map (MulAut.conj e).toMonoidHom :=
    Subgroup.mem_map.mpr ⟨y, hy, rfl⟩
  rw [heN] at h
  simpa [MulAut.conj_apply] using h

theorem mem_conj_range_of_congr {L H : Type} [Group L] [Group H] (ψ : L ≃* H)
    (α : MulAut L) (h : MulAut.congr ψ α ∈ (MulAut.conj : H →* MulAut H).range) :
    α ∈ (MulAut.conj : L →* MulAut L).range := by
  obtain ⟨g, hg⟩ := h
  refine ⟨ψ.symm g, ?_⟩
  ext y
  apply ψ.injective
  have hy : g * ψ y * g⁻¹ = ψ (α y) := by
    have h' := congrArg (fun φ : MulAut H => φ (ψ y)) hg
    simpa [MulAut.conj_apply, MulAut.congr_apply, MulEquiv.trans_apply] using h'
  simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]
  exact hy

theorem mem_normalClosure_of_isConj {Q : Type} [Group Q] {t a : Q} (ha : IsConj t a) :
    a ∈ Subgroup.normalClosure ({t} : Set Q) :=
  Subgroup.conjugatesOfSet_subset_normalClosure
    (Group.mem_conjugatesOfSet_iff.mpr ⟨t, rfl, ha⟩)

/-- An element normalizing a subgroup also normalizes the ambient image of
each characteristic subgroup. -/
theorem mem_normalizer_characteristic_map_subtype
    {G : Type*} [Group G]
    (T : Subgroup G) (Y : Subgroup T) (hY : Y.Characteristic)
    {u : G} (huT : u ∈ Subgroup.normalizer (T : Set G)) :
    u ∈ Subgroup.normalizer (Y.map T.subtype : Set G) := by
  have hforward : ∀ {g : G},
      g ∈ Subgroup.normalizer (T : Set G) →
      ∀ {x : G}, x ∈ Y.map T.subtype →
        g * x * g⁻¹ ∈ Y.map T.subtype := by
    intro g hg x hx
    rcases Subgroup.mem_map.mp hx with ⟨xT, hxY, rfl⟩
    let gN : Subgroup.normalizer (T : Set G) := ⟨g, hg⟩
    let alpha : MulAut T := T.normalizerMonoidHom gN
    have hfix : Y.map alpha.toMonoidHom = Y :=
      Subgroup.characteristic_iff_map_eq.mp hY alpha
    have halpha : alpha xT ∈ Y := by
      rw [← hfix]
      exact Subgroup.mem_map_of_mem alpha.toMonoidHom hxY
    refine Subgroup.mem_map.mpr ⟨alpha xT, halpha, ?_⟩
    rfl
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · exact hforward huT
  · intro hx
    have huInvT : u⁻¹ ∈ Subgroup.normalizer (T : Set G) :=
      (Subgroup.normalizer (T : Set G)).inv_mem huT
    have hback := hforward huInvT hx
    simpa [mul_assoc] using hback

lemma mem_normalizer_conj_of_map_eq {G : Type*} [Group G] {H K : Subgroup G} {c w : G}
    (hw : K.map (MulAut.conj w).toMonoidHom = K)
    (hK : H = K.map (MulAut.conj c⁻¹).toMonoidHom) :
    c⁻¹ * w * c ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, hK, Subgroup.map_map]
  have hcomp : (MulAut.conj (c⁻¹ * w * c)).toMonoidHom.comp
      (MulAut.conj c⁻¹).toMonoidHom =
      (MulAut.conj c⁻¹).toMonoidHom.comp (MulAut.conj w).toMonoidHom := by
    ext x
    simp only [MonoidHom.comp_apply, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
    group
  change K.map ((MulAut.conj (c⁻¹ * w * c)).toMonoidHom.comp
    (MulAut.conj c⁻¹).toMonoidHom) = K.map ((MulAut.conj c⁻¹).toMonoidHom)
  rw [hcomp, ← Subgroup.map_map]
  rw [hw]

theorem mem_normalizer_map_conj_iff'' {G : Type*} [Group G] {L : Subgroup G} {g h : G} :
    h ∈ Subgroup.normalizer ((L.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) ↔
      g⁻¹ * h * g ∈ Subgroup.normalizer (L : Set G) := by
  rw [← Subgroup.map_equiv_normalizer_eq L (MulAut.conj g), Subgroup.mem_map_equiv]
  have hsymm : (MulAut.conj g).symm h = g⁻¹ * h * g := by
    rw [MulEquiv.symm_apply_eq]
    simp only [MulAut.conj_apply]
    group
  rw [hsymm]

theorem normalizer_le_normalizer_characteristic_map
    {G : Type*} [Group G] (overgroup : Subgroup G) (internalGroup : Subgroup overgroup)
    (hcharacteristic : internalGroup.Characteristic) :
    Subgroup.normalizer (overgroup : Set G) ≤
      Subgroup.normalizer (Subgroup.map overgroup.subtype internalGroup : Set G) := by
  intro element helement
  let normalizingElement : Subgroup.normalizer (overgroup : Set G) := ⟨element, helement⟩
  let automorphism := overgroup.normalizerMonoidHom normalizingElement
  have hpreserves := Subgroup.characteristic_iff_map_eq.mp hcharacteristic automorphism
  have hhom : (MulAut.conj element).toMonoidHom.comp overgroup.subtype =
      overgroup.subtype.comp automorphism.toMonoidHom := by
    ext value
    exact (Subgroup.normalizerMonoidHom_apply_apply_coe overgroup normalizingElement value).symm
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change Subgroup.map (MulAut.conj element).toMonoidHom
    (Subgroup.map overgroup.subtype internalGroup) = _
  rw [Subgroup.map_map, hhom, ← Subgroup.map_map, hpreserves]

theorem pa450010_map_conj_D {G : Type*} [Group G] {M : Subgroup G} {v : G}
    (hv : ∀ m ∈ M, v * m * v⁻¹ ∈ M) (hv' : ∀ m ∈ M, v⁻¹ * m * v⁻¹⁻¹ ∈ M) :
    M.map (MulAut.conj v).toMonoidHom = M := by
  ext y
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact hv m hm
  · intro hy
    refine ⟨v⁻¹ * y * v⁻¹⁻¹, hv' y hy, ?_⟩
    show v * (v⁻¹ * y * v⁻¹⁻¹) * v⁻¹ = y
    group

/-- The kernel of the `d`-th power map in a commutative group is
characteristic. -/
theorem power_kernel_characteristic
    {H : Type*} [CommGroup H] (d : Nat) :
    ((powMonoidHom d : H →* H).ker).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro e
  ext x
  constructor
  · intro hx
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hy' : y ^ d = 1 := by
      simpa [powMonoidHom_apply] using hy
    have hmap := congrArg e.toMonoidHom hy'
    simpa [powMonoidHom_apply] using hmap
  · intro hx
    refine Subgroup.mem_map.mpr ⟨e.symm x, ?_, ?_⟩
    · have hx' : x ^ d = 1 := by
        simpa [powMonoidHom_apply] using hx
      have hmap := congrArg e.symm.toMonoidHom hx'
      simpa [powMonoidHom_apply] using hmap
    · simp

theorem r5oprd_conj_mem_of_eq {G : Type} [Group G] {K₁ K₂ : Subgroup G} {x y : G}
    (hx : K₁.map (MulAut.conj x).toMonoidHom = K₂)
    (hy : K₁.map (MulAut.conj y).toMonoidHom = K₂) :
    y⁻¹ * x ∈ Subgroup.normalizer (K₁ : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  change K₁.map (MulAut.conj (y⁻¹ * x)).toMonoidHom = K₁
  have hcomp : K₁.map (MulAut.conj (y⁻¹ * x)).toMonoidHom =
      (K₁.map (MulAut.conj x).toMonoidHom).map (MulAut.conj y⁻¹).toMonoidHom := by
    rw [Subgroup.map_map]
    have h : (MulAut.conj (y⁻¹ * x)).toMonoidHom =
        (MulAut.conj y⁻¹).toMonoidHom.comp (MulAut.conj x).toMonoidHom := by
      ext z
      simp [MulAut.conj_apply, mul_assoc]
    rw [h]
  rw [hcomp, hx]
  have hcancel : (K₂.map (MulAut.conj y⁻¹).toMonoidHom) = K₁ := by
    have h1 : (K₁.map (MulAut.conj y).toMonoidHom).map (MulAut.conj y⁻¹).toMonoidHom = K₁ := by
      rw [Subgroup.map_map]
      have h : (MulAut.conj y⁻¹).toMonoidHom.comp (MulAut.conj y).toMonoidHom =
          MonoidHom.id G := by
        ext z
        simp [MulAut.conj_apply, mul_assoc]
      rw [h, Subgroup.map_id]
    rwa [hy] at h1
  exact hcancel

theorem r871swp_map_pow_eq_self {G : Type} [Group G] {S : Subgroup G} {g : MulAut G}
    (h : S.map g.toMonoidHom = S) (n : ℕ) : S.map (g ^ n).toMonoidHom = S := by
  induction n with
  | zero =>
    change S.map (MonoidHom.id G) = S
    exact Subgroup.map_id S
  | succ m ih =>
    rw [pow_succ]
    rw [show (g ^ m * g).toMonoidHom = (g ^ m).toMonoidHom.comp g.toMonoidHom from rfl]
    rw [← Subgroup.map_map, h, ih]

theorem rckRPirg_subgroupOf_map_conj {G : Type*} [Group G] {H P : Subgroup G}
    (hP : P ≤ H) (y : H) :
    (P.map (MulAut.conj (y : G)).toMonoidHom).subgroupOf H =
      (P.subgroupOf H).map (MulAut.conj y).toMonoidHom := by
  ext z
  constructor
  · intro hz
    rw [Subgroup.mem_subgroupOf] at hz
    obtain ⟨p, hp, hpz⟩ := Subgroup.mem_map.mp hz
    refine Subgroup.mem_map.mpr ⟨⟨p, hP hp⟩, hp, ?_⟩
    exact Subtype.ext hpz
  · rintro ⟨p, hp, rfl⟩
    rw [Subgroup.mem_subgroupOf]
    exact Subgroup.mem_map.mpr ⟨(p : G), hp, rfl⟩

theorem s15_Three_map_conj_subgroupOf {H : Type} [Group H] {S K : Subgroup H}
    (hK : K ≤ S) {φ : H} (hφ : φ ∈ S) :
    (K.map (MulAut.conj φ).toMonoidHom).subgroupOf S =
      (K.subgroupOf S).map (MulAut.conj (⟨φ, hφ⟩ : ↥S)).toMonoidHom := by
  ext x
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.mem_map]
  constructor
  · rintro ⟨k, hk, hkx⟩
    refine ⟨⟨k, hK hk⟩, Subgroup.mem_subgroupOf.2 hk, ?_⟩
    apply Subtype.ext
    simpa [MulAut.conj_apply] using hkx
  · rintro ⟨k, hk, hkx⟩
    refine ⟨(k : H), Subgroup.mem_subgroupOf.1 hk, ?_⟩
    simpa [MulAut.conj_apply] using congrArg Subtype.val hkx

theorem s1611e3_nine_map_conj_one {W : Type*} [Group W] (A : Subgroup (MulAut W)) :
    A.map (MulAut.conj (1 : MulAut W)).toMonoidHom = A := by
  ext z
  simp [Subgroup.mem_map]

theorem s16c1b_map_conj_inv_map_conj {W : Type} [CommGroup W]
    (H : Subgroup (MulAut W)) (h : MulAut W) :
    (H.map (MulAut.conj h).toMonoidHom).map (MulAut.conj h⁻¹).toMonoidHom = H := by
  let c : MulAut W →* MulAut W := (MulAut.conj h).toMonoidHom
  let c' : MulAut W →* MulAut W := (MulAut.conj h⁻¹).toMonoidHom
  have hc'c : c'.comp c = MonoidHom.id (MulAut W) := by
    ext x; simp [c, c', MulAut.conj_apply, mul_assoc]
  rw [Subgroup.map_map H c' c, hc'c, Subgroup.map_id]

theorem s16c6_map_conj_le_iff {G : Type} [Group G] (g : G) {A B : Subgroup G} :
    A.map (MulAut.conj g).toMonoidHom ≤ B.map (MulAut.conj g).toMonoidHom ↔ A ≤ B := by
  constructor
  · intro hle
    exact (Subgroup.map_le_map_iff_of_injective (MulAut.conj g).injective).mp hle
  · exact Subgroup.map_mono

theorem s16e_core_normal_subgroupOf {W : Type} [CommGroup W]
    {A L : Subgroup (MulAut W)} (h : ∀ g ∈ A, L.map (MulAut.conj g).toMonoidHom = L) :
    (L.subgroupOf A).Normal := by
  constructor
  intro n hn g
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  have hg := h g g.2
  have hmem : (MulAut.conj (g : MulAut W)).toMonoidHom (n : MulAut W) ∈
      L.map (MulAut.conj (g : MulAut W)).toMonoidHom := Subgroup.mem_map_of_mem _ hn
  rw [hg] at hmem
  simpa [MulAut.conj_apply] using hmem

theorem s16h_sl4tf_nx_eq {W : Type} [CommGroup W]
    {X L L' : Subgroup (MulAut W)} (hLL' : L ≠ L')
    (hperm : ∀ x ∈ X,
      (L.map (MulAut.conj x).toMonoidHom = L ∧ L'.map (MulAut.conj x).toMonoidHom = L') ∨
      (L.map (MulAut.conj x).toMonoidHom = L' ∧ L'.map (MulAut.conj x).toMonoidHom = L)) :
    X ⊓ Subgroup.normalizer (L : Set (MulAut W)) =
      X ⊓ Subgroup.normalizer (L' : Set (MulAut W)) := by
  have memN : ∀ {H : Subgroup (MulAut W)} {y : MulAut W},
      y ∈ Subgroup.normalizer (H : Set (MulAut W)) ↔
        H.map (MulAut.conj y).toMonoidHom = H := by
    intro H y
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    exact Iff.rfl
  ext y
  constructor
  · rintro ⟨hyX, hyN⟩
    refine ⟨hyX, ?_⟩
    rcases hperm y hyX with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact memN.mpr h2
    · exact (hLL' ((memN.mp hyN).symm.trans h1)).elim
  · rintro ⟨hyX, hyN⟩
    refine ⟨hyX, ?_⟩
    rcases hperm y hyX with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact memN.mpr h1
    · exact (hLL' (((memN.mp hyN).symm.trans h2).symm)).elim

theorem s16n9b_map_conj_map_conj {T : Type*} [CommGroup T] (A : Subgroup (MulAut T))
    (x y : MulAut T) :
    (A.map (MulAut.conj x).toMonoidHom).map (MulAut.conj y).toMonoidHom =
      A.map (MulAut.conj (y * x)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1

theorem s16t_ten_map_conj_eq {T : Type} [CommGroup T] {X A : Subgroup (MulAut T)}
    (hAn : ∀ m ∈ X, ∀ a ∈ A, m * a * m⁻¹ ∈ A) {m : MulAut T} (hm : m ∈ X) :
    A.map (MulAut.conj m).toMonoidHom = A := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact hAn m hm a ha
  · intro a ha
    refine ⟨m⁻¹ * a * m⁻¹⁻¹, ?_, ?_⟩
    · exact hAn m⁻¹ (X.inv_mem hm) a ha
    · simp [MulAut.conj_apply, mul_assoc]

theorem sec8t84_normalizer_map {G : Type} [Group G] (H : Subgroup G) (g : G) :
    Subgroup.normalizer ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
      (Subgroup.normalizer (H : Set G)).map (MulAut.conj g).toMonoidHom := by
  refine le_antisymm ?_ (Subgroup.le_normalizer_map (H := H)
    (f := (MulAut.conj g).toMonoidHom))
  have hcomp : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
      MonoidHom.id G := by
    ext x
    simp [MulAut.conj_apply]
    group
  have hH : (H.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = H := by
    rw [Subgroup.map_map, hcomp, Subgroup.map_id]
  have hle := Subgroup.le_normalizer_map (H := H.map (MulAut.conj g).toMonoidHom)
    (f := (MulAut.conj g⁻¹).toMonoidHom)
  rw [hH] at hle
  have h2 := Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom) hle
  rw [Subgroup.map_map] at h2
  have hcomp' : (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom =
      MonoidHom.id G := by
    ext x
    simp [MulAut.conj_apply]
    group
  rw [hcomp', Subgroup.map_id] at h2
  exact h2

theorem spUCited_normalizer_map_eq {G : Type} [Group G] (φ : MulAut G) (H : Subgroup G) :
    (Subgroup.normalizer (H : Set G)).map φ.toMonoidHom =
      Subgroup.normalizer ((H.map φ.toMonoidHom : Subgroup G) : Set G) :=
  Subgroup.map_equiv_normalizer_eq H φ

theorem stab_pow {T : Type} [CommGroup T] {S : Subgroup T}
    {φ : MulAut T} (h : ∀ s ∈ S, φ s ∈ S) (n : ℕ) : ∀ s ∈ S, (φ ^ n) s ∈ S := by
  induction n with
  | zero => intro s hs; simpa using hs
  | succ n ih =>
    intro s hs
    rw [pow_succ, MulAut.mul_apply]
    exact ih (φ s) (h s hs)

theorem subnormal_bot_top_mem {A B : Type*} [Group A] [Group B] (b : B) :
    (((1 : A), b) : A × B) ∈ (⊥ : Subgroup A).prod (⊤ : Subgroup B) :=
  Subgroup.mem_prod.mpr ⟨Subgroup.mem_bot.mpr rfl, Subgroup.mem_top b⟩

theorem subnormal_top_bot_mem {A B : Type*} [Group A] [Group B] (a : A) :
    ((a, (1 : B)) : A × B) ∈ (⊤ : Subgroup A).prod (⊥ : Subgroup B) :=
  Subgroup.mem_prod.mpr ⟨Subgroup.mem_top a, Subgroup.mem_bot.mpr rfl⟩

theorem swap_map_eq_of_mem_normalizer {H : Type} [Group H] {a : H} {U : Subgroup H}
    (ha : a ∈ Subgroup.normalizer (U : Set H)) :
    U.map (MulAut.conj a).toMonoidHom = U := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [MulAut.conj_apply] using (Subgroup.mem_normalizer_iff.mp ha u).mp hu
  · intro hx
    refine ⟨a⁻¹ * x * a, (Subgroup.mem_normalizer_iff.mp ha (a⁻¹ * x * a)).mpr ?_, ?_⟩
    · rw [show a * (a⁻¹ * x * a) * a⁻¹ = x by group]
      exact hx
    · show MulAut.conj a (a⁻¹ * x * a) = x
      rw [MulAut.conj_apply]
      group

theorem t1428_map_congr {A B : Type} [Group A] [Group B] (e : A ≃* B) (α : MulAut A)
    (J : Subgroup A) :
    (J.map (e : A →* B)).map (MulAut.congr e α).toMonoidHom =
      (J.map α.toMonoidHom).map (e : A →* B) := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext a
  simp [MulAut.congr_apply]

theorem transport_mem_range {S C : Type} [Group S] [Group C] (e : S ≃* C)
    (H : ∀ β : MulAut C, β ^ 3 = 1 → β ∈ (MulAut.conj : C →* MulAut C).range)
    (E : Subgroup (MulAut S)) (hE : ∀ x ∈ E, x ^ 3 = 1) :
    E ≤ (MulAut.conj : S →* MulAut S).range := by
  intro α hα
  have h3 : MulAut.congr e α ^ 3 = 1 := by
    rw [← map_pow, hE α hα, map_one]
  obtain ⟨c, hc⟩ := H _ h3
  refine ⟨e.symm c, MulEquiv.ext fun s => ?_⟩
  have hx := congrArg (fun φ : MulAut C => φ (e s)) hc
  simp only [MulAut.conj_apply, MulAut.congr_apply, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply] at hx
  have hy : e.symm (c * e s * c⁻¹) = α s := by
    rw [hx, MulEquiv.symm_apply_apply]
  rw [← hy]
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply, MulAut.conj_apply]

theorem uc22pdiag_map_map_conj {G : Type} [Group G] (φ : MulAut G) (h : G) (M : Subgroup G) :
    (M.map (MulAut.conj h).toMonoidHom).map φ.toMonoidHom =
      (M.map φ.toMonoidHom).map (MulAut.conj (φ h)).toMonoidHom := by
  have hcomp : φ.toMonoidHom.comp (MulAut.conj h).toMonoidHom =
      (MulAut.conj (φ h)).toMonoidHom.comp φ.toMonoidHom := by
    ext x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      map_mul, map_inv]
  rw [Subgroup.map_map, hcomp]
  exact (Subgroup.map_map M ((MulAut.conj (φ h)).toMonoidHom) (φ.toMonoidHom)).symm

theorem uc22r3e5c_conj_inv_mul_conj_map_of_map {G : Type*} [Group G] (τ κ : MulAut G) {ℓ ℓ' : Subgroup G}
    (hτ : ℓ.map τ.toMonoidHom = ℓ') (hκ : ℓ'.map κ.toMonoidHom = ℓ') :
    ℓ.map (τ⁻¹ * κ * τ).toMonoidHom = ℓ := by
  have h1 : (τ⁻¹ * κ * τ).toMonoidHom =
      τ⁻¹.toMonoidHom.comp (κ.toMonoidHom.comp τ.toMonoidHom) := rfl
  have h2 : τ⁻¹.toMonoidHom.comp τ.toMonoidHom = MonoidHom.id G := by
    ext x
    simp
  rw [h1, ← Subgroup.map_map, ← Subgroup.map_map, hτ, hκ, ← hτ, Subgroup.map_map, h2,
    Subgroup.map_id]

theorem uc22r3e5c_map_fst_prod {A B : Type} [Group A] [Group B] (P : Subgroup A)
    (Q : Subgroup B) : (P.prod Q).map (MonoidHom.fst A B) = P := by
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, hx, rfl⟩
    exact (Subgroup.mem_prod.mp hx).1
  · intro hx
    exact ⟨(x, 1), Subgroup.mem_prod.mpr ⟨hx, Q.one_mem⟩, rfl⟩

theorem uc22r3e5c_map_snd_prod {A B : Type} [Group A] [Group B] (P : Subgroup A)
    (Q : Subgroup B) : (P.prod Q).map (MonoidHom.snd A B) = Q := by
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, hx, rfl⟩
    exact (Subgroup.mem_prod.mp hx).2
  · intro hx
    exact ⟨(1, x), Subgroup.mem_prod.mpr ⟨P.one_mem, hx⟩, rfl⟩

theorem uc22r3e5c_transport_pow_conclusion {S M : Type*} [Group S] [Group M]
    (ε : S ≃* M) {α : MulAut S} {β : MulAut M} (hβ : ∀ x : S, β (ε x) = ε (α x))
    {C : Subgroup S} {e : ℕ} (h : ∀ y ∈ C.map ε.toMonoidHom, β y = y ^ e) :
    ∀ c ∈ C, α c = c ^ e := by
  intro c hc
  have hy : ε c ∈ C.map ε.toMonoidHom := Subgroup.mem_map.2 ⟨c, hc, rfl⟩
  have h1 := h (ε c) hy
  rw [hβ c, ← map_pow] at h1
  exact ε.injective h1

theorem uc22r3e5c_transport_stable {S M : Type*} [Group S] [Group M]
    (ε : S ≃* M) {α : MulAut S} {β : MulAut M} (hβ : ∀ x : S, β (ε x) = ε (α x))
    {H : Subgroup S} (hH : H.map α.toMonoidHom = H) :
    (H.map ε.toMonoidHom).map β.toMonoidHom = H.map ε.toMonoidHom := by
  have hcomp : β.toMonoidHom.comp ε.toMonoidHom = ε.toMonoidHom.comp α.toMonoidHom := by
    refine MonoidHom.ext fun x => ?_
    exact hβ x
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, hH]

theorem uc22s2112r34_swap_map_conj_eq_of_acts {X : Type} [Group X]
    {K : Subgroup X} {u v : X} (hv : v ∈ K)
    (h : ∀ z ∈ K, MulAut.conj u z = MulAut.conj v z) :
    K.map (MulAut.conj u).toMonoidHom = K := by
  apply le_antisymm
  · rintro z ⟨y, hy, rfl⟩
    change MulAut.conj u y ∈ K
    rw [h y hy, MulAut.conj_apply]
    exact K.mul_mem (K.mul_mem hv hy) (K.inv_mem hv)
  · intro z hz
    let y : X := (MulAut.conj v)⁻¹ z
    have hy : y ∈ K := by
      dsimp [y]
      exact K.mul_mem (K.mul_mem (K.inv_mem hv) hz) hv
    refine Subgroup.mem_map.mpr ⟨y, hy, ?_⟩
    change MulAut.conj u y = z
    rw [h y hy]
    dsimp [y]
    group

lemma w1369_s16h_hom_zero_or_bij {Q : Type} [CommGroup Q] {Λ : Subgroup (MulAut Q)}
    {k : ℕ} {I : Fin k → Subgroup Q}
    (hstab : ∀ i, ∀ g ∈ Λ, ∀ x ∈ I i, g x ∈ I i)
    (hsimple : ∀ i, I i ≠ ⊥ ∧ ∀ J : Subgroup Q, (∀ g ∈ Λ, ∀ x ∈ J, g x ∈ J) → J ≤ I i →
      J = ⊥ ∨ J = I i)
    {i j : Fin k} (φ : I j →* I i)
    (heq : ∀ g (hg : g ∈ Λ) (x : I j),
      (φ ⟨g (x : Q), hstab j g hg (x : Q) x.2⟩ : Q) = g (φ x : Q)) :
    φ = 1 ∨ Function.Bijective φ := by
  classical
  let K : Subgroup Q := φ.ker.map (I j).subtype
  have hK_le : K ≤ I j := by
    rintro y ⟨a, _, rfl⟩
    exact a.2
  have hK_stable : ∀ g ∈ Λ, ∀ y ∈ K, g y ∈ K := by
    rintro g hg y ⟨a, ha, rfl⟩
    refine Subgroup.mem_map.mpr ⟨⟨g (a : Q), hstab j g hg (a : Q) a.2⟩, ?_, rfl⟩
    have h := heq g hg a
    rw [MonoidHom.mem_ker.mp ha] at h
    exact Subtype.ext (by simpa using h)
  let L : Subgroup Q := φ.range.map (I i).subtype
  have hL_le : L ≤ I i := by
    rintro y ⟨z, _, rfl⟩
    exact z.2
  have hL_stable : ∀ g ∈ Λ, ∀ y ∈ L, g y ∈ L := by
    rintro g hg y ⟨z, hz, rfl⟩
    rcases MonoidHom.mem_range.mp hz with ⟨x, rfl⟩
    exact Subgroup.mem_map.mpr ⟨φ ⟨g (x : Q), hstab j g hg (x : Q) x.2⟩, ⟨_, rfl⟩,
      heq g hg x⟩
  by_cases hLbot : L = ⊥
  · left
    have hφ1 : φ = 1 := by
      ext x
      have hxL : (I i).subtype (φ x) ∈ L :=
        Subgroup.mem_map.mpr ⟨φ x, ⟨x, rfl⟩, rfl⟩
      rw [hLbot] at hxL
      simpa using hxL
    exact hφ1
  · right
    have hL : L = I i := by
      rcases (hsimple i).2 L hL_stable hL_le with h | h
      · exact absurd h hLbot
      · exact h
    have hφ1_of_K : φ.ker.map (I j).subtype = I j → φ = 1 := by
      intro htop
      ext x
      have hxK : (I j).subtype x ∈ K := by
        change (I j).subtype x ∈ φ.ker.map (I j).subtype
        rw [htop]
        exact x.2
      rcases Subgroup.mem_map.mp hxK with ⟨a, ha, hax⟩
      have ha' : a = x := Subtype.ext hax
      have ha1 : φ a = 1 := by simpa using ha
      rw [← ha', ha1]
      rfl
    have hK : φ.ker = ⊥ := by
      rcases (hsimple j).2 K hK_stable hK_le with hbot | htop
      · rw [← le_bot_iff]
        intro x hx
        have hxK : (I j).subtype x ∈ K := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
        rw [hbot] at hxK
        exact Subtype.ext (by simpa using hxK)
      · exfalso
        apply hLbot
        have hφ1 : φ = 1 := hφ1_of_K htop
        change φ.range.map (I i).subtype = ⊥
        rw [hφ1]
        simp
    refine ⟨(MonoidHom.ker_eq_bot_iff φ).mp hK, ?_⟩
    intro y
    have hy : (y : Q) ∈ L := by
      rw [hL]
      exact y.2
    rcases Subgroup.mem_map.mp hy with ⟨z, hz, hzy⟩
    rcases MonoidHom.mem_range.mp hz with ⟨x, hx⟩
    exact ⟨x, Subtype.ext (by rw [hx]; exact hzy)⟩

lemma w1369_s16h_inv_equivariant {Q : Type} [CommGroup Q] {Λ : Subgroup (MulAut Q)}
    {k : ℕ} {I : Fin k → Subgroup Q}
    (hstab : ∀ i, ∀ g ∈ Λ, ∀ x ∈ I i, g x ∈ I i)
    {i j : Fin k} (φ : I j →* I i) (hbij : Function.Bijective φ)
    (heq : ∀ g (hg : g ∈ Λ) (x : I j),
      (φ ⟨g (x : Q), hstab j g hg (x : Q) x.2⟩ : Q) = g (φ x : Q)) :
    ∀ g (hg : g ∈ Λ) (y : I i),
      (((MulEquiv.ofBijective φ hbij).symm ⟨g (y : Q), hstab i g hg (y : Q) y.2⟩ : I j) : Q) =
        g (((MulEquiv.ofBijective φ hbij).symm y : I j) : Q) := by
  intro g hg y
  let Φ : I j ≃* I i := MulEquiv.ofBijective φ hbij
  change ((Φ.symm ⟨g (y : Q), hstab i g hg (y : Q) y.2⟩ : I j) : Q) =
    g ((Φ.symm y : I j) : Q)
  rw [show g ((Φ.symm y : I j) : Q) =
      ((⟨g ((Φ.symm y : I j) : Q), hstab j g hg ((Φ.symm y : I j) : Q) (Φ.symm y).2⟩ :
        I j) : Q) from rfl]
  apply congrArg (fun z : I j => (z : Q))
  apply hbij.1
  change Φ (Φ.symm ⟨g (y : Q), hstab i g hg (y : Q) y.2⟩) =
    Φ ⟨g ((Φ.symm y : I j) : Q), hstab j g hg ((Φ.symm y : I j) : Q) (Φ.symm y).2⟩
  rw [Φ.apply_symm_apply]
  apply Subtype.ext
  change (g (y : Q)) = ((φ ⟨g ((Φ.symm y : I j) : Q),
    hstab j g hg ((Φ.symm y : I j) : Q) (Φ.symm y).2⟩ : I i) : Q)
  have h2 : φ (Φ.symm y) = y := Φ.apply_symm_apply y
  rw [heq g hg (Φ.symm y), h2]

theorem w16g_map_inclusion_subgroupOf {W : Type} [CommGroup W]
    {G K : Subgroup (MulAut W)} (hGK : G ≤ K) {P : Subgroup (MulAut W)} (hPG : P ≤ G) :
    (P.subgroupOf G).map (Subgroup.inclusion hGK) = P.subgroupOf K := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact Subgroup.mem_subgroupOf.mp hy
  · intro hx
    exact ⟨⟨(x : MulAut W), hPG (Subgroup.mem_subgroupOf.mp hx)⟩,
      Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mp hx), Subtype.ext rfl⟩

theorem w16n_map_conj_inv {W : Type} [CommGroup W]
    (H : Subgroup (MulAut W)) (h : MulAut W) :
    (H.map (MulAut.conj h⁻¹).toMonoidHom).map (MulAut.conj h).toMonoidHom = H := by
  let c : MulAut W →* MulAut W := (MulAut.conj h).toMonoidHom
  let c' : MulAut W →* MulAut W := (MulAut.conj h⁻¹).toMonoidHom
  have hcc' : c.comp c' = MonoidHom.id (MulAut W) := by
    ext x; simp [c, c', MulAut.conj_apply, mul_assoc]
  rw [Subgroup.map_map H c c', hcc', Subgroup.map_id]

theorem yc_mem_iff_of_map_eq {W : Type} [CommGroup W] {V : Subgroup W} {g : MulAut W}
    (hg : V.map g.toMonoidHom = V) (v : W) : g v ∈ V ↔ v ∈ V := by
  have h1 : g v ∈ V.map g.toMonoidHom ↔ v ∈ V := Subgroup.mem_map_iff_mem g.injective
  rw [hg] at h1
  exact h1

theorem yc_mem_normalizer_of_comm {W : Type} [CommGroup W] {L : Subgroup (MulAut W)}
    {g : MulAut W} (hg : ∀ x ∈ L, g * x = x * g) :
    g ∈ Subgroup.normalizer (L : Set (MulAut W)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [mul_inv_eq_iff_eq_mul.2 (hg x hx)]
    exact hx
  · intro hx
    have h1 : g * (g * x * g⁻¹) = g * x := by
      rw [hg _ hx]
      group
    rw [mul_left_cancel h1] at hx
    exact hx

section

open Equiv
variable {M : Type*} [CommGroup M]

theorem map_one_eq (H : Subgroup M) : H.map (1 : MulAut M).toMonoidHom = H := by
  ext x
  simp

end

section

open Equiv Equiv.Perm
variable {Ω : Type*} [DecidableEq Ω] {W : Subgroup (Perm Ω)} {x : Ω}

set_option linter.unusedSectionVars false in
theorem swap_conj_mem {w : Perm Ω} (hw : w ∈ W) {x y : Ω} (h : swap x y ∈ W) :
    swap (w x) (w y) ∈ W := by
  rw [swap_apply_apply]
  exact W.mul_mem (W.mul_mem hw h) (W.inv_mem hw)

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem autPow_apply_mem {A : Subgroup G} {σ : MulAut G} (hσA : ∀ x ∈ A, σ x ∈ A) (n : ℕ) {x : G}
    (hx : x ∈ A) : (σ ^ n) x ∈ A := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [pow_succ', MulAut.mul_apply]; exact hσA _ ih

lemma map_conj_map_conj_quo {R : Subgroup G} {a b : G} :
    (R.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      R.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext y
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

end

section

open Subgroup
variable {G : Type*} [Group G] {Γ : Type*} [Group Γ]

theorem rt_map_conj (ι : Γ →* G) (H : Subgroup Γ) (g : Γ) :
    (H.map (MulAut.conj g).toMonoidHom).map ι =
      (H.map ι).map (MulAut.conj (ι g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp

end

section

open Subgroup
variable {G : Type} [Group G]

theorem map_conj_mem_range (L : Subgroup G) (g : G) {J : Subgroup G}
    (hJ : J ∈ Set.range fun k : G => L.map (MulAut.conj k).toMonoidHom) :
    J.map (MulAut.conj g).toMonoidHom ∈
      Set.range fun k : G => L.map (MulAut.conj k).toMonoidHom := by
  obtain ⟨k, rfl⟩ := hJ
  exact ⟨g * k, (map_conj_map_conj L k g).symm⟩

theorem swap_mem_normalizer_of_map_eq {n : G} {X : Subgroup G}
    (h : X.map (MulAut.conj n).toMonoidHom = X) : n ∈ normalizer (X : Set G) := by
  rw [mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have : n * x * n⁻¹ ∈ X.map (MulAut.conj n).toMonoidHom := ⟨x, hx, by simp [MulAut.conj_apply]⟩
    rwa [h] at this
  · intro hx
    rw [← h] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := by simpa [MulAut.conj_apply] using hyx
    rwa [← this]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem lms_map_normalizer {R : Subgroup G} {x : G} (hx : x ∈ normalizer (R : Set G)) :
    (normalizer (R : Set G)).map (MulAut.conj x).toMonoidHom = normalizer (R : Set G) :=
  Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hx)

omit [Finite G] in
lemma map_conj_sq_map_conj {K : Subgroup G} {e : G} (he : e ^ 3 = 1) :
    (K.map (MulAut.conj (e ^ 2)).toMonoidHom).map (MulAut.conj e).toMonoidHom = K := by
  rw [Subgroup.map_map]
  have hmul : (MulAut.conj e) * (MulAut.conj (e ^ 2)) = 1 := by
    rw [← map_mul, show e * e ^ 2 = e ^ 3 by group, he, map_one]
  have hcomp : (MulAut.conj e).toMonoidHom.comp (MulAut.conj (e ^ 2)).toMonoidHom =
      MonoidHom.id G := by
    calc (MulAut.conj e).toMonoidHom.comp (MulAut.conj (e ^ 2)).toMonoidHom
        = ((MulAut.conj e) * (MulAut.conj (e ^ 2))).toMonoidHom := rfl
      _ = (1 : MulAut G).toMonoidHom := by rw [hmul]
      _ = MonoidHom.id G := rfl
  rw [hcomp]
  exact Subgroup.map_id K

omit [Finite G] in
lemma s16h_mb_Z₂_ne_Z₁ {Z₁ : Subgroup G} {x e : G}
    (heZ₁ : ∀ z ∈ Z₁, e * z = z * e)
    (heZ₂ : ∃ z ∈ Z₁.map (MulAut.conj x).toMonoidHom, e * z ≠ z * e) :
    Z₁.map (MulAut.conj x).toMonoidHom ≠ Z₁ := by
  intro h
  obtain ⟨z, hz, hne⟩ := heZ₂
  exact hne (heZ₁ z (h ▸ hz))

omit [Finite G] in
lemma s16h_mb_f_centralizes_Z₂ {Z₁ : Subgroup G} {x e : G}
    (heZ₁ : ∀ z ∈ Z₁, e * z = z * e) :
    ∀ z ∈ Z₁.map (MulAut.conj x).toMonoidHom,
      (x * e * x⁻¹) * z = z * (x * e * x⁻¹) := by
  intro z hz
  obtain ⟨z', hz', rfl⟩ := Subgroup.mem_map.mp hz
  change (MulAut.conj x).toMonoidHom e * (MulAut.conj x).toMonoidHom z' =
    (MulAut.conj x).toMonoidHom z' * (MulAut.conj x).toMonoidHom e
  rw [← map_mul, heZ₁ z' hz', map_mul]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {S : Subgroup G}

omit [Finite G] in
theorem map_conj_inv_le_and_normal {h : G} {S Y : Subgroup G}
    (hYS : Y ≤ S.map (MulAut.conj h).toMonoidHom)
    (hYn : ∀ s ∈ S.map (MulAut.conj h).toMonoidHom, ∀ y ∈ Y, s * y * s⁻¹ ∈ Y) :
    (Y.map (MulAut.conj h⁻¹).toMonoidHom ≤ S) ∧
      (∀ s ∈ S, ∀ y ∈ Y.map (MulAut.conj h⁻¹).toMonoidHom,
        s * y * s⁻¹ ∈ Y.map (MulAut.conj h⁻¹).toMonoidHom) := by
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hYS hy
    have hEq : (MulAut.conj h⁻¹).toMonoidHom ((MulAut.conj h).toMonoidHom s) = s := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      group
    rwa [hEq]
  · intro s hs y hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    have hs' : (MulAut.conj h).toMonoidHom s ∈ S.map (MulAut.conj h).toMonoidHom :=
      Subgroup.mem_map_of_mem _ hs
    have hc := hYn ((MulAut.conj h).toMonoidHom s) hs' y₀ hy₀
    refine ⟨(MulAut.conj h).toMonoidHom s * y₀ * ((MulAut.conj h).toMonoidHom s)⁻¹, hc, ?_⟩
    have hEq : (MulAut.conj h⁻¹).toMonoidHom
        ((MulAut.conj h).toMonoidHom s * y₀ * ((MulAut.conj h).toMonoidHom s)⁻¹)
        = s * (MulAut.conj h⁻¹).toMonoidHom y₀ * s⁻¹ := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      group
    rw [hEq]

end

section

open Subgroup
variable {Q : Type*} [Group Q]

theorem aux_inv_iff {g : MulAut Q} (hg : g ^ 3 = 1) {M : Subgroup Q} (hM : ∀ x ∈ M, g x ∈ M)
    (x : Q) : g x ∈ M ↔ x ∈ M := by
  refine ⟨fun h => ?_, hM x⟩
  have h3 : ∀ y, g (g (g y)) = y := fun y => by
    have := congrArg (fun f : MulAut Q => f y) hg
    simpa [pow_succ, MulAut.mul_apply] using this
  have := hM _ (hM _ h)
  rwa [h3] at this

end

section

open Subgroup
variable {Q : Type} [Group Q] [Finite Q]

end

section

open Subgroup
variable {W : Type*} [CommGroup W]

lemma gf2_Main_map_map_inv (g : MulAut W) (U : Subgroup W) :
    (U.map g.toMonoidHom).map g⁻¹.toMonoidHom = U := by
  rw [Subgroup.map_map]
  have h : g⁻¹.toMonoidHom.comp g.toMonoidHom = MonoidHom.id W := by
    ext x
    simp
  rw [h, Subgroup.map_id]

end

section

open Subgroup
variable {W : Type} [CommGroup W]

theorem map_inv_map (g : MulAut W) (Y : Subgroup W) :
    (Y.map (g⁻¹).toMonoidHom).map g.toMonoidHom = Y := by
  rw [Subgroup.map_map]
  have h : g.toMonoidHom.comp (g⁻¹).toMonoidHom = MonoidHom.id W := by
    ext x
    simp
  rw [h, Subgroup.map_id]

end

section

open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem burnsideK312_AS_map_conj_mul (X : Subgroup (MulAut W)) (x y : MulAut W) :
    (X.map (MulAut.conj x).toMonoidHom).map (MulAut.conj y).toMonoidHom =
      X.map (MulAut.conj (y * x)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1

end

section

open Subgroup
variable {X : Type*} [Group X]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem ct2_mem_map_conj {A : Subgroup G} {x z : G} :
    z ∈ A.map (MulAut.conj x).toMonoidHom ↔ ∃ a ∈ A, x * a * x⁻¹ = z := by
  simp [Subgroup.mem_map, MulAut.conj_apply]

end

section

open scoped Pointwise
variable {A : Type} [Group A]

theorem burnsideAut_map_conj_le_normalizer {X Y : Subgroup A} {g : A}
    (hg : g ∈ Subgroup.normalizer (Y : Set A)) (h : X ≤ Subgroup.normalizer (Y : Set A)) :
    X.map (MulAut.conj g).toMonoidHom ≤ Subgroup.normalizer (Y : Set A) := by
  rintro _ ⟨x, hx, rfl⟩
  have : (MulAut.conj g).toMonoidHom x = g * x * g⁻¹ := rfl
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg (h hx)) (Subgroup.inv_mem _ hg)

end

section

open scoped Pointwise
variable {M : Type} [Group M]

theorem r872_map_inv_of_map_eq_self {U : Subgroup M} {ι : MulAut M} (h : U.map ι.toMonoidHom = U) :
    U.map ι⁻¹.toMonoidHom = U := by
  conv_lhs => rw [← h]
  rw [Subgroup.map_map]
  convert Subgroup.map_id U
  ext x
  simp

end

section

open scoped commutatorElement
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem w1369_map_conj_self_of_sq_one {S : Subgroup W} {t : MulAut W} (ht : t * t = 1) :
    (S.map t.toMonoidHom).map t.toMonoidHom = S := by
  rw [Subgroup.map_map]
  have hcomp : t.toMonoidHom.comp t.toMonoidHom = MonoidHom.id W := by
    ext w
    show t (t w) = w
    rw [← MulAut.mul_apply, ht, MulAut.one_apply]
  rw [hcomp, Subgroup.map_id]

omit [Finite W] in
theorem w16g_map_map_inv (U : Subgroup W) (g : MulAut W) :
    (U.map g.toMonoidHom).map g⁻¹.toMonoidHom = U := by
  rw [Subgroup.map_map]
  have hcomp : g⁻¹.toMonoidHom.comp g.toMonoidHom = MonoidHom.id W := by
    ext x
    simp
  rw [hcomp, Subgroup.map_id]

omit [Finite W] in
theorem w16g_map_map_inv' (U : Subgroup W) (g : MulAut W) :
    (U.map (g⁻¹).toMonoidHom).map g.toMonoidHom = U := by
  rw [Subgroup.map_map]
  have h : (g.toMonoidHom.comp (g⁻¹).toMonoidHom) = MonoidHom.id W := by
    ext x
    simp
  rw [h, Subgroup.map_id]

end

section

open scoped commutatorElement
open Subgroup
variable {W : Type} [CommGroup W] [Finite W] {Q : Subgroup (MulAut W)}

omit [Finite W] in
theorem map_conj_map_conj_z6 (Q : Subgroup (MulAut W)) (g a : MulAut W) :
    (Q.map (MulAut.conj a).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      Q.map (MulAut.conj (g * a)).toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem map_conj_map_conj_of_sq_eq_one {t : X} (ht2 : t ^ 2 = 1) (F : Subgroup X) :
    (F.map (MulAut.conj t).toMonoidHom).map (MulAut.conj t).toMonoidHom = F := by
  rw [Subgroup.map_map]
  have h : (MulAut.conj t).toMonoidHom.comp (MulAut.conj t).toMonoidHom = MonoidHom.id X := by
    ext y
    have ht' : t * t = 1 := by rw [← pow_two]; exact ht2
    have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht'
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, MonoidHom.id_apply, hti]
    rw [← mul_assoc, ← mul_assoc, ht', one_mul, mul_assoc, ht', mul_one]
  rw [h, Subgroup.map_id]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem le_normalizer_of_forall_map_conj_le {A M : Subgroup G}
    (h : ∀ x ∈ A, M.map (MulAut.conj x).toMonoidHom ≤ M) :
    A ≤ Subgroup.normalizer (M : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  exact fun x hx m hm => h x hx ⟨m, hm, rfl⟩

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {Q : Type*} [Group Q] [Finite Q]

omit [Finite Q] in
theorem seven_eight_core_grp_map_conj_eq_self {Z : Subgroup Q} {l : Q}
    (hl : l ∈ Subgroup.normalizer (Z : Set Q)) :
    Z.map (MulAut.conj l) = Z := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hl
  exact hl

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem map_symm_eq {R₁ : Subgroup W} {a : MulAut W}
    (hR₁ : R₁.map a.toMonoidHom = R₁) : R₁.map (a⁻¹).toMonoidHom = R₁ := by
  have hcomp : (a⁻¹).toMonoidHom.comp a.toMonoidHom = MonoidHom.id W := by
    ext w
    simp
  have h := congrArg (Subgroup.map (a⁻¹).toMonoidHom) hR₁
  rw [Subgroup.map_map, hcomp, Subgroup.map_id] at h
  exact h.symm

end

section

open scoped commutatorElement Pointwise Matrix
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem w1369_map_conj_eq_self_of_normal {Y K : Subgroup (MulAut W)}
    (hKY : K ≤ Y) (hKn : (K.subgroupOf Y).Normal) {g : MulAut W} (hg : g ∈ Y) :
    K.map (MulAut.conj g).toMonoidHom = K := by
  apply le_antisymm
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hz
    exact (Subgroup.normal_subgroupOf_iff hKY).mp hKn k g hk hg
  · intro z hz
    refine Subgroup.mem_map.mpr ⟨g⁻¹ * z * g, ?_, ?_⟩
    · exact (Subgroup.normal_subgroupOf_iff hKY).mp hKn z g⁻¹ hz (Y.inv_mem hg)
    · show g * (g⁻¹ * z * g) * g⁻¹ = z
      group

end

section

variable {G : Type u} [Group G]

end

section

variable {G : Type} [Group G]

theorem burnsideJ410_inSubgroup_map (F : ∀ (K : Type) [Group K], Subgroup K)
    (hF : ∀ (A B : Type) [Group A] [Group B] (e : A ≃* B), (F A).map e.toMonoidHom = F B)
    (g : G) (N : Subgroup G) :
    (F ↥(N.map (MulAut.conj g).toMonoidHom)).map (N.map (MulAut.conj g).toMonoidHom).subtype =
      ((F ↥N).map N.subtype).map (MulAut.conj g).toMonoidHom := by
  let e : ↥N ≃* ↥(N.map (MulAut.conj g).toMonoidHom) := MulEquiv.subgroupMap (MulAut.conj g) N
  have h1 := hF ↥N ↥(N.map (MulAut.conj g).toMonoidHom) e
  have hcomp : (N.map (MulAut.conj g).toMonoidHom).subtype.comp e.toMonoidHom =
      (MulAut.conj g).toMonoidHom.comp N.subtype := by
    ext x
    rfl
  rw [← h1, Subgroup.map_map, Subgroup.map_map, hcomp]

theorem conj_mem_norm_iff {a c : G} {K : Subgroup G} :
    c ∈ Subgroup.normalizer ((K.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G) ↔
      a⁻¹ * c * a ∈ Subgroup.normalizer (K : Set G) := by
  rw [← Subgroup.map_equiv_normalizer_eq K (MulAut.conj a), Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply]

theorem spFour_commute_of_map {A B C : Subgroup G} {g : G}
    (hA : A.map (MulAut.conj g).toMonoidHom = A) (hB : B.map (MulAut.conj g).toMonoidHom = C)
    (hAC : ∀ a ∈ A, ∀ c ∈ C, a * c = c * a) : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
  intro a ha b hb
  have ha' : g * a * g⁻¹ ∈ A := by
    rw [← hA]
    exact Subgroup.mem_map_of_mem _ ha
  have hb' : g * b * g⁻¹ ∈ C := by
    rw [← hB]
    exact Subgroup.mem_map_of_mem _ hb
  have h := hAC _ ha' _ hb'
  have h2 : g * (a * b) * g⁻¹ = g * (b * a) * g⁻¹ := by
    calc g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      _ = (g * b * g⁻¹) * (g * a * g⁻¹) := h
      _ = g * (b * a) * g⁻¹ := by group
  simpa only [mul_left_inj, mul_right_inj] using h2

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem fit3_normalizer_le_of_characteristic {Q : Subgroup G} (K : Subgroup Q)
    [K.Characteristic] :
    Subgroup.normalizer (Q : Set G) ≤ Subgroup.normalizer (K.map Q.subtype : Set G) := by
  have key : ∀ g ∈ Subgroup.normalizer (Q : Set G), ∀ x ∈ K.map Q.subtype,
      g * x * g⁻¹ ∈ K.map Q.subtype := by
    rintro g hg _ ⟨k, hk, rfl⟩
    set φ : MulAut Q := Q.normalizerMonoidHom ⟨g, hg⟩
    have hφ : K.map φ.toMonoidHom = K := Subgroup.characteristic_iff_map_eq.mp inferInstance φ
    have hk' : φ k ∈ K := by
      rw [← hφ]
      exact ⟨k, hk, rfl⟩
    exact ⟨φ k, hk', rfl⟩
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key g hg x, fun hx => ?_⟩
  have := key g⁻¹ (inv_mem hg) _ hx
  simpa [mul_assoc] using this

end

section

variable {N : Type*} [Group N]

end

section

variable {Q : Type} [Group Q] [Finite Q]

end

section

variable {V : Type} [CommGroup V]

theorem s1611e3_map_mul_map (g k : MulAut V) (X : Subgroup V) :
    (X.map g.toMonoidHom).map k.toMonoidHom = X.map (k * g).toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

theorem s16h_sl24_map_conj_one (D : Subgroup (MulAut V)) :
    D.map (MulAut.conj (1 : MulAut V)).toMonoidHom = D := by
  ext x
  simp [Subgroup.mem_map]

end

section

variable {V : Type} [CommGroup V] [Finite V]

end

section

variable {W : Type*} [CommGroup W]

theorem map_top_mulAut (g : MulAut W) : (⊤ : Subgroup W).map g.toMonoidHom = ⊤ :=
  Subgroup.map_top_of_surjective _ g.surjective

end

section

variable {W : Type} [CommGroup W]

theorem yc_map_mul (a b : MulAut W) (U : Subgroup W) :
    U.map (a * b).toMonoidHom = (U.map b.toMonoidHom).map a.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

end

section

variable {X : Type} [Group X] [Finite X]

end

section

variable {Y : Type} [CommGroup Y]

end

section

variable {Y : Type} [CommGroup Y] [Finite Y]

omit [Finite Y] in
theorem apply_mem_map_iffQ1 {J : Subgroup Y} (g : MulAut Y) (x : Y) :
    g x ∈ J.map g.toMonoidHom ↔ x ∈ J := by
  rw [Subgroup.mem_map_equiv]; simp

omit [Finite Y] in
theorem suzs_subgroupOf_inj {Γ H H' : Subgroup (MulAut Y)} (hH : H ≤ Γ) (hH' : H' ≤ Γ)
    (h : H.subgroupOf Γ = H'.subgroupOf Γ) : H = H' := by
  have := congrArg (Subgroup.map Γ.subtype) h
  rwa [Subgroup.map_subgroupOf_eq_of_le hH, Subgroup.map_subgroupOf_eq_of_le hH'] at this

end

section

variable {n : ℕ}

theorem getD_mem_closure (hs : List (Equiv.Perm (Fin n))) (i : ℕ) :
    hs.getD i 1 ∈ Subgroup.closure {x | x ∈ hs} := by
  rw [List.getD_eq_getElem?_getD]
  cases e : hs[i]? with
  | none => exact Subgroup.one_mem _
  | some v => exact Subgroup.subset_closure (List.mem_of_getElem? e)

end

end

end CFSG

end

namespace CFSG.StandardType
variable {G : Type} [Group G]

public theorem centralizer_map_conj_of_commute {y g : G} (h : g * y = y * g) :
    (Subgroup.centralizer ({y} : Set G)).map (MulAut.conj g).toMonoidHom =
      Subgroup.centralizer ({y} : Set G) := by
  apply ggRCS_map_conj_eq_of_mem
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact h

end CFSG.StandardType

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
variable {G : Type} [Group G]

public theorem uc22p22r_inv_mul_mem_normalizer {K L : Subgroup G}
    (hconj : ∀ g : G, K.map (MulAut.conj g).toMonoidHom = K ∨ K.map (MulAut.conj g).toMonoidHom = L)
    {g h : G} (hg : g ∉ normalizer (K : Set G)) (hh : h ∉ normalizer (K : Set G)) :
    g⁻¹ * h ∈ normalizer (K : Set G) := by
  have hgL : K.map (MulAut.conj g).toMonoidHom = L :=
    (hconj g).resolve_left fun h' => hg (Subgroup.mem_normalizer_iff_map_conj_eq.2 h')
  have hhL : K.map (MulAut.conj h).toMonoidHom = L :=
    (hconj h).resolve_left fun h' => hh (Subgroup.mem_normalizer_iff_map_conj_eq.2 h')
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  show K.map (MulAut.conj (g⁻¹ * h)).toMonoidHom = K
  rw [conj_map_mul, hhL, ← hgL, ← conj_map_mul, inv_mul_cancel, conj_map_one]

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.ComponentClassification.GrSLit.L34Sec5S

public lemma map_conj_eq_iff_map_conj_inv_eq {X : Type*} [Group X] (L : Subgroup X) (g : X) :
    L.map (MulAut.conj g).toMonoidHom = L ↔ L.map (MulAut.conj g⁻¹).toMonoidHom = L := by
  constructor
  · intro h
    have h1 := congrArg (Subgroup.map (MulAut.conj g⁻¹).toMonoidHom) h
    rw [conj_conj_inv] at h1
    exact h1.symm
  · intro h
    have h1 := congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) h
    rw [conj_inv_conj] at h1
    exact h1.symm

end CFSG.ComponentClassification.GrSLit.L34Sec5S

namespace CFSG.CGT.Foote82
open scoped commutatorElement Pointwise
variable {Γ : Type*} [Group Γ]

public theorem _root_.CFSG.map_conj_inf_centralizer_singleton {G : Subgroup Γ} {k : Γ} (hk : k ∈ G) (t : Γ) :
    (G ⊓ Subgroup.centralizer ({t} : Set Γ)).map (MulAut.conj k).toMonoidHom =
      G ⊓ Subgroup.centralizer ({k * t * k⁻¹} : Set Γ) := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, ⟨hyG, hyt⟩, rfl⟩
    refine ⟨G.mul_mem (G.mul_mem hk hyG) (G.inv_mem hk), ?_⟩
    calc k * y * k⁻¹ * (k * t * k⁻¹) = k * (y * t) * k⁻¹ := by group
      _ = k * (t * y) * k⁻¹ := by rw [hyt]
      _ = k * t * k⁻¹ * (k * y * k⁻¹) := by group
  · rintro ⟨hxG, hxt⟩
    refine ⟨k⁻¹ * x * k, ⟨G.mul_mem (G.mul_mem (G.inv_mem hk) hxG) hk, ?_⟩, by group⟩
    calc k⁻¹ * x * k * t = k⁻¹ * (x * (k * t * k⁻¹)) * k := by group
      _ = k⁻¹ * ((k * t * k⁻¹) * x) * k := by rw [hxt]
      _ = t * (k⁻¹ * x * k) := by group

end CFSG.CGT.Foote82

namespace CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.L511
variable {Γ : Type*} [Group Γ]

public theorem _root_.CFSG.ASVolI.burnsideJ4NP_map_conj_eq_map_conj_iff {J : Subgroup Γ} {x y : Γ} :
    J.map (MulAut.conj x).toMonoidHom = J.map (MulAut.conj y).toMonoidHom ↔
      x⁻¹ * y ∈ Subgroup.normalizer (J : Set Γ) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  constructor
  · intro h
    have h1 := congrArg (fun X : Subgroup Γ => X.map (MulAut.conj x⁻¹).toMonoidHom) h
    simp only [szz_map_conj_mul, inv_mul_cancel, map_conj_one'] at h1
    change J.map (MulAut.conj (x⁻¹ * y)).toMonoidHom = J
    rw [← h1]
  · intro h
    have h1 : J.map (MulAut.conj (x⁻¹ * y)).toMonoidHom = J := h
    have h2 := congrArg (fun X : Subgroup Γ => X.map (MulAut.conj x).toMonoidHom) h1
    simp only [szz_map_conj_mul, mul_inv_cancel_left] at h2
    exact h2.symm

end CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.L511

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped Pointwise
variable {W : Type} [CommGroup W]

public lemma s16c13bc_map_zcube (z : MulAut W) (I : Subgroup W) :
    (I.map (z ^ 2).toMonoidHom).map z.toMonoidHom = I.map (z ^ 3).toMonoidHom := by
  rw [s1611e3_map_mul_map, show z * z ^ 2 = z ^ 3 from (pow_succ' z 2).symm]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped Pointwise
variable {W : Type} [CommGroup W]

public lemma s16c13bc_map_zsq (z : MulAut W) (I : Subgroup W) :
    (I.map z.toMonoidHom).map z.toMonoidHom = I.map (z ^ 2).toMonoidHom := by
  rw [s1611e3_map_mul_map, pow_two]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_map_conj_map_comap {G H : Type*} [Group G] [Group H]
    (f : G →* H) (g : G) (K : Subgroup G) :
    Subgroup.map (MulAut.conj (f g)).toMonoidHom (Subgroup.map f K)
      = Subgroup.map f (Subgroup.map (MulAut.conj g).toMonoidHom K) :=
  (map_map_conj_comm f g K).symm

end CFSG.StandardType.ClassicalPosition

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux.Case2Data3
open Subgroup
open scoped commutatorElement
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem center_map_conj_ne_bot {L : Subgroup Y} (g : Y) (hc : center L ≠ ⊥) :
    center (L.map (MulAut.conj g).toMonoidHom) ≠ ⊥ := by
  obtain ⟨⟨⟨a, haL⟩, hac⟩, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hc
  have hcomm : ∀ b ∈ L, b * a = a * b := fun b hb =>
    congrArg Subtype.val (mem_center_iff.mp hac ⟨b, hb⟩)
  have hmem : g * a * g⁻¹ ∈ L.map (MulAut.conj g).toMonoidHom := by
    rw [gamma_le_of_le_lift_aux_mem_map_conj]
    have e : g⁻¹ * (g * a * g⁻¹) * g = a := by group
    rw [e]
    exact haL
  refine Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨⟨⟨g * a * g⁻¹, hmem⟩, ?_⟩, ?_⟩
  · rw [mem_center_iff]
    rintro ⟨b, hb⟩
    apply Subtype.ext
    have hb' : g⁻¹ * b * g ∈ L := (gamma_le_of_le_lift_aux_mem_map_conj L g b).mp hb
    have h1 := hcomm _ hb'
    show b * (g * a * g⁻¹) = g * a * g⁻¹ * b
    calc b * (g * a * g⁻¹) = g * ((g⁻¹ * b * g) * a) * g⁻¹ := by group
      _ = g * (a * (g⁻¹ * b * g)) * g⁻¹ := by rw [h1]
      _ = g * a * g⁻¹ * b := by group
  · intro e
    have e1 : g * a * g⁻¹ = 1 := congrArg (fun z => z.1.1) e
    exact ha1 (Subtype.ext (Subtype.ext (conj_eq_one_iff.mp e1)))

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux.Case2Data3

namespace CFSG

public theorem exists_card_three_of_dvd {Q : Type*} [Group Q] [Finite Q] {X : Subgroup Q}
    (h : 3 ∣ Nat.card ↥X) : ∃ A : Subgroup Q, A ≤ X ∧ Nat.card A = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := ↥X) 3 h
  refine ⟨(Subgroup.zpowers c).map X.subtype, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · rw [Subgroup.card_map_of_injective X.subtype_injective, Nat.card_zpowers, hc]

end CFSG

namespace CFSG.Quasithin.SBc
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.Quasithin.SBc

namespace CFSG.Quasithin.MS93
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem map_conj_le_iff {H K : Subgroup G} (g : G) :
    H.map (MulAut.conj g).toMonoidHom ≤ K ↔ H ≤ K.map (MulAut.conj g⁻¹).toMonoidHom := by
  rw [Subgroup.map_le_iff_le_comap]
  constructor <;> intro h x hx
  · have := h hx
    rw [mem_map_conj_iff', inv_inv]
    simpa using this
  · have := h hx
    rw [mem_map_conj_iff', inv_inv] at this
    simpa using this

end CFSG.Quasithin.MS93

namespace CFSG.RankThree.S4Free.Stell

public theorem card_sup_of_commute_of_inf_eq_bot {G : Type*} [Group G] {U W : Subgroup G}
    (hUW : ∀ u ∈ U, ∀ w ∈ W, Commute u w) (hinf : U ⊓ W = ⊥) :
    Nat.card ↥(U ⊔ W) = Nat.card U * Nat.card W := by
  let f := MonoidHom.noncommCoprod U.subtype W.subtype (fun u w => hUW u u.2 w w.2)
  have hinj : Function.Injective f := (MonoidHom.noncommCoprod_injective _ _ _).mpr
    ⟨U.subtype_injective, W.subtype_injective, by
      rw [Subgroup.range_subtype, Subgroup.range_subtype, disjoint_iff]
      exact hinf⟩
  have hrange : f.range = U ⊔ W := by
    rw [show f.range = U.subtype.range ⊔ W.subtype.range from
      MonoidHom.noncommCoprod_range _ _ _, Subgroup.range_subtype, Subgroup.range_subtype]
  rw [← hrange, ← SetLike.coe_sort_coe, MonoidHom.coe_range, Nat.card_range_of_injective hinj,
    Nat.card_prod]

end CFSG.RankThree.S4Free.Stell

namespace CFSG.LargeExtraspecial.S11
open Subgroup
variable {G : Type*} [Group G] [Finite G] {A : Subgroup G}

omit [Finite G] in
public theorem conj_mem_of_map_eq {h x : G} (hAh : A.map (MulAut.conj h).toMonoidHom = A)
    (hx : x ∈ A) : h * x * h⁻¹ ∈ A := by
  rw [← hAh, mem_map_conj_iff']
  simpa [mul_assoc] using hx

end CFSG.LargeExtraspecial.S11

namespace CFSG.GroupTheory
open Subgroup
variable {G : Type} [Group G]

public theorem exists_map_conj_eq (L : Subgroup G) (g₀ : G) {B : Subgroup G}
    (hB : B ∈ Set.range fun k : G => L.map (MulAut.conj k).toMonoidHom) :
    ∃ g : G, (L.map (MulAut.conj g₀).toMonoidHom).map (MulAut.conj g).toMonoidHom = B := by
  obtain ⟨k, rfl⟩ := hB
  exact ⟨k * g₀⁻¹, by rw [map_conj_map_conj, inv_mul_cancel_right]⟩

end CFSG.GroupTheory
