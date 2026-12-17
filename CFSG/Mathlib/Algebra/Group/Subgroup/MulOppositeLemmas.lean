module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.Defs.Basic
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Basic.Rel
public import Mathlib.Data.SetLike.Fintype

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas`

Lemmas about notions from `Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Subgroup in
theorem altS_closure_le_normalizer_closure {G : Type*} [Group G] [Finite G] {S T : Set G}
    (hT : ∀ n ∈ T, ∀ g ∈ S, n * g * n⁻¹ ∈ closure S) :
    closure T ≤ Subgroup.normalizer ((closure S : Subgroup G) : Set G) := by
  rw [closure_le]
  intro n hn
  set P := closure S with hP
  have hmap : ∀ x ∈ P, n * x * n⁻¹ ∈ P := by
    have hle : P ≤ P.comap (MulAut.conj n).toMonoidHom := by
      rw [hP, closure_le]
      intro g hg
      exact hT n hn g hg
    intro x hx
    exact hle hx
  let f : P → P := fun x => ⟨n * x * n⁻¹, hmap x x.2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : n * (x : G) * n⁻¹ = n * y * n⁻¹ := congrArg Subtype.val hxy
    exact Subtype.ext (by simpa using h1)
  have hfs : Function.Surjective f := Finite.injective_iff_surjective.1 hf
  rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => hmap h hh, fun hh => ?_⟩
  obtain ⟨y, hy⟩ := hfs ⟨n * h * n⁻¹, hh⟩
  have h1 : n * (y : G) * n⁻¹ = n * h * n⁻¹ := congrArg Subtype.val hy
  have h2 : (y : G) = h := by simpa using h1
  rw [← h2]
  exact y.2

theorem burnsideJ27_norm_inv {X : Type*} [Group X] (S : Subgroup X) [Finite S] {k : X}
    (h : ∀ x ∈ S, k * x * k⁻¹ ∈ S) : ∀ x ∈ S, k⁻¹ * x * k ∈ S := by
  have hle : S.map (MulAut.conj k).toMonoidHom ≤ S := by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  have heq : S.map (MulAut.conj k).toMonoidHom = S :=
    Subgroup.eq_of_le_of_card_ge hle
      (by rw [Subgroup.card_map_of_injective (MulAut.conj k).injective])
  intro x hx
  rw [← heq] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa [MulAut.conj_apply, mul_assoc] using hy

theorem closure_subset_of_closed {G : Type*} [Group G] [Finite G] (gens : Set G) (s : Set G)
    (h1 : (1 : G) ∈ s) (hs : ∀ x ∈ s, ∀ g ∈ gens, x * g ∈ s) :
    (Subgroup.closure gens : Set G) ⊆ s := by
  intro x hx
  have hx' : x ∈ Submonoid.closure gens := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]
    exact hx
  exact Submonoid.closure_induction_right (motive := fun x _ => x ∈ s) h1
    (fun x _ y hy ih => hs x ih y hy) hx'

theorem conj_closed {M : Type*} [Group M] [Finite M] {gs : Set M} {S : Set M}
    (hS : ∀ g ∈ gs, ∀ z ∈ S, g * z * g⁻¹ ∈ S) :
    ∀ h ∈ Subgroup.closure gs, ∀ z ∈ S, h * z * h⁻¹ ∈ S := by
  intro h hh
  have hmul : ∀ a b : M, (∀ z ∈ S, a * z * a⁻¹ ∈ S) → (∀ z ∈ S, b * z * b⁻¹ ∈ S) →
      ∀ z ∈ S, (a * b) * z * (a * b)⁻¹ ∈ S := fun a b ha hb z hz => by
    have := ha _ (hb z hz)
    simpa [mul_assoc] using this
  induction hh using Subgroup.closure_induction with
  | mem g hg => exact hS g hg
  | one => intro z hz; simp [hz]
  | mul a b _ _ ha hb => exact hmul a b ha hb
  | inv a _ ha =>
    have hpow : ∀ k : ℕ, ∀ z ∈ S, a ^ k * z * (a ^ k)⁻¹ ∈ S := by
      intro k
      induction k with
      | zero => intro z hz; simpa using hz
      | succ k ih => rw [pow_succ]; exact hmul _ _ ih ha
    have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
    rw [hinv]
    exact hpow _

theorem conj_inv_mem_of_conj_mem {G : Type*} [Group G] {H : Subgroup G} [Finite H] {g : G}
    (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) : ∀ h ∈ H, g⁻¹ * h * g ∈ H := by
  let φ : H → H := fun h => ⟨g * h * g⁻¹, hg h h.2⟩
  have hφ : Function.Injective φ := fun a b hab => by
    have h1 := congrArg Subtype.val hab
    simp only [φ, mul_left_inj, mul_right_inj] at h1
    exact Subtype.ext h1
  intro h hh
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hφ) ⟨h, hh⟩
  have h1 : g * k * g⁻¹ = h := congrArg Subtype.val hk
  rw [← h1]
  simp [mul_assoc]

theorem conj_mem_inv_of_finite {Γ : Type*} [Group Γ] [Finite Γ] (E : Subgroup Γ) (n : Γ)
    (hn : ∀ x ∈ E, n * x * n⁻¹ ∈ E) : ∀ x ∈ E, n⁻¹ * x * n ∈ E := by
  let f : E → E := fun x => ⟨n * x * n⁻¹, hn x x.2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have h' : n * (x : Γ) * n⁻¹ = n * (y : Γ) * n⁻¹ := congrArg Subtype.val hxy
    exact Subtype.ext (by simpa using h')
  intro x hx
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.1 hf ⟨x, hx⟩
  have hy' : n * (y : Γ) * n⁻¹ = x := congrArg Subtype.val hy
  rw [← hy']
  simp [mul_assoc]

theorem d3z_map_eq_of_forall_mem {G : Type*} [Group G] [Finite G] (S : Subgroup G) (α : MulAut G)
    (h : ∀ y ∈ S, α y ∈ S) : S.map α.toMonoidHom = S :=
  Subgroup.eq_of_le_of_card_ge (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)
    (by rw [Subgroup.card_map_of_injective α.injective])

theorem finite_map_subgroup {G N : Type*} [Group G] [Group N] (H : Subgroup G) (g : G →* N)
    [Finite H] : Finite (H.map g) :=
  inferInstanceAs (Finite ↥(g '' (H : Set G)))

theorem finite_mulAut_of_finite (G : Type*) [Group G] [Finite G] : Finite (MulAut G) :=
  Finite.of_injective (fun f : MulAut G => (f : G → G)) DFunLike.coe_injective

theorem inv_conj_mem_of_conj_mem {M : Type*} [Group M] [Finite M] {Y : Subgroup M} {c : M}
    (h : ∀ φ ∈ Y, c * φ * c⁻¹ ∈ Y) {φ : M} (hφ : φ ∈ Y) : c⁻¹ * φ * c ∈ Y := by
  let f : Y → Y := fun χ => ⟨c * χ * c⁻¹, h χ χ.2⟩
  have hf : Function.Injective f := by
    intro χ₁ χ₂ h12
    apply Subtype.ext
    have h' : c * (χ₁ : M) * c⁻¹ = c * χ₂ * c⁻¹ := congrArg Subtype.val h12
    simpa using h'
  obtain ⟨χ, hχ⟩ := (Finite.injective_iff_surjective.mp hf) ⟨φ, hφ⟩
  have e : φ = c * χ * c⁻¹ := (congrArg Subtype.val hχ).symm
  rw [e]
  simp [mul_assoc]

theorem inv_mapsTo_of_mapsTo {G : Type*} [Group G] [Finite G] (H : Subgroup G) (γ : MulAut G)
    (h : ∀ t ∈ H, γ t ∈ H) : ∀ t ∈ H, γ⁻¹ t ∈ H := by
  have hmap : H.map γ.toMonoidHom = H := by
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨t, ht, rfl⟩
      exact h t ht
    · rw [Subgroup.card_map_of_injective (f := γ.toMonoidHom) γ.injective]
  intro t ht
  have : t ∈ H.map γ.toMonoidHom := by
    rw [hmap]
    exact ht
  obtain ⟨s, hs, rfl⟩ := this
  simpa using hs

theorem inv_of_fixedPointFree {G : Type*} [Group G] {O : Subgroup G} [Finite O] {s : G}
    (hs : s * s = 1) (hn : ∀ x ∈ O, s * x * s⁻¹ ∈ O)
    (hC : ∀ x ∈ O, s * x = x * s → x = 1) : ∀ x ∈ O, s * x * s⁻¹ = x⁻¹ := by
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  set f : O → O := fun x => ⟨(x : G)⁻¹ * (s * x * s⁻¹), mul_mem (inv_mem x.2) (hn x x.2)⟩ with hf
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 : (x : G)⁻¹ * (s * x * s⁻¹) = (y : G)⁻¹ * (s * y * s⁻¹) := congrArg Subtype.val hxy
    have hmem : (y : G) * (x : G)⁻¹ ∈ O := mul_mem y.2 (inv_mem x.2)
    have hfix : s * ((y : G) * (x : G)⁻¹) = (y : G) * (x : G)⁻¹ * s := by
      calc s * ((y : G) * (x : G)⁻¹) = (y : G) * ((y : G)⁻¹ * (s * y * s⁻¹)) * s * (x : G)⁻¹ := by
            group
        _ = (y : G) * ((x : G)⁻¹ * (s * x * s⁻¹)) * s * (x : G)⁻¹ := by rw [← h1]
        _ = (y : G) * (x : G)⁻¹ * s := by group
    have := hC _ hmem hfix
    exact Subtype.ext (mul_inv_eq_one.1 this).symm
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.1 hinj
  intro z hz
  obtain ⟨x, hx⟩ := hsurj ⟨z, hz⟩
  have hz' : z = (x : G)⁻¹ * (s * x * s⁻¹) := (congrArg Subtype.val hx).symm
  rw [hz', hsi]
  calc s * ((x : G)⁻¹ * (s * x * s)) * s = s * (x : G)⁻¹ * s * x * (s * s) := by group
    _ = s * (x : G)⁻¹ * s * x := by rw [hs, mul_one]
    _ = s⁻¹ * (x : G)⁻¹ * s⁻¹ * x := by rw [hsi]
    _ = ((x : G)⁻¹ * (s * x * s))⁻¹ := by group

theorem inv_of_fpf {G : Type*} [Group G] {Q : Subgroup G} [Finite Q] {w : G}
    (hw : w * w = 1) (hN : ∀ q ∈ Q, w * q * w⁻¹ ∈ Q)
    (hfix : ∀ q ∈ Q, w * q * w⁻¹ = q → q = 1) : ∀ q ∈ Q, w * q * w⁻¹ = q⁻¹ := by
  have hw' : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw
  let ψ : Q → Q := fun m => ⟨(m : G)⁻¹ * (w * m * w⁻¹), mul_mem (inv_mem m.2) (hN _ m.2)⟩
  have hψ : Function.Injective ψ := by
    intro m m' h
    have h' : (m : G)⁻¹ * (w * m * w⁻¹) = (m' : G)⁻¹ * (w * m' * w⁻¹) := congrArg Subtype.val h
    have hB : w * (m' : G) * w⁻¹ = m' * ((m : G)⁻¹ * (w * m * w⁻¹)) := by rw [h']; group
    have hd : w * ((m' : G) * (m : G)⁻¹) * w⁻¹ = (m' : G) * (m : G)⁻¹ := by
      calc w * ((m' : G) * (m : G)⁻¹) * w⁻¹ = (w * m' * w⁻¹) * (w * m * w⁻¹)⁻¹ := by group
        _ = m' * ((m : G)⁻¹ * (w * m * w⁻¹)) * (w * m * w⁻¹)⁻¹ := by rw [hB]
        _ = (m' : G) * (m : G)⁻¹ := by group
    have h1 := hfix _ (mul_mem m'.2 (inv_mem m.2)) hd
    exact (Subtype.ext (mul_inv_eq_one.1 h1)).symm
  intro q hq
  obtain ⟨n, hn⟩ := (Finite.injective_iff_surjective.1 hψ) ⟨q, hq⟩
  have hn' : (n : G)⁻¹ * (w * n * w⁻¹) = q := congrArg Subtype.val hn
  have hww : w⁻¹ * w⁻¹ = 1 := by rw [← mul_inv_rev, hw, inv_one]
  rw [← hn']
  calc w * ((n : G)⁻¹ * (w * n * w⁻¹)) * w⁻¹ = w * (n : G)⁻¹ * w * n * (w⁻¹ * w⁻¹) := by group
    _ = w * (n : G)⁻¹ * w * n := by rw [hww, mul_one]
    _ = w * (n : G)⁻¹ * w⁻¹ * n := by rw [hw']
    _ = ((n : G)⁻¹ * (w * n * w⁻¹))⁻¹ := by group

theorem inv_of_fpf_involution {H : Type*} [Group H] [Finite H] {O : Subgroup H} {z : H}
    (hz2 : z * z = 1) (hO : ∀ x ∈ O, z * x * z⁻¹ ∈ O) (hC : ∀ x ∈ O, z * x = x * z → x = 1) :
    ∀ x ∈ O, z * x * z⁻¹ = x⁻¹ := by
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz2
  let f : O → O := fun x =>
    ⟨(x : H)⁻¹ * (z * x * z⁻¹), O.mul_mem (O.inv_mem x.2) (hO x x.2)⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 : (x : H)⁻¹ * (z * x * z⁻¹) = (y : H)⁻¹ * (z * y * z⁻¹) := congrArg Subtype.val hxy
    have h2 : (y : H) * (x : H)⁻¹ ∈ O := O.mul_mem y.2 (O.inv_mem x.2)
    have h3 : (y : H) * (x : H)⁻¹ = z * ((y : H) * (x : H)⁻¹) * z⁻¹ := by
      calc (y : H) * (x : H)⁻¹
          = ((y : H) * ((x : H)⁻¹ * (z * x * z⁻¹))) * (z * x * z⁻¹)⁻¹ := by group
        _ = ((y : H) * ((y : H)⁻¹ * (z * y * z⁻¹))) * (z * x * z⁻¹)⁻¹ := by rw [h1]
        _ = z * ((y : H) * (x : H)⁻¹) * z⁻¹ := by group
    have h4 : z * ((y : H) * (x : H)⁻¹) = ((y : H) * (x : H)⁻¹) * z := by
      calc z * ((y : H) * (x : H)⁻¹) = (z * ((y : H) * (x : H)⁻¹) * z⁻¹) * z := by group
        _ = ((y : H) * (x : H)⁻¹) * z := by rw [← h3]
    have h5 := hC _ h2 h4
    have : (y : H) = x := by
      have := congrArg (fun a => a * (x : H)) h5
      simpa using this
    exact (Subtype.ext this).symm
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  intro a ha
  obtain ⟨x, hx⟩ := hsurj ⟨a, ha⟩
  have hxa : (x : H)⁻¹ * (z * x * z⁻¹) = a := congrArg Subtype.val hx
  rw [← hxa]
  have e1 : z * ((x : H)⁻¹ * (z * x * z⁻¹)) * z⁻¹ = z * (x : H)⁻¹ * z * x * (z * z) := by
    rw [hzi]
    group
  have e2 : ((x : H)⁻¹ * (z * x * z⁻¹))⁻¹ = z * (x : H)⁻¹ * z * x := by
    calc ((x : H)⁻¹ * (z * x * z⁻¹))⁻¹ = z * (x : H)⁻¹ * z⁻¹ * x := by group
      _ = z * (x : H)⁻¹ * z * x := by rw [hzi]
  rw [e1, e2, hz2, mul_one]

theorem inv_smul_mem_of_finite {G Y : Type*} [Group G] [MulAction G Y] {g : G} {S : Set Y}
    (hS : S.Finite) (h : ∀ y ∈ S, g • y ∈ S) : ∀ y ∈ S, g⁻¹ • y ∈ S := by
  have hsub : (fun y => g • y) '' S ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  have himg : (fun y => g • y) '' S = S := by
    apply Set.eq_of_subset_of_ncard_le hsub _ hS
    rw [Set.ncard_image_of_injective _ (MulAction.injective g)]
  intro y hy
  rw [← himg] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  simpa using hz

theorem inverts_of_fixedPointFree {G : Type} [Group G] [Finite G] {E : Subgroup G} {t : G}
    (ht2 : t * t = 1) (hnorm : ∀ e ∈ E, t * e * t⁻¹ ∈ E)
    (hfix : ∀ e ∈ E, t * e * t⁻¹ = e → e = 1) : ∀ e ∈ E, t * e * t⁻¹ = e⁻¹ := by
  let φ : ↥E → ↥E := fun a =>
    ⟨(a : G)⁻¹ * (t * a * t⁻¹), E.mul_mem (E.inv_mem a.2) (hnorm a a.2)⟩
  have hinj : Function.Injective φ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have h : a⁻¹ * (t * a * t⁻¹) = b⁻¹ * (t * b * t⁻¹) := congrArg Subtype.val hab
    have h1 : b * a⁻¹ = (t * b * t⁻¹) * (t * a * t⁻¹)⁻¹ := by
      calc b * a⁻¹ = b * (a⁻¹ * (t * a * t⁻¹)) * (t * a * t⁻¹)⁻¹ := by group
        _ = b * (b⁻¹ * (t * b * t⁻¹)) * (t * a * t⁻¹)⁻¹ := by rw [h]
        _ = (t * b * t⁻¹) * (t * a * t⁻¹)⁻¹ := by group
    have hc : t * (b * a⁻¹) * t⁻¹ = b * a⁻¹ := by
      calc t * (b * a⁻¹) * t⁻¹ = (t * b * t⁻¹) * (t * a * t⁻¹)⁻¹ := by group
        _ = b * a⁻¹ := h1.symm
    have hmem : b * a⁻¹ ∈ E := E.mul_mem hb (E.inv_mem ha)
    have := hfix _ hmem hc
    exact Subtype.ext (mul_inv_eq_one.mp this).symm
  have hsurj := Finite.injective_iff_surjective.mp hinj
  intro e he
  obtain ⟨a, ha⟩ := hsurj ⟨e, he⟩
  have h : (a : G)⁻¹ * (t * a * t⁻¹) = e := congrArg Subtype.val ha
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
  rw [← h]
  rw [hti]
  calc t * ((a : G)⁻¹ * (t * a * t)) * t = t * (a : G)⁻¹ * t * a * (t * t) := by group
    _ = (a⁻¹ * (t * a * t))⁻¹ := by
      rw [ht2]
      simp [mul_assoc, hti]

theorem map_conj_eq_of_forall_conj {G : Type*} [Group G] [Finite G] {H : Subgroup G} {g : G}
    (hg : ∀ u ∈ H, g * u * g⁻¹ ∈ H) : H.map (MulAut.conj g).toMonoidHom = H := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact hg u hu
  · rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]

theorem map_eq_of_forall_mem {Q : Type} [Group Q] [Finite Q] {D : Subgroup Q} {x : Q}
    (h : ∀ y ∈ D, x * y * x⁻¹ ∈ D) : D.map (MulAut.conj x).toMonoidHom = D := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  · exact (Subgroup.card_map_of_injective (MulAut.conj x).injective).ge

theorem map_eq_of_le {M : Type*} [Group M] [Finite M] (α : MulAut M)
    {A : Subgroup M} (h : ∀ x ∈ A, α x ∈ A) : A.map α.toMonoidHom = A :=
  Subgroup.eq_of_le_of_card_ge (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
    (by rw [Subgroup.card_map_of_injective α.injective])

theorem map_eq_of_map_le {G : Type*} [Group G] [Finite G] (φ : MulAut G) {U : Subgroup G}
    (h : U.map φ.toMonoidHom ≤ U) : U.map φ.toMonoidHom = U :=
  Subgroup.eq_of_le_of_card_ge h (by rw [Subgroup.card_map_of_injective φ.injective])

theorem mem_normalizer_closure {Q : Type*} [Group Q] [Finite Q] {A : Set Q} {a : Q}
    (h : ∀ s ∈ A, a * s * a⁻¹ ∈ Subgroup.closure A) :
    a ∈ Subgroup.normalizer (Subgroup.closure A : Set Q) := by
  have hle : Subgroup.closure A ≤ (Subgroup.closure A).comap (MulAut.conj a).toMonoidHom := by
    rw [Subgroup.closure_le]
    exact fun s hs => h s hs
  exact Subgroup.mem_normalizer_fintype fun m hm => hle hm

open scoped Pointwise in
open Subgroup in
theorem mem_normalizer_closure_pair {G : Type*} [Group G] [Finite G] {a b t : G}
    (ha : t * a * t⁻¹ ∈ closure ({a, b} : Set G)) (hb : t * b * t⁻¹ ∈ closure ({a, b} : Set G)) :
    t ∈ normalizer (closure ({a, b} : Set G) : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq]
  apply Subgroup.eq_of_le_of_card_ge
  · rw [MonoidHom.map_closure, closure_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx <;> subst x
    · exact ha
    · exact hb
  · exact (Subgroup.card_map_of_injective (f := ((MulAut.conj t : MulAut G) : G →* G))
      (MulAut.conj t).injective).ge

theorem mem_normalizer_of_conj_le_finite {G : Type} [Group G] {S : Subgroup G} [Finite S]
    {g : G} (h : ∀ x ∈ S, g * x * g⁻¹ ∈ S) : g ∈ Subgroup.normalizer (S : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hle : S.map (MulAut.conj g).toMonoidHom ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]

theorem mem_normalizer_of_conj_mem' {G : Type*} [Group G] (J : Subgroup G) [Finite J] (g : G)
    (h : ∀ x ∈ J, g * x * g⁻¹ ∈ J) : g ∈ Subgroup.normalizer (J : Set G) := by
  rw [Subgroup.mem_set_normalizer_iff]
  intro n
  refine ⟨h n, fun hn => ?_⟩
  let f : J → J := fun y => ⟨g * y * g⁻¹, h y y.2⟩
  have hinj : Function.Injective f := fun y y' hyy => by
    have := congrArg Subtype.val hyy
    simp only [f, mul_left_inj, mul_right_inj] at this
    exact Subtype.ext this
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj ⟨g * n * g⁻¹, hn⟩
  have h1 : g * (y : G) * g⁻¹ = g * n * g⁻¹ := congrArg Subtype.val hy
  simp only [mul_left_inj, mul_right_inj] at h1
  rw [← h1]
  exact y.2

theorem mem_normalizer_of_finite {G : Type*} [Group G] {S : Set G} {g : G}
    (hfin : S.Finite) (h : ∀ x ∈ S, g * x * g⁻¹ ∈ S) :
    g ∈ Subgroup.normalizer S := by
  rw [Subgroup.mem_set_normalizer_iff]
  intro x
  constructor
  · exact h x
  · intro hx
    let f : G ↪ G :=
      ⟨fun y => g * y * g⁻¹, fun a b hab => by
        have := congrArg (fun z => g⁻¹ * z * g) hab
        simpa [mul_assoc] using this⟩
    have hsub : (f '' S) ⊆ S := by
      rintro _ ⟨y, hy, rfl⟩
      exact h y hy
    have heq : f '' S = S := Set.map_eq_of_subset hsub hfin
    have hx' : f x ∈ f '' S := by rw [heq]; exact hx
    obtain ⟨y, hy, hyx⟩ := hx'
    have : y = x := f.injective hyx
    rwa [this] at hy

theorem mem_normalizer_of_forall_conj_mem {G : Type} [Group G] [Finite G] {H : Subgroup G} {y : G}
    (h : ∀ n ∈ H, y * n * y⁻¹ ∈ H) : y ∈ Subgroup.normalizer (H : Set G) :=
  Subgroup.mem_normalizer_fintype h

open Subgroup in
theorem mem_normalizer_of_map_conj_le {G : Type*} [Group G] [Finite G] {H : Subgroup G} {g : G}
    (h : H.map (MulAut.conj g).toMonoidHom ≤ H) : g ∈ normalizer (H : Set G) :=
  mem_normalizer_iff_map_conj_eq.mpr (Subgroup.eq_of_le_of_card_ge h
    (Subgroup.card_map_of_injective (MulAut.conj g).injective).ge)

theorem normalizer_of_conj_le {K : Type*} [Group K] [Finite K] (H : Subgroup K) (b : K)
    (hb : ∀ h ∈ H, b * h * b⁻¹ ∈ H) : b ∈ Subgroup.normalizer (H : Set K) := by
  have hpow : ∀ t : ℕ, ∀ h ∈ H, b ^ t * h * (b ^ t)⁻¹ ∈ H := by
    intro t
    induction t with
    | zero => intro h hh; simpa using hh
    | succ t ih =>
      intro h hh
      rw [show b ^ (t + 1) * h * (b ^ (t + 1))⁻¹ = b * (b ^ t * h * (b ^ t)⁻¹) * b⁻¹ by
        rw [pow_succ']; group]
      exact hb _ (ih h hh)
  have hb1 : b ^ (orderOf b - 1) = b⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos b), pow_orderOf_eq_one]
  have hinv : ∀ h ∈ H, b⁻¹ * h * b⁻¹⁻¹ ∈ H := by
    intro h hh
    have := hpow (orderOf b - 1) h hh
    rwa [hb1] at this
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    exact hb h hh
  · intro hh
    have := hinv _ hh
    simpa [mul_assoc] using this

theorem pa450010_le_normalizer {G : Type*} [Group G] {S T : Set G} [Finite (Subgroup.closure T)]
    (h : ∀ c ∈ S, ∀ q ∈ T, c * q * c⁻¹ ∈ Subgroup.closure T) :
    Subgroup.closure S ≤ Subgroup.normalizer (Subgroup.closure T : Set G) := by
  refine (Subgroup.closure_le _).2 fun c hc => ?_
  set K := Subgroup.closure T
  have hle : K.map (MulAut.conj c).toMonoidHom ≤ K := by
    rw [MonoidHom.map_closure]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact h c hc q hq
  have hinj : Function.Injective (MulAut.conj c).toMonoidHom := (MulAut.conj c).injective
  have heq : K.map (MulAut.conj c).toMonoidHom = K :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [Subgroup.card_map_of_injective hinj])
  rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [← heq]
    exact ⟨x, hx, rfl⟩
  · intro hx
    rw [← heq] at hx
    obtain ⟨y, hy, e⟩ := hx
    have : y = x := hinj e
    rwa [← this]

theorem res1L2B_mem_normalizer {G : Type*} [Group G] [Finite G] (R : Subgroup G) {w : G}
    (hw : ∀ s ∈ R, w * s * w⁻¹ ∈ R) : w ∈ Subgroup.normalizer (R : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact hw s hs
  · exact (Subgroup.card_map_of_injective (f := (MulAut.conj w).toMonoidHom)
      (MulAut.conj w).injective).ge

theorem submonoid_inv_mem {G : Type*} [Group G] [Finite G] (M : Submonoid G) {x : G}
    (hx : x ∈ M) : x⁻¹ ∈ M := by
  have hpos : 0 < orderOf x := orderOf_pos x
  have h1 : x * x ^ (orderOf x - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  have h2 : x⁻¹ = x ^ (orderOf x - 1) := (eq_inv_of_mul_eq_one_right h1).symm
  rw [h2]
  exact Submonoid.pow_mem M hx _

section

open Subgroup
variable {A : Type} [Group A]

theorem ksm_mem_normalizer_of_map_le [Finite A] (K : Subgroup A) {h : A}
    (hK : ∀ v ∈ K, h * v * h⁻¹ ∈ K) : h ∈ normalizer (K : Set A) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨hK x, fun hx => ?_⟩
  have hm : Set.MapsTo (fun v => h * v * h⁻¹) (K : Set A) (K : Set A) := fun v hv => hK v hv
  have hb := ((Set.toFinite (K : Set A)).injOn_iff_bijOn_of_mapsTo hm).mp (by
    intro v _ w _ hvw
    simpa using hvw)
  obtain ⟨y, hy, hyx⟩ := hb.surjOn hx
  have : y = x := by simpa using hyx
  rw [← this]
  exact hy

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem cyc_inv_unique [Finite G] {F : Subgroup G} (hF : IsCyclic ↥F) {a b : G}
    (ha : a ∈ F) (hb : b ∈ F) (ha2 : a * a = 1) (hb2 : b * b = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    a = b := by
  classical
  have := Fintype.ofFinite ↥F
  have h := IsCyclic.card_pow_eq_one_le (α := ↥F) (n := 2) (by norm_num)
  by_contra hab
  let a' : ↥F := ⟨a, ha⟩
  let b' : ↥F := ⟨b, hb⟩
  have hsub : ({1, a', b'} : Finset ↥F) ⊆ Finset.univ.filter (fun x : ↥F => x ^ 2 = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [a', b', pow_two, Subtype.ext_iff, ha2, hb2]
  have hcard : ({1, a', b'} : Finset ↥F).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · intro e
      simp only [Finset.mem_singleton] at e
      exact hab (congrArg Subtype.val e)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · intro e; exact ha1 (congrArg Subtype.val e).symm
      · intro e; exact hb1 (congrArg Subtype.val e).symm
  have := Finset.card_le_card hsub
  omega

end

section

open Subgroup
variable {G : Type} [Group G]

theorem finite_subgroup [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

theorem map_eq_of_mem_normalizer [Finite G] {B : Subgroup G} {g : G}
    (hg : g ∈ normalizer (B : Set G)) : B.map (MulAut.conj g).toMonoidHom = B := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_normalizer_iff.mp hg x).mp hx
  · rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem conj_eq_inv_of_trivial_inf {K : Subgroup G} {y : G}
    (hyK : ∀ k ∈ K, y * k * y⁻¹ ∈ K) (hy2 : y * y = 1)
    (hfix : ∀ k ∈ K, k * y = y * k → k = 1) {k : G} (hk : k ∈ K) : y * k * y⁻¹ = k⁻¹ := by
  let φ : K →* K :=
    { toFun := fun a => ⟨y * a * y⁻¹, hyK a a.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_assoc] }
  have hφ : MonoidHom.FixedPointFree φ := by
    intro a ha
    have h : y * (a : G) * y⁻¹ = a := congrArg Subtype.val ha
    apply Subtype.ext
    apply hfix a a.2
    calc (a : G) * y = y * a * y⁻¹ * y := by rw [h]
      _ = y * a := by group
  have hinv : Function.Involutive φ := by
    intro a
    apply Subtype.ext
    change y * (y * (a : G) * y⁻¹) * y⁻¹ = a
    have hy : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy2
    rw [hy]
    calc y * (y * (a : G) * y) * y = (y * y) * a * (y * y) := by group
      _ = a := by rw [hy2]; group
  have h := congrFun (MonoidHom.FixedPointFree.coe_eq_inv_of_involutive hφ hinv) ⟨k, hk⟩
  exact congrArg Subtype.val h

end

section

open Subgroup
variable {M : Type*} [Group M]

theorem closure_subset_of_mul_left [Finite M] {s : Set M} {T : Set M} (h1 : (1 : M) ∈ T)
    (hmul : ∀ g ∈ s, ∀ y ∈ T, g * y ∈ T) : ∀ x ∈ closure s, x ∈ T := by
  have hpow : ∀ g ∈ s, ∀ k : ℕ, ∀ y ∈ T, g ^ k * y ∈ T := by
    intro g hg k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih =>
      intro y hy
      rw [pow_succ', mul_assoc]
      exact hmul g hg _ (ih y hy)
  intro x hx
  induction hx using Subgroup.closure_induction_left with
  | one => exact h1
  | mul_left g hg y _ ih => exact hmul g hg y ih
  | inv_mul_cancel g hg y _ ih =>
    have e : g⁻¹ = g ^ (orderOf g - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos g),
        pow_orderOf_eq_one]
    rw [e]
    exact hpow g hg _ y ih

end

section

open Subgroup
variable {X : Type*} [Group X] [Finite X]

theorem mem_normalizer_of_forall {A : Subgroup X} {k : X}
    (h : ∀ z ∈ A, k * z * k⁻¹ ∈ A) : k ∈ normalizer (A : Set X) :=
  Subgroup.mem_normalizer_fintype h

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem od_mem_normalizer_of_conj_subset {g : G} {A : Subgroup G} (h : ∀ x ∈ A, g * x * g⁻¹ ∈ A) :
    g ∈ normalizer (A : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hle : A.map (MulAut.conj g).toMonoidHom ≤ A := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [MulAut.conj_apply] using h x hx
  exact Subgroup.eq_of_le_of_card_ge hle
    (by rw [Subgroup.card_map_of_injective (MulAut.conj g).injective])

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

end

section

open scoped commutatorElement
open Subgroup
variable {K : Type} [Group K]

theorem inv_mem_of_forall_mem [Finite K] (X : Subgroup K) (a : MulAut K)
    (ha : ∀ x ∈ X, a x ∈ X) : ∀ x ∈ X, a⁻¹ x ∈ X := by
  have hle : X.map a.toMonoidHom ≤ X := by
    rintro _ ⟨x, hx, rfl⟩
    exact ha x hx
  have heq : X.map a.toMonoidHom = X :=
    Subgroup.eq_of_le_of_card_ge hle (by
      rw [Subgroup.card_map_of_injective a.injective])
  intro x hx
  have : x ∈ X.map a.toMonoidHom := by rw [heq]; exact hx
  obtain ⟨y, hy, rfl⟩ := this
  show a⁻¹ (a y) ∈ X
  simpa using hy

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

set_option linter.unusedSectionVars false in
theorem mem_klein_cases {w₀ w₁ : G} (h₀ : w₀ * w₀ = 1) (h₁ : w₁ * w₁ = 1)
    (hc : w₀ * w₁ = w₁ * w₀) {g : G} (hg : g ∈ Subgroup.closure ({w₀, w₁} : Set G)) :
    g = 1 ∨ g = w₀ ∨ g = w₁ ∨ g = w₀ * w₁ := by
  have e01 : w₀ * (w₀ * w₁) = w₁ := by rw [← mul_assoc, h₀, one_mul]
  have e10 : w₁ * (w₀ * w₁) = w₀ := by rw [← mul_assoc, ← hc, mul_assoc, h₁, mul_one]
  have e01' : (w₀ * w₁) * w₀ = w₁ := by rw [hc, mul_assoc, h₀, mul_one]
  have e10' : (w₀ * w₁) * w₁ = w₀ := by rw [mul_assoc, h₁, mul_one]
  have e22 : (w₀ * w₁) * (w₀ * w₁) = 1 := by
    calc (w₀ * w₁) * (w₀ * w₁) = w₀ * (w₁ * w₀) * w₁ := by group
      _ = w₀ * (w₀ * w₁) * w₁ := by rw [← hc]
      _ = (w₀ * w₀) * (w₁ * w₁) := by group
      _ = 1 := by rw [h₀, h₁, one_mul]
  have i0 : w₀⁻¹ = w₀ := inv_eq_of_mul_eq_one_right h₀
  have i1 : w₁⁻¹ = w₁ := inv_eq_of_mul_eq_one_right h₁
  have i2 : (w₀ * w₁)⁻¹ = w₀ * w₁ := inv_eq_of_mul_eq_one_right e22
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl | hu
    · exact Or.inr (Or.inl rfl)
    · rw [Set.mem_singleton_iff.mp hu]
      exact Or.inr (Or.inr (Or.inl rfl))
  | one => exact Or.inl rfl
  | mul u v _ _ hu hv =>
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [h₀, h₁, e01, e10, e01', e10', e22, hc.symm]
  | inv u _ hu =>
    rcases hu with rfl | rfl | rfl | rfl <;> simp [i0, i1, i2]

set_option linter.unusedSectionVars false in
theorem sec8t84g3b_norm_of_cent {S : Subgroup G} {g : G} (h : ∀ s ∈ S, g * s = s * g) :
    g ∈ Subgroup.normalizer (S : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [h x hx, mul_inv_cancel_right]
    exact hx
  · intro hx
    have h1 := h _ hx
    have h2 : g * (g * x * g⁻¹) = g * x := by
      rw [h1]; group
    have h3 : g * x * g⁻¹ = x := mul_left_cancel h2
    rwa [h3] at hx

end

section

open scoped commutatorElement
variable {Q : Type} [Group Q] [Finite Q]

theorem le_normalizer_of_conj_mem {H N : Subgroup Q}
    (h : ∀ g ∈ H, ∀ n ∈ N, g * n * g⁻¹ ∈ N) : H ≤ Subgroup.normalizer (N : Set Q) :=
  fun g hg => Subgroup.mem_normalizer_fintype fun n hn => h g hg n hn

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

theorem subgroupOfList_exists [Finite X] (L : List X) (h1 : (1 : X) ∈ L)
    (hmul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L) : ∃ H : Subgroup X, ∀ x, x ∈ H ↔ x ∈ L := by
  have hpow : ∀ x ∈ L, ∀ n : ℕ, x ^ n ∈ L := by
    intro x hx n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx
  have hinv : ∀ x ∈ L, x⁻¹ ∈ L := by
    intro x hx
    have hpos := orderOf_pos x
    have : x⁻¹ = x ^ (orderOf x - 1) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv', ← pow_succ', Nat.sub_add_cancel hpos,
        pow_orderOf_eq_one]
    rw [this]
    exact hpow x hx _
  exact ⟨{ carrier := {x | x ∈ L}
           one_mem' := h1
           mul_mem' := fun {a b} ha hb => hmul a ha b hb
           inv_mem' := fun {x} hx => hinv x hx }, fun x => Iff.rfl⟩

end

section

open scoped commutatorElement
variable {Y : Type} [Group Y] [Finite Y]

set_option linter.unusedSectionVars false in
theorem mem_normalizer_of_maps_gens {S₀ : Set Y} {y : Y}
    (h : ∀ s ∈ S₀, y * s * y⁻¹ ∈ Subgroup.closure S₀) :
    y ∈ Subgroup.normalizer ((Subgroup.closure S₀ : Subgroup Y) : Set Y) := by
  have hle : Subgroup.closure S₀ ≤ (Subgroup.closure S₀).comap (MulAut.conj y).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro s hs
    exact h s hs
  exact Subgroup.mem_normalizer_fintype fun x hx => hle hx

end

section

open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

theorem eq_inv_of_forall_ne [Finite Γ] {K : Subgroup Γ} {a : Γ} (ha : a * a = 1)
    (hK : ∀ k ∈ K, a * k * a⁻¹ ∈ K) (hfix : ∀ k ∈ K, a * k * a⁻¹ = k → k = 1) :
    ∀ k ∈ K, a * k * a⁻¹ = k⁻¹ := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  let ψ : ↥K → ↥K := fun k => ⟨(k : Γ)⁻¹ * (a * k * a⁻¹), K.mul_mem (K.inv_mem k.2) (hK k k.2)⟩
  have hinj : Function.Injective ψ := by
    intro k l hkl
    have h1 : (k : Γ)⁻¹ * (a * k * a⁻¹) = (l : Γ)⁻¹ * (a * l * a⁻¹) := congrArg Subtype.val hkl
    have h2 : a * ((l : Γ) * (k : Γ)⁻¹) * a⁻¹ = (l : Γ) * (k : Γ)⁻¹ := by
      calc a * ((l : Γ) * (k : Γ)⁻¹) * a⁻¹ = (a * l * a⁻¹) * (a * k * a⁻¹)⁻¹ := by group
        _ = (l : Γ) * (k : Γ)⁻¹ := by
          have e1 : a * (l : Γ) * a⁻¹ = (l : Γ) * ((k : Γ)⁻¹ * (a * k * a⁻¹)) := by
            calc a * (l : Γ) * a⁻¹ = (l : Γ) * ((l : Γ)⁻¹ * (a * l * a⁻¹)) := by group
              _ = _ := by rw [← h1]
          rw [e1]
          group
    have h3 : (l : Γ) * (k : Γ)⁻¹ = 1 := hfix _ (K.mul_mem l.2 (K.inv_mem k.2)) h2
    exact Subtype.ext (mul_inv_eq_one.1 h3).symm
  have hsurj : Function.Surjective ψ := Finite.injective_iff_surjective.1 hinj
  intro k hk
  obtain ⟨j, hj⟩ := hsurj ⟨k, hk⟩
  have hjk : (j : Γ)⁻¹ * (a * j * a⁻¹) = k := congrArg Subtype.val hj
  rw [← hjk]
  set j' : Γ := (j : Γ) with hj'
  have ha2' : a⁻¹ * a⁻¹ = 1 := by rw [← mul_inv_rev, ha, inv_one]
  have : a * (j'⁻¹ * (a * j' * a⁻¹)) * a⁻¹ = (a * j'⁻¹ * a⁻¹) * ((a * a) * j' * (a⁻¹ * a⁻¹)) := by
    group
  rw [this, ha, ha2']
  group

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

set_option linter.unusedSectionVars false in
theorem mem_normalizer_of_forall_comm {N : Subgroup G} {x : G} (hc : ∀ n ∈ N, n * x = x * n) :
    x ∈ normalizer (N : Set G) :=
  mem_normalizer_fintype fun n hn => by
    rw [← hc n hn, mul_inv_cancel_right]
    exact hn

end

section

variable {G : Type} [Group G] [Finite G]

theorem le_normalizer_of_commute' {A B : Subgroup G} (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    B ≤ Subgroup.normalizer (A : Set G) := fun b hb =>
  Subgroup.mem_normalizer_fintype fun a ha => by
    rw [← h a ha b hb, mul_inv_cancel_right]
    exact ha

theorem mem_normalizer_of_le_cyclic {D E : Subgroup G} (hD : IsCyclic ↥D) (hED : E ≤ D)
    {g : G} (hgD : g ∈ Subgroup.normalizer (D : Set G)) :
    g ∈ Subgroup.normalizer (E : Set G) := by
  have := hD
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hle : E.map (MulAut.conj g).toMonoidHom ≤ D := by
    rw [← Subgroup.mem_normalizer_iff_map_conj_eq.mp hgD]
    exact Subgroup.map_mono hED
  have hcard : Nat.card ((E.map (MulAut.conj g).toMonoidHom).subgroupOf D) =
      Nat.card (E.subgroupOf D) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hED).toEquiv,
      Subgroup.card_map_of_injective (MulAut.conj g).injective]
  have h := (IsCyclic.subgroup_eq_iff_card_eq).mpr hcard
  rw [Subgroup.subgroupOf_inj, inf_eq_left.mpr hle, inf_eq_left.mpr hED] at h
  exact h

end

section

variable {V : Type*} [CommGroup V]

end

section

variable {V : Type} [CommGroup V]

end

section

variable {Γ : Type*} [Group Γ]

theorem map_conj_eq_of_le [Finite Γ] {g : Γ} {K : Subgroup Γ}
    (h : K.map (MulAut.conj g).toMonoidHom ≤ K) : K.map (MulAut.conj g).toMonoidHom = K :=
  Subgroup.eq_of_le_of_card_ge h (by rw [Subgroup.card_map_of_injective (MulAut.conj g).injective])

end

section

variable {Γ : Type} [Group Γ]

theorem mem_submonoid_of_finite [Finite Γ] {S : Set Γ} {x : Γ} (hx : x ∈ Subgroup.closure S) :
    x ∈ Submonoid.closure S := by
  let H : Subgroup Γ :=
    { Submonoid.closure S with
      inv_mem' := fun {y} hy => by
        have hc : 0 < Nat.card Γ := Nat.card_pos
        have e : y⁻¹ = y ^ (Nat.card Γ - 1) := by
          refine (eq_inv_of_mul_eq_one_left ?_).symm
          rw [← pow_succ, Nat.sub_add_cancel hc, pow_card_eq_one']
        rw [e]
        exact Submonoid.pow_mem _ hy _ }
  have hle : Subgroup.closure S ≤ H := (Subgroup.closure_le H).2 Submonoid.subset_closure
  exact hle hx

end

section

universe u

theorem closure_subset_of_left {G : Type*} [Group G] [Finite G] {S T : Set G}
    (h1 : (1 : G) ∈ T) (hT : ∀ s ∈ S, ∀ t ∈ T, s * t ∈ T) :
    (Subgroup.closure S : Set G) ⊆ T := by
  have hmul : ∀ x y : G, (∀ t ∈ T, x * t ∈ T) → (∀ t ∈ T, y * t ∈ T) →
      ∀ t ∈ T, x * y * t ∈ T := fun x y hx hy t ht => by
    rw [mul_assoc]
    exact hx _ (hy t ht)
  have hpow : ∀ x : G, (∀ t ∈ T, x * t ∈ T) → ∀ k : ℕ, ∀ t ∈ T, x ^ k * t ∈ T := by
    intro x hx k
    induction k with
    | zero => intro t ht; rwa [pow_zero, one_mul]
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih hx
  let M : Subgroup G :=
    { carrier := {x | ∀ t ∈ T, x * t ∈ T}
      mul_mem' := fun {x y} hx hy => hmul x y hx hy
      one_mem' := fun t ht => by rwa [one_mul]
      inv_mem' := fun {x} hx => by
        have e : x⁻¹ = x ^ (orderOf x - 1) := by
          rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ,
            Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
        show ∀ t ∈ T, x⁻¹ * t ∈ T
        rw [e]
        exact hpow x hx _ }
  have hle : Subgroup.closure S ≤ M := by
    rw [Subgroup.closure_le]
    intro s hs t ht
    exact hT s hs t ht
  intro x hx
  have := hle hx 1 h1
  rwa [mul_one] at this

theorem conj_eq_inv_of_fixed_point_free {X : Type*} [Group X] (M : Subgroup X) [M.Normal]
    [Finite M] (w : X) (hw : w * w = 1) (hfix : ∀ m ∈ M, w * m * w⁻¹ = m → m = 1) :
    ∀ m ∈ M, w * m * w⁻¹ = m⁻¹ := by
  classical
  have hw' : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw
  let ψ : M → M := fun m => ⟨(m : X)⁻¹ * (w * m * w⁻¹),
    mul_mem (inv_mem m.2) (Subgroup.Normal.conj_mem _ m.2 w)⟩
  have hψ : Function.Injective ψ := by
    intro m m' h
    have h' : (m : X)⁻¹ * (w * m * w⁻¹) = (m' : X)⁻¹ * (w * m' * w⁻¹) := congrArg Subtype.val h
    have hB : w * (m' : X) * w⁻¹ = m' * ((m : X)⁻¹ * (w * m * w⁻¹)) :=
      inv_mul_eq_iff_eq_mul.1 h'.symm
    have hd : w * ((m' : X) * (m : X)⁻¹) * w⁻¹ = (m' : X) * (m : X)⁻¹ := by
      calc w * ((m' : X) * (m : X)⁻¹) * w⁻¹
          = (w * (m' : X) * w⁻¹) * (w * (m : X) * w⁻¹)⁻¹ := by group
        _ = (m' : X) * ((m : X)⁻¹ * (w * m * w⁻¹)) * (w * (m : X) * w⁻¹)⁻¹ := by rw [hB]
        _ = (m' : X) * (m : X)⁻¹ := by group
    have h1 : (m' : X) * (m : X)⁻¹ = 1 := hfix _ (mul_mem m'.2 (inv_mem m.2)) hd
    exact (Subtype.ext (mul_inv_eq_one.1 h1)).symm
  have hsurj := Finite.injective_iff_surjective.1 hψ
  intro m hm
  obtain ⟨⟨n, hn⟩, hnm⟩ := hsurj ⟨m, hm⟩
  have hn' : (n : X)⁻¹ * (w * n * w⁻¹) = m := congrArg Subtype.val hnm
  rw [← hn', hw']
  simp only [mul_inv_rev, inv_inv, mul_assoc, hw', hw, mul_one]

open scoped Pointwise IsMulCommutative commutatorElement in
theorem conj_inv_mem_of_conj_mem_finite_sec9
  {G : Type u} [Group G] [Finite G]
  {MF : Subgroup G} {g : G}
  (hconjMF : ∀ h : MF, g⁻¹ * (h : G) * g ∈ MF) :
  ∀ h : MF, g * (h : G) * g⁻¹ ∈ MF := by
  classical
  let : Fintype MF := Fintype.ofFinite MF
  let f : MF → MF := fun h => ⟨g⁻¹ * (h : G) * g, hconjMF h⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hval := congrArg Subtype.val hxy
    dsimp [f] at hval
    calc
      (x : G) = g * (g⁻¹ * (x : G) * g) * g⁻¹ := by group
      _ = g * (g⁻¹ * (y : G) * g) * g⁻¹ := by rw [hval]
      _ = (y : G) := by group
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, rfl⟩ |>.2
  intro h
  rcases hf_surj h with ⟨k, hk⟩
  have hkval := congrArg Subtype.val hk
  dsimp [f] at hkval
  have hk_eq : (k : G) = g * (h : G) * g⁻¹ := by
    calc
      (k : G) = g * (g⁻¹ * (k : G) * g) * g⁻¹ := by group
      _ = g * (h : G) * g⁻¹ := by rw [hkval]
  simp [← hk_eq, k.property]

theorem covbarrank_exists_minimal {B : Type} [Group B] [Finite B] {K : Subgroup B}
    [K.Normal] (hK : K ≠ ⊥) :
    ∃ S : Subgroup B, S.Normal ∧ S ≠ ⊥ ∧ S ≤ K ∧
      ∀ M : Subgroup B, M.Normal → M ≤ S → M = ⊥ ∨ M = S := by
  obtain ⟨S, ⟨hSn, hS1, hSK⟩, hmin⟩ :=
    (Set.toFinite {M : Subgroup B | M.Normal ∧ M ≠ ⊥ ∧ M ≤ K}).exists_minimal
      ⟨K, inferInstance, hK, le_rfl⟩
  refine ⟨S, hSn, hS1, hSK, fun M hM hle => ?_⟩
  by_cases hM1 : M = ⊥
  · exact Or.inl hM1
  · exact Or.inr (le_antisymm hle (hmin ⟨hM, hM1, hle.trans hSK⟩ hle))

theorem exists_addEquiv_of_map_mul {Γ : Type*} [Group Γ] {A : Type*} [AddGroup A] [Finite A]
    (f : A → Γ) (hf_add : ∀ a b, f (a + b) = f a * f b) (hf_inj : Function.Injective f)
    (τ : MulAut Γ) (hτ : ∀ a, ∃ b, τ (f a) = f b) : ∃ l : A ≃+ A, ∀ a, τ (f a) = f (l a) := by
  choose l hl using hτ
  have hadd : ∀ a b, l (a + b) = l a + l b := by
    intro a b
    apply hf_inj
    have e1 : f (l (a + b)) = f (l a) * f (l b) := by
      rw [← hl, ← hl, ← hl, hf_add, map_mul]
    rw [e1, hf_add]
  have hinj : Function.Injective l := by
    intro a b hab
    apply hf_inj
    apply τ.injective
    rw [hl, hl, hab]
  exact ⟨AddEquiv.ofBijective (AddMonoidHom.mk' l hadd)
    ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, hl⟩

theorem exists_minimal_normal_ne_bot {X : Type*} [Group X] [Finite X] [Nontrivial X] :
    ∃ K : Subgroup X, K.Normal ∧ K ≠ ⊥ ∧
      ∀ K' : Subgroup X, K'.Normal → K' ≤ K → K' = ⊥ ∨ K' = K := by
  classical
  have htb : (⊤ : Subgroup X) ≠ ⊥ := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (1 : X)
    have hxt : x ∈ (⊤ : Subgroup X) := Subgroup.mem_top x
    rw [h, Subgroup.mem_bot] at hxt
    exact hx hxt
  have hex : ∃ n : ℕ, ∃ K : Subgroup X, K.Normal ∧ K ≠ ⊥ ∧ Nat.card K = n :=
    ⟨_, ⊤, inferInstance, htb, rfl⟩
  obtain ⟨K, hKn, hKb, hKc⟩ := Nat.find_spec hex
  refine ⟨K, hKn, hKb, ?_⟩
  intro K' hK'n hK'K
  by_cases h' : K' = ⊥
  · exact Or.inl h'
  right
  by_contra hne
  have hlt : Nat.card K' < Nat.find hex := by
    rw [← hKc]
    rcases (Subgroup.card_le_of_le hK'K).lt_or_eq with hl | he
    · exact hl
    · exact absurd (Subgroup.eq_of_le_of_card_ge hK'K he.ge) hne
  exact Nat.find_min hex hlt ⟨K', hK'n, h', rfl⟩

theorem exists_normal_minimal_le {G : Type*} [Group G] [Finite G]
    {Q : Subgroup G} (hQn : Q.Normal) (hQ : Q ≠ ⊥) :
    ∃ P : Subgroup G, P.Normal ∧ P ≠ ⊥ ∧ P ≤ Q ∧ ∀ R ≤ P, R.Normal → R = ⊥ ∨ R = P := by
  classical
  have hex : ∃ n, ∃ R : Subgroup G, R.Normal ∧ R ≠ ⊥ ∧ R ≤ Q ∧ Nat.card R = n :=
    ⟨_, Q, hQn, hQ, le_rfl, rfl⟩
  obtain ⟨P, hPn, hP1, hPQ, hPc⟩ := Nat.find_spec hex
  refine ⟨P, hPn, hP1, hPQ, fun R hRP hRn => ?_⟩
  by_cases hR : R = ⊥
  · exact Or.inl hR
  · refine Or.inr (Subgroup.eq_of_le_of_card_ge hRP ?_)
    rw [hPc]
    exact Nat.find_min' hex ⟨R, hRn, hR, hRP.trans hPQ, rfl⟩

theorem h74_finite_subgroup (M : Type*) [Group M] [Finite M] : Finite (Subgroup M) :=
  Finite.of_injective (fun H : Subgroup M => (H : Set M)) SetLike.coe_injective

theorem inv_mapsTo {G : Type*} [Group G] {M : Subgroup G} [Finite M]
    {y : MulAut G} (hy : ∀ m ∈ M, y m ∈ M) : ∀ m ∈ M, y⁻¹ m ∈ M := by
  classical
  have hinj : Function.Injective (fun m : M => (⟨y m, hy m m.2⟩ : M)) := by
    intro a b hab
    exact Subtype.ext (y.injective (congrArg Subtype.val hab))
  have hsurj : Function.Surjective (fun m : M => (⟨y m, hy m m.2⟩ : M)) :=
    Finite.injective_iff_surjective.1 hinj
  intro m hm
  obtain ⟨m', hm'⟩ := hsurj ⟨m, hm⟩
  have hm'' : y m' = m := congrArg Subtype.val hm'
  subst hm''
  simp

theorem inv_mem_of_finiteG {M : Type*} [Monoid M] [Finite M] {C : Submonoid M} {x y : M}
    (hx : x ∈ C) (hxy : x * y = 1) (hyx : y * x = 1) : y ∈ C := by
  let u : Mˣ := ⟨x, y, hxy, hyx⟩
  have : Finite Mˣ := Finite.of_injective (fun v : Mˣ => (v : M)) Units.val_injective
  have hpos := (isOfFinOrder_of_finite u).orderOf_pos
  have e : u⁻¹ = u ^ (orderOf u - 1) := by
    calc u⁻¹ = u⁻¹ * u ^ orderOf u := by rw [pow_orderOf_eq_one, mul_one]
      _ = u⁻¹ * (u * u ^ (orderOf u - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ = u ^ (orderOf u - 1) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hy : y = ((u ^ (orderOf u - 1) : Mˣ) : M) := by rw [← e]; rfl
  rw [hy, Units.val_pow_eq_pow_val]
  exact pow_mem hx _

theorem kgFrame_conj_mem_normalizer {L' : Type} [Group L'] {A : Subgroup (MulAut L')} [Finite A]
    (m : L') (h : ∀ a : A, ∃ b : A,
      MulAut.conj m * (a : MulAut L') * (MulAut.conj m)⁻¹ = (b : MulAut L')) :
    MulAut.conj m ∈ Subgroup.normalizer (A : Set (MulAut L')) := by
  let c : MulAut L' := MulAut.conj m
  rw [Subgroup.mem_set_normalizer_iff]
  intro v
  constructor
  · intro hv
    obtain ⟨b, hb⟩ := h ⟨v, hv⟩
    rw [hb]
    exact b.2
  · intro hv
    have hmaple : A.map (MulAut.conj c).toMonoidHom ≤ A := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨b, hb⟩ := h ⟨w, hw⟩
      rw [show (MulAut.conj c).toMonoidHom w = c * w * c⁻¹ from MulAut.conj_apply c w, hb]
      exact b.2
    have hcard : Nat.card (A.map (MulAut.conj c).toMonoidHom) = Nat.card A :=
      Subgroup.card_map_of_injective (MulAut.conj c).injective
    have hEq : A.map (MulAut.conj c).toMonoidHom = A :=
      Subgroup.eq_of_le_of_card_ge hmaple (le_of_eq hcard.symm)
    have hmem : (MulAut.conj c).toMonoidHom v ∈ A.map (MulAut.conj c).toMonoidHom := by
      rw [hEq]
      exact hv
    obtain ⟨u, hu, huv⟩ := Subgroup.mem_map.1 hmem
    have huv' : u = v := (MulAut.conj c).injective huv
    rwa [← huv']

theorem ltqRt_map_eq {X : Type} [Group X] [Finite X] {A : Subgroup (MulAut X)}
    {J : Subgroup X} (hnorm : ∀ a ∈ A, ∀ j ∈ J, a j ∈ J) {a : MulAut X} (ha : a ∈ A) :
    J.map a.toMonoidHom = J := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · intro x hx
    rw [Subgroup.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hnorm a ha y hy
  · rw [Subgroup.card_map_of_injective a.injective]

lemma map_self_of_mapsTo {F : Type*} [Group F] [Finite F] (e : MulAut F)
    (H : Subgroup F) (he : ∀ x ∈ H, e x ∈ H) : H.map (e : F →* F) = H := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · intro x hx
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact he y hy
  · exact (Subgroup.card_map_of_injective (f := (e : F →* F)) e.injective).ge

theorem mem_iff_of_aut_mem {Y : Type*} [Group Y] [Finite Y] {S : Subgroup Y} {φ : MulAut Y}
    (hφ : ∀ w ∈ S, φ w ∈ S) (w : Y) : w ∈ S ↔ φ w ∈ S := by
  refine ⟨hφ w, fun hw => ?_⟩
  have hle : S.map φ.toMonoidHom ≤ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hφ z hz
  have heq : S.map φ.toMonoidHom = S :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [Subgroup.card_map_of_injective φ.injective])
  rw [← heq] at hw
  obtain ⟨z, hz, hzw⟩ := hw
  have : z = w := φ.injective hzw
  rwa [← this]

theorem mem_normalizer_of_mapsTo {H : Type*} [Group H] {W' : Subgroup H} {u : H}
    [Finite ↥W'] (h : ∀ v ∈ W', u * v * u⁻¹ ∈ W') :
    u ∈ Subgroup.normalizer (W' : Set H) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · exact fun hx => h x hx
  · intro hx
    let f : ↥W' → ↥W' := fun v => ⟨u * v * u⁻¹, h v v.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      have h1 : u * (a : H) * u⁻¹ = u * (b : H) * u⁻¹ := congrArg Subtype.val hab
      exact mul_left_cancel (mul_right_cancel h1)
    have hsurj : Function.Surjective f := (Finite.injective_iff_surjective).mp hf
    obtain ⟨v, hv⟩ := hsurj ⟨u * x * u⁻¹, hx⟩
    have hv' : u * v * u⁻¹ = u * x * u⁻¹ := congrArg Subtype.val hv
    have hxv : v = x := mul_left_cancel (mul_right_cancel hv')
    rw [← hxv]
    exact v.2

theorem s16h_e3A_finite_mulAut {X : Type*} [Mul X] [Finite X] : Finite (MulAut X) := by
  classical
  exact Finite.of_injective (fun f : MulAut X => (f : X → X))
    (fun f g h => MulEquiv.ext (congrFun h))

theorem w16l_mem_normalizer_closure_of_gen {G : Type*} [Group G] [Finite G]
    {x : G} {s : Set G} (h : ∀ g ∈ s, x * g * x⁻¹ ∈ Subgroup.closure s) :
    x ∈ Subgroup.normalizer (Subgroup.closure s : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hle : (Subgroup.closure s).map (MulAut.conj x).toMonoidHom ≤ Subgroup.closure s := by
    rw [MonoidHom.map_closure]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    simpa [MulAut.conj_apply] using h g hg
  have hcard : Nat.card ((Subgroup.closure s).map (MulAut.conj x).toMonoidHom) =
      Nat.card (Subgroup.closure s) :=
    Subgroup.card_map_of_injective (MulAut.conj x).injective
  exact Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard.symm)

theorem z4i_map_eq_of_forall_mem {S : Type*} [Group S] [Finite S] (ρ : MulAut S)
    (N : Subgroup S) (hN : ∀ n ∈ N, ρ n ∈ N) : N.map ρ.toMonoidHom = N := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rintro x ⟨n, hn, rfl⟩
    exact hN n hn
  · rw [Subgroup.card_map_of_injective ρ.injective]

section

open Equiv
variable {V : Type} [CommGroup V] [Finite V] {X : Subgroup (MulAut V)}

theorem cbo_inv_conj_mem {g : MulAut V} (hg : ∀ x ∈ X, g * x * g⁻¹ ∈ X) :
    ∀ y ∈ X, g⁻¹ * y * g ∈ X := by
  let φ : ↥X → ↥X := fun x => ⟨g * x * g⁻¹, hg x x.2⟩
  have hφ : Function.Injective φ := by
    intro x y hxy
    have h : g * (x : MulAut V) * g⁻¹ = g * (y : MulAut V) * g⁻¹ := congrArg Subtype.val hxy
    exact Subtype.ext (by simpa using h)
  intro y hy
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hφ ⟨y, hy⟩
  have h : g * (x : MulAut V) * g⁻¹ = y := congrArg Subtype.val hx
  have h' : g⁻¹ * y * g = x := by rw [← h]; group
  rw [h']
  exact x.2

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem norm_inv_of_norm {L : Subgroup G} {h : G}
    (hc : ∀ l ∈ L, h * l * h⁻¹ ∈ L) : ∀ l ∈ L, h⁻¹ * l * h ∈ L := by
  have hinj : Function.Injective (MulAut.conj h).toMonoidHom := (MulAut.conj h).injective
  obtain ⟨C, hC⟩ : ∃ C : Subgroup G, C = L.map (MulAut.conj h).toMonoidHom := ⟨_, rfl⟩
  have hle : C ≤ L := by
    intro y hy
    rw [hC] at hy
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hy
    exact hc x hx
  have heq : C = L := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [hC]
    exact (Subgroup.card_map_of_injective hinj).symm.le
  intro l hl
  have hlC : l ∈ C := by rw [heq]; exact hl
  rw [hC] at hlC
  obtain ⟨x, hx, hxl⟩ := Subgroup.mem_map.1 hlC
  have hx' : x = h⁻¹ * l * h := by
    rw [← hxl]
    show x = h⁻¹ * (h * x * h⁻¹) * h
    group
  rw [← hx']
  exact hx

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem cr23_normalizer_le_normalizer_map [Finite G] {Y : Subgroup G}
    (A : Subgroup Y) [hA : A.Characteristic] :
    Subgroup.normalizer (Y : Set G) ≤
      Subgroup.normalizer ((A.map Y.subtype : Subgroup G) : Set G) := by
  intro g hg
  set B : Subgroup G := A.map Y.subtype with hB
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have hfix := hA.fixed (Subgroup.normalizerMonoidHom Y ⟨g, hg⟩)
    have hmem : a ∈ Subgroup.comap (Subgroup.normalizerMonoidHom Y ⟨g, hg⟩).toMonoidHom A := by
      rw [hfix]
      exact ha
    refine ⟨_, hmem, ?_⟩
    change (((Subgroup.normalizerMonoidHom Y ⟨g, hg⟩) a : Y) : G) = g * a * g⁻¹
    rw [Subgroup.normalizerMonoidHom_apply_apply_coe]
  · exact le_of_eq (Subgroup.card_map_of_injective (f := (MulAut.conj g).toMonoidHom)
      (MulAut.conj g).injective).symm

end

section

open scoped Pointwise
variable {Γ : Type} [Group Γ] [Finite Γ]

end

section

open scoped commutatorElement
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

theorem finite_subgroup_of_finite : Finite (Subgroup W) :=
  Finite.of_injective (fun S : Subgroup W => (S : Set W)) SetLike.coe_injective

end

section

open scoped commutatorElement
variable {Q : Type u} [Group Q] [Finite Q]

theorem fpfThree_norm (α : MulAut Q) (hα : α ^ 3 = 1) (hfpf : ∀ x : Q, α x = x → x = 1)
    (x : Q) : x * α x * α (α x) = 1 := by
  have hFPF : MonoidHom.FixedPointFree (fun q : Q => α q) := fun q hq => hfpf q hq
  have hperiod : (fun q : Q => α q)^[3] = id := by
    ext q
    have hq := congrArg (fun g : MulAut Q => g q) hα
    simpa [pow_succ, Function.iterate_succ_apply] using hq
  have hnorm := MonoidHom.FixedPointFree.prod_pow_eq_one hFPF hperiod x
  simpa [Function.iterate_succ_apply, mul_assoc, Finset.prod_range_succ] using hnorm

end

section

open scoped commutatorElement
variable {Q : Type*} [Group Q]

set_option linter.unusedSectionVars false in
theorem finite_of_le' {A B : Subgroup Q} [Finite ↥B] (h : A ≤ B) : Finite ↥A :=
  Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

end

section

open scoped commutatorElement
variable {T : Type} [Group T] [Finite T]

end

section

variable {G : Type u} [Group G]

theorem characteristic_of_isCyclic [Finite G] [IsCyclic G] (H : Subgroup G) :
    H.Characteristic := by
  apply Subgroup.characteristic_iff_map_eq.mpr
  intro φ
  apply IsCyclic.subgroup_eq_iff_card_eq.mpr
  exact Nat.card_congr (H.equivMapOfInjective φ.toMonoidHom φ.injective).toEquiv.symm

end

section

variable {G : Type*} [Group G]

theorem closure_sub_of_mul [Finite G] {gens S : Set G} (h1 : (1 : G) ∈ S)
    (hcl : ∀ y ∈ S, ∀ g ∈ gens, y * g ∈ S) : ∀ y ∈ Subgroup.closure gens, y ∈ S := by
  intro y hy
  have hsub : (Subgroup.closure gens).toSubmonoid = Submonoid.closure gens :=
    Subgroup.closure_toSubmonoid_of_finite
  have hy' : y ∈ Submonoid.closure gens := by rw [← hsub]; exact hy
  exact Submonoid.closure_induction_right (motive := fun m _ => m ∈ S) h1
    (fun m _ g hg hm => hcl m hm g hg) hy'

theorem finite_of_le_of_finite {E H : Subgroup G} [Finite E] (h : H ≤ E) : Finite H :=
  Finite.of_injective (Set.inclusion (SetLike.coe_subset_coe.2 h))
    (Set.inclusion_injective _)

theorem map_eq_self_of_mapsTo [Finite G] {J : Subgroup G} {α : MulAut G}
    (h : ∀ j ∈ J, α j ∈ J) : J.map α.toMonoidHom = J :=
  Subgroup.eq_of_le_of_card_ge (by rintro _ ⟨j, hj, rfl⟩; exact h j hj)
    (by rw [Subgroup.card_map_of_injective α.injective])

end

section

variable {G : Type} [Group G] [Finite G]

set_option autoImplicit false in
set_option linter.unusedSectionVars false in
theorem closure_eq_of_mem' {A B : Set G} (h₁ : ∀ a ∈ A, a ∈ Subgroup.closure B)
    (h₂ : ∀ b ∈ B, b ∈ Subgroup.closure A) : Subgroup.closure A = Subgroup.closure B :=
  le_antisymm ((Subgroup.closure_le _).mpr h₁) ((Subgroup.closure_le _).mpr h₂)

set_option linter.unusedSectionVars false in
theorem conj_closure {U : Set G} {x : G} (h : ∀ s ∈ U, x * s * x⁻¹ ∈ Subgroup.closure U) :
    ∀ d ∈ Subgroup.closure U, x * d * x⁻¹ ∈ Subgroup.closure U := by
  intro d hd
  induction hd using Subgroup.closure_induction with
  | mem t ht => exact h t ht
  | one => simp
  | mul a b ha hb iha ihb =>
    have := (Subgroup.closure U).mul_mem iha ihb
    simpa [mul_assoc] using this
  | inv a ha iha =>
    have := (Subgroup.closure U).inv_mem iha
    simpa [mul_assoc] using this

set_option autoImplicit false in
set_option linter.unusedSectionVars false in
theorem mem_of_eq' {H : Subgroup G} {a b : G} (e : a = b) (h : b ∈ H) : a ∈ H := by
  rw [e]
  exact h

end

section

variable {W : Type*} [CommGroup W] [Finite W]

theorem iff_of_forall_mem' {H : Subgroup W} {g : MulAut W} (h : ∀ w ∈ H, g w ∈ H) :
    ∀ w : W, w ∈ H ↔ g w ∈ H := by
  intro w
  refine ⟨h w, fun hw => ?_⟩
  have hinj : Function.Injective (fun x : H => (⟨g x, h x x.2⟩ : H)) := fun a b hab =>
    Subtype.ext (g.injective (congrArg Subtype.val hab))
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hinj ⟨g w, hw⟩
  have hx' : g x = g w := congrArg Subtype.val hx
  rw [← g.injective hx']
  exact x.2

end

section

variable {W : Type} [CommGroup W]

theorem omSevenC_inv_mapsTo [Finite W] {K : Subgroup W} {g : MulAut W} (h : ∀ k ∈ K, g k ∈ K) :
    ∀ k ∈ K, g⁻¹ k ∈ K := by
  intro k hk
  have hinj : Function.Injective (fun a : K => (⟨g a, h a a.2⟩ : K)) := fun a b hab =>
    Subtype.ext (g.injective (congrArg Subtype.val hab))
  obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.1 hinj ⟨k, hk⟩
  have h1 : g (a : W) = k := congrArg Subtype.val ha
  have h2 : g⁻¹ k = a := by rw [← h1]; simp
  rw [h2]
  exact a.2

end

end

end CFSG

end

namespace CFSG.Quasithin.H13.L139
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.ABGTheoremB.TotallyInverted.DataConstruction.le_normalizer_of_mul_comm {P U : Subgroup G} (hPab : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a)
    (hUP : U ≤ P) : P ≤ Subgroup.normalizer (U : Set G) := by
  intro a ha
  apply mem_normalizer_of_forall
  intro u hu
  rw [hPab a ha u (hUP hu), mul_inv_cancel_right]
  exact hu

end CFSG.Quasithin.H13.L139

namespace CFSG.Quasithin.SzR1.MNU.Norm
variable {G : Type*} [Group G]

public theorem _root_.CFSG.kdc_mem_normalizer_zpowers {n g : G} (h : n * g = g * n) :
    g ∈ Subgroup.normalizer ((Subgroup.zpowers n : Subgroup G) : Set G) := by
  have hgcen : g ∈ Subgroup.centralizer ((Subgroup.zpowers n : Subgroup G) : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact (Commute.zpow_left (show Commute n g from h) k).eq
  exact Subgroup.centralizer_le_normalizer _ hgcen

end CFSG.Quasithin.SzR1.MNU.Norm

namespace CFSG.StandardType.GGHalfCtx

public theorem mem_normalizer_of_act {G : Type} [Group G] [Finite G] {Bs : Subgroup G}
    {A : Type} [Group A] {T : Subgroup A} {φ : A →* G} {L : Subgroup G}
    (hTle : T.map φ ≤ Bs) (hL : φ.range = L)
    (hact : ∀ b ∈ Bs, ∃ t ∈ T, ∀ l ∈ L, b * l * b⁻¹ = φ t * l * (φ t)⁻¹)
    {a : A} (ha : ∀ t ∈ T, a * t * a⁻¹ ∈ T) :
    φ a ∈ Subgroup.normalizer (Bs : Set G) := by
  refine CFSG.mem_normalizer_of_forall_conj_mem fun b hb => ?_
  obtain ⟨t, ht, htl⟩ := hact b hb
  have haL : φ a ∈ L := by rw [← hL]; exact ⟨a, rfl⟩
  have hcL : ((φ t)⁻¹ * b) * φ a * ((φ t)⁻¹ * b)⁻¹ = φ a := by
    calc ((φ t)⁻¹ * b) * φ a * ((φ t)⁻¹ * b)⁻¹
        = (φ t)⁻¹ * (b * φ a * b⁻¹) * φ t := by group
      _ = (φ t)⁻¹ * (φ t * φ a * (φ t)⁻¹) * φ t := by rw [htl (φ a) haL]
      _ = φ a := by group
  have hcinv : ((φ t)⁻¹ * b) * (φ a)⁻¹ = (φ a)⁻¹ * ((φ t)⁻¹ * b) := by
    have hc : (φ t)⁻¹ * b * φ a = φ a * ((φ t)⁻¹ * b) := by
      calc (φ t)⁻¹ * b * φ a
          = (φ t)⁻¹ * b * φ a * ((φ t)⁻¹ * b)⁻¹ * ((φ t)⁻¹ * b) := by group
        _ = φ a * ((φ t)⁻¹ * b) := by rw [hcL]
    calc ((φ t)⁻¹ * b) * (φ a)⁻¹
        = (φ a)⁻¹ * ((φ a) * ((φ t)⁻¹ * b)) * (φ a)⁻¹ := by group
      _ = (φ a)⁻¹ * (((φ t)⁻¹ * b) * φ a) * (φ a)⁻¹ := by rw [← hc]
      _ = (φ a)⁻¹ * ((φ t)⁻¹ * b) := by group
  have hmain : φ a * b * (φ a)⁻¹ = φ (a * t * a⁻¹ * t⁻¹) * b := by
    calc φ a * b * (φ a)⁻¹
        = φ a * φ t * ((φ t)⁻¹ * b) * (φ a)⁻¹ := by group
      _ = φ a * φ t * (φ a)⁻¹ * ((φ t)⁻¹ * b) := by
            calc φ a * φ t * ((φ t)⁻¹ * b) * (φ a)⁻¹
                = (φ a * φ t) * (((φ t)⁻¹ * b) * (φ a)⁻¹) := by group
              _ = (φ a * φ t) * ((φ a)⁻¹ * ((φ t)⁻¹ * b)) := by rw [hcinv]
              _ = φ a * φ t * (φ a)⁻¹ * ((φ t)⁻¹ * b) := by group
      _ = φ (a * t * a⁻¹) * ((φ t)⁻¹ * b) := by
            conv_lhs => rw [← map_inv, ← map_mul, ← map_mul]
      _ = φ (a * t * a⁻¹) * (φ t)⁻¹ * b := by group
      _ = φ (a * t * a⁻¹ * t⁻¹) * b := by
            conv_lhs => rw [← map_inv, ← map_mul]
  rw [hmain]
  exact Bs.mul_mem (hTle (Subgroup.mem_map.mpr
    ⟨a * t * a⁻¹ * t⁻¹, T.mul_mem (ha t ht) (T.inv_mem ht), rfl⟩)) hb

end CFSG.StandardType.GGHalfCtx

namespace CFSG.ABGTheoremB
open scoped Pointwise
universe u
variable {G : Type u} [Group G] [Finite G]

public theorem zjc_normalizer_le_normalizer_map {Y : Subgroup G} (A : Subgroup Y)
    [hA : A.Characteristic] :
    Subgroup.normalizer (Y : Set G) ≤
      Subgroup.normalizer ((A.map Y.subtype : Subgroup G) : Set G) := by
  intro g hg
  apply mem_normalizer_of_forall
  rintro _ ⟨a, ha, rfl⟩
  have hfix := hA.fixed (Subgroup.normalizerMonoidHom Y ⟨g, hg⟩)
  have hmem : a ∈ Subgroup.comap (Subgroup.normalizerMonoidHom Y ⟨g, hg⟩).toMonoidHom A := by
    rw [hfix]
    exact ha
  refine ⟨_, hmem, ?_⟩
  change (((Subgroup.normalizerMonoidHom Y ⟨g, hg⟩) a : Y) : G) = g * a * g⁻¹
  rw [Subgroup.normalizerMonoidHom_apply_apply_coe]

end CFSG.ABGTheoremB

namespace CFSG.ComponentClassification.HSFLit.KD46
open CFSG
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem mem_normalizer_iff_map {g : X} {E : Subgroup X} :
    g ∈ normalizer (E : Set X) ↔ E.map (MulAut.conj g).toMonoidHom = E := by
  constructor
  · intro hg
    apply le_antisymm
    · rintro _ ⟨e, he, rfl⟩
      exact (mem_normalizer_iff.mp hg e).mp he
    · intro e he
      refine ⟨g⁻¹ * e * g, ?_, by simp [mul_assoc]⟩
      have := (mem_normalizer_iff.mp (inv_mem hg) e).mp he
      simpa using this
  · intro h
    refine mem_normalizer_of_forall fun e he => ?_
    rw [← h]
    exact ⟨e, he, rfl⟩

end CFSG.ComponentClassification.HSFLit.KD46

namespace CFSG.ABGTheoremB
open scoped Pointwise commutatorElement
universe u
variable {G : Type u} [Group G]

public theorem normalizer_le_normalizer_of_characteristic [Finite G] {P Q : Subgroup G}
    (hQP : Q ≤ P) (hQ : (Q.subgroupOf P).Characteristic) :
    Subgroup.normalizer (P : Set G) ≤ Subgroup.normalizer (Q : Set G) := by
  have := zjc_normalizer_le_normalizer_map (Y := P) (Q.subgroupOf P)
  rwa [Subgroup.map_subgroupOf_eq_of_le hQP] at this

end CFSG.ABGTheoremB
