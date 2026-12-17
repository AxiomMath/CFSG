module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Rank
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Tactic.Group
public import Init.Core

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.QuotientGroup.Finite`

Lemmas about notions from `Mathlib.GroupTheory.QuotientGroup.Finite` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_inf_centralizer_mul_ncard {G : Type*} [Group G] [Finite G] (K : Subgroup G) (y : G) :
    Nat.card ↥(K ⊓ Subgroup.centralizer ({y} : Set G)) *
      {m | ∃ k ∈ K, m = k * y * k⁻¹}.ncard = Nat.card K := by
  let _ : MulAction ↥K G := MulAction.compHom G ((MulAut.conj : G →* MulAut G).comp K.subtype)
  have horb : MulAction.orbit ↥K y = {m | ∃ k ∈ K, m = k * y * k⁻¹} := by
    ext m
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, k.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  have hstab : MulAction.stabilizer ↥K y =
      (K ⊓ Subgroup.centralizer ({y} : Set G)).subgroupOf K := by
    ext k
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
      Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h
      refine ⟨k.2, ?_⟩
      have h' : (k : G) * y * (k : G)⁻¹ = y := h
      calc (k : G) * y = (k : G) * y * (k : G)⁻¹ * k := by group
        _ = y * k := by rw [h']
    · rintro ⟨-, h⟩
      show (k : G) * y * (k : G)⁻¹ = y
      rw [h]
      group
  have h1 := MulAction.index_stabilizer ↥K y
  have h2 := Subgroup.card_mul_index (MulAction.stabilizer ↥K y)
  rw [h1, horb, hstab, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv] at h2
  exact h2

open scoped Pointwise in
open Subgroup in
theorem card_inf_centralizer_mul_ncard_conj {G : Type} [Group G] (H : Subgroup G) (s : G) :
    Nat.card (H ⊓ centralizer ({s} : Set G) : Subgroup G) *
      ({y | ∃ h ∈ H, h * s * h⁻¹ = y} : Set G).ncard = Nat.card H := by
  let _ : MulAction H G := MulAction.compHom G
    ((ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom.comp H.subtype)
  have hsmul : ∀ (h : H) (x : G), h • x = (h : G) * x * (h : G)⁻¹ := fun h x => by
    show ConjAct.toConjAct (h : G) • x = _
    rw [ConjAct.smul_def]; simp
  have horb : MulAction.orbit H s = {y | ∃ h ∈ H, h * s * h⁻¹ = y} := by
    ext y
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h, h.2, (hsmul h s).symm⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, hsmul ⟨h, hh⟩ s⟩
  have hstab : Nat.card (MulAction.stabilizer H s) =
      Nat.card (H ⊓ centralizer ({s} : Set G) : Subgroup G) := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun h => ⟨(h.1 : G), h.1.2, ?_⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, ?_⟩
        left_inv := fun h => rfl
        right_inv := fun x => rfl }
    · have := h.2
      rw [MulAction.mem_stabilizer_iff, hsmul] at this
      refine mem_centralizer_singleton_iff.2 ?_
      calc (h.1 : G) * s = (h.1 : G) * s * (h.1 : G)⁻¹ * h.1 := by group
        _ = s * h.1 := by rw [this]
    · rw [MulAction.mem_stabilizer_iff, hsmul]
      have := mem_centralizer_singleton_iff.1 x.2.2
      show (x.1 : G) * s * (x.1 : G)⁻¹ = s
      rw [this]; group
  have h1 := MulAction.index_stabilizer H s
  have h2 := Subgroup.index_mul_card (H := MulAction.stabilizer H s)
  rw [h1, horb, hstab] at h2
  rw [mul_comm]
  exact h2

theorem card_quot_le_of_conj_mem {G : Type*} [Group G] (H : Subgroup G) (x : G) {T : Set G}
    (hT : T.Finite) (h : ∀ g ∈ H, g * x * g⁻¹ ∈ T) :
    Nat.card (↥H ⧸ (H ⊓ Subgroup.centralizer {x}).subgroupOf H) ≤ T.ncard := by
  set C := (H ⊓ Subgroup.centralizer {x}).subgroupOf H
  let f : ↥H ⧸ C → T := Quotient.lift (fun g : ↥H => (⟨(g : G) * x * (g : G)⁻¹, h g g.2⟩ : T))
    (fun a b hab => by
      have hab' := QuotientGroup.leftRel_apply.mp hab
      rw [Subgroup.mem_subgroupOf] at hab'
      have hc := Subgroup.mem_centralizer_singleton_iff.mp hab'.2
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hc ⊢
      calc (a : G) * x * (a : G)⁻¹ = a * ((a : G)⁻¹ * b * x) * (b : G)⁻¹ := by rw [hc]; group
        _ = b * x * (b : G)⁻¹ := by group)
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using QuotientGroup.induction_on with
    | H a =>
      induction q₂ using QuotientGroup.induction_on with
      | H b =>
        have h1 := congrArg Subtype.val hq
        change (a : G) * x * (a : G)⁻¹ = b * x * (b : G)⁻¹ at h1
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        refine ⟨H.mul_mem (H.inv_mem a.2) b.2, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        calc (a : G)⁻¹ * b * x = (a : G)⁻¹ * (b * x * (b : G)⁻¹) * b := by group
          _ = (a : G)⁻¹ * (a * x * (a : G)⁻¹) * b := by rw [h1]
          _ = x * ((a : G)⁻¹ * b) := by group
  have : Finite T := hT.to_subtype
  calc Nat.card (↥H ⧸ C) ≤ Nat.card T := Nat.card_le_card_of_injective f hf
    _ = T.ncard := Nat.card_coe_set_eq T

open Subgroup in
theorem ncard_conj_mul_card {G : Type*} [Group G] (K : Subgroup G) (g : G) :
    {y : G | ∃ k ∈ K, y = k * g * k⁻¹}.ncard * Nat.card ↥(centralizer ({g} : Set G) ⊓ K) =
      Nat.card K := by
  have horb : MulAction.orbit (K.map (MulAut.conj (G := G))) g =
      {y | ∃ k ∈ K, y = k * g * k⁻¹} := by
    ext y
    simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 ha
      exact ⟨k, hk, by simp [Subgroup.smul_def]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨MulAut.conj k, Subgroup.mem_map_of_mem _ hk⟩, by simp [Subgroup.smul_def]⟩
  have hidx : (centralizer ({g} : Set G)).relIndex K =
      (MulAction.stabilizer (K.map (MulAut.conj (G := G))) g).index := by
    rw [← MulAction.stabilizer_comap_conj_eq_centralizer_singleton, Subgroup.relIndex_comap,
      Subgroup.relIndex, MulAction.stabilizer_subgroupOf]
  rw [← horb, ← MulAction.index_stabilizer, ← hidx]
  exact Subgroup.relIndex_mul_card _ _

section

open Subgroup
variable {G : Type*} [Group G]

theorem ncard_isConj_mul_card_centralizer [Finite G] (z : G) :
    {y | IsConj z y}.ncard * Nat.card (centralizer ({z} : Set G)) = Nat.card G := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) z)
  rw [Nat.card_prod] at h
  have horb : MulAction.orbit (ConjAct G) z = {y | IsConj z y} := by
    ext y
    rw [ConjAct.mem_orbit_conjAct]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [horb, Nat.card_coe_set_eq, ← Subgroup.nat_card_centralizer_nat_card_stabilizer,
    Nat.card_congr ConjAct.ofConjAct.toEquiv] at h
  exact h

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem ncard_mul_mul_card_inf (A B : Subgroup G) :
    ((A : Set G) * (B : Set G)).ncard * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  have h1 := Subgroup.card_mul_eq_card_subgroup_mul_card_quotient B (A : Set G)
  have himg : Nat.card ↥((A : Set G).image ((↑) : G → G ⧸ B)) = B.relIndex A := by
    have horb : MulAction.orbit ↥A ((1 : G) : G ⧸ B) = (A : Set G).image ((↑) : G → G ⧸ B) := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨(a : G), a.2, by simp [Subgroup.smul_def]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, by simp [Subgroup.smul_def]⟩
    have hstab : MulAction.stabilizer ↥A ((1 : G) : G ⧸ B) = B.subgroupOf A := by
      ext a
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
      have : (a • ((1 : G) : G ⧸ B)) = ((a : G) : G ⧸ B) := by
        simp [Subgroup.smul_def]
      rw [this, QuotientGroup.eq]
      constructor
      · intro h
        simpa using B.inv_mem h
      · intro h
        simpa using B.inv_mem h
    have := MulAction.index_stabilizer ↥A ((1 : G) : G ⧸ B)
    rw [hstab] at this
    rw [← horb, Nat.card_coe_set_eq, ← this]
    rfl
  have h2 := Subgroup.relIndex_mul_card B A
  rw [inf_comm B A] at h2
  rw [← Nat.card_coe_set_eq, h1, himg]
  calc Nat.card ↥B * B.relIndex A * Nat.card ↥(A ⊓ B)
      = Nat.card ↥B * (B.relIndex A * Nat.card ↥(A ⊓ B)) := by ring
    _ = Nat.card ↥A * Nat.card ↥B := by rw [h2]; ring

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem ncard_uClass_mul_card (P : Subgroup G) [Finite P] (g : G) :
    {y | ∃ x ∈ P, x * g * x⁻¹ = y}.ncard * Nat.card (P ⊓ centralizer {g} : Subgroup G) =
      Nat.card P := by
  let _ : MulAction P G :=
    MulAction.compHom G ((ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom.comp P.subtype)
  have hsmul : ∀ (x : P) (y : G), x • y = (x : G) * y * (x : G)⁻¹ := fun x y =>
    ConjAct.toConjAct_smul (x : G) y
  have horb : MulAction.orbit P g = {y | ∃ x ∈ P, x * g * x⁻¹ = y} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, (hsmul x g).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, hsmul _ g⟩
  have hstab : MulAction.stabilizer P g = (centralizer {g}).subgroupOf P := by
    ext x
    rw [MulAction.mem_stabilizer_iff, hsmul, mem_subgroupOf, mem_centralizer_singleton_iff,
      commute_iff_eq, mul_inv_eq_iff_eq_mul]
  have h := (MulAction.stabilizer P g).index_mul_card
  rw [MulAction.index_stabilizer, horb, hstab, ← inf_subgroupOf_left,
    Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv] at h
  exact h

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem ncard_conj_mul_card_inf_centralizer (H : Subgroup G) (x : G) :
    {y | ∃ h ∈ H, h * x * h⁻¹ = y}.ncard * Nat.card (H ⊓ centralizer {x} : Subgroup G) =
      Nat.card H := by
  let _ : MulAction H G :=
    MulAction.compHom G ((ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom.comp H.subtype)
  have hsmul : ∀ (h : H) (y : G), h • y = (h : G) * y * (h : G)⁻¹ := fun h y =>
    ConjAct.toConjAct_smul (h : G) y
  have horb : MulAction.orbit H x = {y | ∃ h ∈ H, h * x * h⁻¹ = y} := by
    ext y
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h, h.2, (hsmul h x).symm⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, hsmul _ x⟩
  have hstab : MulAction.stabilizer H x = (centralizer {x}).subgroupOf H := by
    ext h
    rw [MulAction.mem_stabilizer_iff, hsmul, mem_subgroupOf, mem_centralizer_singleton_iff,
      mul_inv_eq_iff_eq_mul, commute_iff_eq]
  have h := (MulAction.stabilizer H x).index_mul_card
  rw [MulAction.index_stabilizer, horb, hstab, ← inf_subgroupOf_left,
    Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv] at h
  exact h

end

section

variable {G : Type*} [Group G]

theorem card_ge_of_conj_orbit [Finite G] (K : Subgroup G) (s : G) (I : Set ℕ) (m : ℕ) (g z : ℕ → G)
    (hg : ∀ i ∈ I, ∃ c ∈ K, g i = c * s * c⁻¹)
    (hginj : ∀ i ∈ I, ∀ j ∈ I, g i = g j → i = j)
    (hz : ∀ j < m, z j ∈ K ⊓ Subgroup.centralizer ({s} : Set G))
    (hzinj : ∀ i < m, ∀ j < m, z i = z j → i = j) :
    I.ncard * m ≤ Nat.card ↥K := by
  classical
  choose! c hcK hcg using hg
  let Φ : ℕ × ℕ → G := fun p => c p.1 * z p.2
  have hzK : ∀ j < m, z j ∈ K := fun j hj => (Subgroup.mem_inf.1 (hz j hj)).1
  have hzs : ∀ j < m, z j * s = s * z j := fun j hj =>
    Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 (hz j hj)).2
  have hmaps : ∀ p ∈ I ×ˢ Set.Iio m, Φ p ∈ (K : Set G) := by
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    exact K.mul_mem (hcK i hi) (hzK j hj)
  have hinj : Set.InjOn Φ (I ×ˢ Set.Iio m) := by
    rintro ⟨i, j⟩ ⟨hi, hj⟩ ⟨i', j'⟩ ⟨hi', hj'⟩ e
    have e1 : c i * z j = c i' * z j' := e
    have hconj : ∀ (a b : ℕ), a ∈ I → b < m → (c a * z b) * s * (c a * z b)⁻¹ = g a := by
      intro a b ha hb
      calc (c a * z b) * s * (c a * z b)⁻¹ = c a * (z b * s * (z b)⁻¹) * (c a)⁻¹ := by group
        _ = c a * s * (c a)⁻¹ := by rw [hzs b hb]; group
        _ = g a := (hcg a ha).symm
    have hgg : g i = g i' := by
      rw [← hconj i j hi hj, ← hconj i' j' hi' hj', e1]
    have hii : i = i' := hginj i hi i' hi' hgg
    subst hii
    have : z j = z j' := mul_left_cancel e1
    have hjj : j = j' := hzinj j hj j' hj' this
    rw [hjj]
  have hle := Set.ncard_le_ncard_of_injOn Φ hmaps hinj (Set.toFinite _)
  rw [Set.ncard_prod, Set.ncard_Iio_nat] at hle
  have e : Nat.card ↥K = (K : Set G).ncard := Nat.card_coe_set_eq (K : Set G)
  rw [e]
  exact hle

end

section

open scoped commutatorElement IsMulCommutative Pointwise in
theorem card_smul_subgroup {W : Type*} [CommGroup W] (σ : MulAut W) (X : Subgroup W) :
    Nat.card ↥(σ • X) = Nat.card ↥X := by
  rw [Subgroup.pointwise_smul_def]
  exact Subgroup.card_map_of_injective σ.injective

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_conj (g : G) (Y : Subgroup G) : Nat.card ↥(MulAut.conj g • Y) = Nat.card Y :=
  (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) Y).toEquiv).symm

end

end

end CFSG
