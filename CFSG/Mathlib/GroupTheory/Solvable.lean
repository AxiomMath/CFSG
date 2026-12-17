module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.GroupTheory.DerivedCentralQuotient
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Solvable`

Lemmas about notions from `Mathlib.GroupTheory.Solvable` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem altPerfect_le_of_le_sup {H : Type*} [Group H] {N C P : Subgroup H} [N.Normal]
    (hC : Group.IsSolvable ↥C) (hP : ⁅P, P⁆ = P) (hPNC : P ≤ N ⊔ C) : P ≤ N := by
  set π := QuotientGroup.mk' N with hπ
  have h1 : ⁅P.map π, P.map π⁆ = P.map π := by
    rw [← Subgroup.map_commutator, hP]
  have hN : N.map π = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨n, hn, rfl⟩
    exact (QuotientGroup.eq_one_iff n).2 hn
  have h2 : P.map π ≤ C.map π := by
    have := Subgroup.map_mono (f := π) hPNC
    rwa [Subgroup.map_sup, hN, bot_sup_eq] at this
  have := hC
  have hCs : Group.IsSolvable ↥(C.map π) :=
    Group.isSolvable_of_surjective (f := π.subgroupMap C) (MonoidHom.subgroupMap_surjective π C)
  have hPs : Group.IsSolvable ↥(P.map π) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h2)
  have : Group.IsPerfect ↥(P.map π) := Subgroup.isPerfect_iff.2 h1
  have h3 : P.map π = ⊥ := by
    by_contra hne
    have : Nontrivial ↥(P.map π) := (Subgroup.nontrivial_iff_ne_bot _).2 hne
    exact Group.IsPerfect.not_isSolvable ↥(P.map π) hPs
  intro g hg
  have : π g ∈ P.map π := ⟨g, hg, rfl⟩
  rw [h3, Subgroup.mem_bot] at this
  exact (QuotientGroup.eq_one_iff g).1 this

theorem center_eq_bot_of_commutator_eq_top {G : Type*} [Group G] [IsSimpleGroup G]
    (hperf : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) : Subgroup.center G = ⊥ := by
  rcases (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)) with h | h
  · exact h
  · exfalso
    have hc : ∀ a b : G, a * b = b * a := fun a b =>
      (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top a) b).symm
    have hcomm : (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) = ⊥ := by
      rw [eq_bot_iff, Subgroup.commutator_le]
      intro a _ b _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact hc a b
    rw [hperf] at hcomm
    exact (IsSimpleGroup.toNontrivial (G := G)).exists_pair_ne.elim fun a ⟨b, hab⟩ => hab (by
      have : a ∈ (⊥ : Subgroup G) := hcomm ▸ Subgroup.mem_top a
      have h2 : b ∈ (⊥ : Subgroup G) := hcomm ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at this h2
      rw [this, h2])

theorem center_eq_bot_of_not_solvable {K : Type*} [Group K] [IsSimpleGroup K] (hns : ¬ Group.IsSolvable K) :
    Subgroup.center K = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center K) with h | h
  · exact h
  · refine absurd (IsSimpleGroup.comm_iff_isSolvable.mp fun a b => ?_) hns
    exact (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top a) b).symm

theorem center_eq_bot_of_simple_perfect_d4cls {G : Type*} [Group G] [IsSimpleGroup G]
    (hp : commutator G = ⊤) : Subgroup.center G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
  · exact h
  · exfalso
    have hc : commutator G = ⊥ := by
      rw [_root_.commutator_def, eq_bot_iff, Subgroup.commutator_le]
      intro a _ b _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
      exact Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b) a
    rw [hp] at hc
    exact (top_ne_bot (α := Subgroup G)) hc

theorem comm_sup_right_eq_bot {H : Type*} [Group H] {A B₁ B₂ : Subgroup H}
    (h1 : ⁅A, B₁⁆ = ⊥) (h2 : ⁅A, B₂⁆ = ⊥) : ⁅A, B₁ ⊔ B₂⁆ = ⊥ := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at h1 h2 ⊢
  intro a ha
  have hB1 : B₁ ≤ Subgroup.centralizer ({a} : Set H) := fun b hb =>
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp (h1 ha) b hb)
  have hB2 : B₂ ≤ Subgroup.centralizer ({a} : Set H) := fun b hb =>
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp (h2 ha) b hb)
  have hsup := sup_le hB1 hB2
  rw [Subgroup.mem_centralizer_iff]
  intro b hb
  exact Subgroup.mem_centralizer_singleton_iff.mp (hsup hb)

open scoped commutatorElement in
open Subgroup in
theorem commutator_eq_of_simple {X : Type*} [Group X] {C : Subgroup X} [IsSimpleGroup C]
    (hne : ∃ a b : C, a * b ≠ b * a) : ⁅C, C⁆ = C := by
  have h1 : commutator ↥C = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator ↥C) with h | h
    · obtain ⟨a, b, hab⟩ := hne
      have hm : ⁅a, b⁆ ∈ commutator ↥C := by
        rw [_root_.commutator_def]
        exact commutator_mem_commutator (mem_top a) (mem_top b)
      rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hm
      exact absurd hm hab
    · exact h
  have h2 := map_commutator (⊤ : Subgroup ↥C) ⊤ C.subtype
  rw [← _root_.commutator_def, h1, ← MonoidHom.range_eq_map, range_subtype] at h2
  exact h2.symm

open scoped IsMulCommutative commutatorElement in
open Subgroup in
theorem commutator_eq_or_eq_bot_of_simple {Ω : Type*} [Group Ω] {K A : Subgroup Ω}
    (hK : IsSimpleGroup ↥K) (hA : A ≤ normalizer (K : Set Ω)) : ⁅K, A⁆ = K ∨ ⁅K, A⁆ = ⊥ := by
  have hle : ⁅K, A⁆ ≤ K := le_normalizer_iff_commutator_le_left.mp hA
  have hN : ((⁅K, A⁆ : Subgroup Ω).subgroupOf K).Normal :=
    (normal_subgroupOf_iff_le_normalizer hle).mpr (normalizer_commutator_ge_left K A)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((⁅K, A⁆ : Subgroup Ω).subgroupOf K) with h | h
  · right
    rw [eq_bot_iff_forall]
    intro x hx
    have h1 : (⟨x, hle hx⟩ : K) ∈ (⁅K, A⁆ : Subgroup Ω).subgroupOf K := hx
    rw [h, mem_bot] at h1
    exact congrArg Subtype.val h1
  · left
    refine le_antisymm hle fun k hk => ?_
    have : (⟨k, hk⟩ : ↥K) ∈ (⁅K, A⁆ : Subgroup Ω).subgroupOf K := by
      rw [h]
      trivial
    exact this

open scoped commutatorElement in
theorem commutator_eq_self_of_simple {T : Type*} [Group T] {E : Subgroup T} (hE : IsSimpleGroup ↥E)
    (hna : ∃ x y : ↥E, x * y ≠ y * x) : ⁅E, E⁆ = E := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator ↥E) with h | h
  · exfalso
    obtain ⟨x, y, hxy⟩ := hna
    apply hxy
    have hc : ⁅x, y⁆ ∈ commutator ↥E :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
    exact hc
  · rw [← Subgroup.map_subtype_commutator, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

open Subgroup in
theorem commutator_eq_top_of_center_eq_bot {G : Type*} [Group G] [IsSimpleGroup G]
    (h : center G = ⊥) : commutator G = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with hc | hc
  · rw [commutator_eq_bot_iff_center_eq_top, h] at hc
    exact absurd hc bot_ne_top
  · exact hc

theorem commutator_eq_top_of_nonabelian {G : Type} [Group G] [IsSimpleGroup G]
    (hnab : ∃ a b : G, a * b ≠ b * a) : commutator G = ⊤ := by
  rcases (Subgroup.commutator_normal (⊤ : Subgroup G) (⊤ : Subgroup G)).eq_bot_or_eq_top with h | h
  · obtain ⟨a, b, hab⟩ := hnab
    exact (hab ((isMulCommutative_iff.mp ((commutator_eq_bot_iff G).mp h)) a b)).elim
  · exact h

theorem commutator_eq_top_of_simple {G : Type*} [Group G] [IsSimpleGroup G]
    (h : ∃ x y : G, x * y ≠ y * x) : commutator G = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with hb | ht
  · exfalso
    obtain ⟨x, y, hxy⟩ := h
    have hc : IsMulCommutative G := (commutator_eq_bot_iff G).1 hb
    exact hxy (hc.is_comm.comm x y)
  · exact ht

open scoped commutatorElement in
open Subgroup in
theorem commutator_self_eq_of_simple {G : Type*} [Group G] {S : Subgroup G}
    (hS : IsSimpleGroup S) {x y : G} (hx : x ∈ S) (hy : y ∈ S) (hxy : x * y ≠ y * x) :
    ⁅S, S⁆ = S := by
  have htop : ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆) with
      h | h
    · exfalso
      have hmem : ⁅(⟨x, hx⟩ : S), (⟨y, hy⟩ : S)⁆ ∈ ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ :=
        Subgroup.commutator_mem_commutator (mem_top _) (mem_top _)
      rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
      exact hxy (congrArg Subtype.val hmem)
    · exact h
  have e := congrArg (Subgroup.map S.subtype) htop
  rwa [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at e

theorem commutator_self_of_simple {Γ : Type} [Group Γ] {K : Subgroup Γ} (hKs : IsSimpleGroup ↥K)
    (hKnc : ¬ IsMulCommutative ↥K) : ⁅K, K⁆ = K := by
  have h1 : ⁅(⊤ : Subgroup ↥K), (⊤ : Subgroup ↥K)⁆ = ⊤ := by
    rcases hKs.eq_bot_or_eq_top_of_normal ⁅(⊤ : Subgroup ↥K), (⊤ : Subgroup ↥K)⁆ with h0 | h1
    · exfalso
      apply hKnc
      refine ⟨⟨fun a b => ?_⟩⟩
      have hle : (⊤ : Subgroup ↥K) ≤ Subgroup.centralizer ((⊤ : Subgroup ↥K) : Set ↥K) :=
        Subgroup.commutator_eq_bot_iff_le_centralizer.mp h0
      exact (Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top a)) b
        (Subgroup.mem_top b)).symm
    · exact h1
  have := congrArg (Subgroup.map K.subtype) h1
  rwa [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype] at this

open scoped commutatorElement in
open Subgroup in
theorem commutator_sup_center_le {G : Type*} [Group G] (X : Subgroup G) :
    ⁅X ⊔ center G, X ⊔ center G⁆ ≤ X := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨a, ha, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  obtain ⟨b, hb, d, hd, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
  have hc' := Subgroup.mem_center_iff.mp hc
  have hd' := Subgroup.mem_center_iff.mp hd
  have e : ⁅a * c, b * d⁆ = ⁅a, b⁆ := by
    rw [commutatorElement_def, commutatorElement_def]
    calc a * c * (b * d) * (a * c)⁻¹ * (b * d)⁻¹
        = a * (c * b) * d * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ := by group
      _ = a * (b * c) * d * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ := by rw [hc' b]
      _ = a * b * (c * (d * c⁻¹)) * a⁻¹ * d⁻¹ * b⁻¹ := by group
      _ = a * b * (c * (c⁻¹ * d)) * a⁻¹ * d⁻¹ * b⁻¹ := by
          rw [(Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hc) d).symm]
      _ = a * b * (d * a⁻¹) * d⁻¹ * b⁻¹ := by group
      _ = a * b * (a⁻¹ * d) * d⁻¹ * b⁻¹ := by rw [hd' a⁻¹]
      _ = a * b * a⁻¹ * b⁻¹ := by group
  rw [e, commutatorElement_def]
  exact X.mul_mem (X.mul_mem (X.mul_mem ha hb) (X.inv_mem ha)) (X.inv_mem hb)

theorem commutator_sup_eq_of_perfect {M : Type*} [Group M] {A B : Subgroup M} (hA : ⁅A, A⁆ = A)
    (hB : ⁅B, B⁆ = B) : ⁅A ⊔ B, A ⊔ B⁆ = A ⊔ B :=
  le_antisymm (Subgroup.commutator_le_self _) (sup_le
    (hA.symm.le.trans (Subgroup.commutator_mono le_sup_left le_sup_left))
    (hB.symm.le.trans (Subgroup.commutator_mono le_sup_right le_sup_right)))

open scoped commutatorElement in
theorem commutator_sup_le_of {Γ : Type*} [Group Γ] {A B Y N : Subgroup Γ}
    (hAN : A ≤ Subgroup.normalizer (N : Set Γ)) (hBN : B ≤ Subgroup.normalizer (N : Set Γ))
    (hA : ⁅A, Y⁆ ≤ N) (hB : ⁅B, Y⁆ ≤ N) : ⁅A ⊔ B, Y⁆ ≤ N := by
  let S : Subgroup Γ :=
    { carrier := {y | y ∈ Subgroup.normalizer (N : Set Γ) ∧ ∀ x ∈ Y, ⁅y, x⁆ ∈ N}
      one_mem' := ⟨one_mem _, fun x _ => by simp⟩
      mul_mem' := by
        rintro y₁ y₂ ⟨hy₁, h₁⟩ ⟨hy₂, h₂⟩
        refine ⟨mul_mem hy₁ hy₂, fun x hx => ?_⟩
        have e : ⁅y₁ * y₂, x⁆ = y₁ * ⁅y₂, x⁆ * y₁⁻¹ * ⁅y₁, x⁆ := by
          simp only [commutatorElement_def]; group
        rw [e]
        exact mul_mem ((Subgroup.mem_normalizer_iff.mp hy₁ _).mp (h₂ x hx)) (h₁ x hx)
      inv_mem' := by
        rintro y ⟨hy, h⟩
        refine ⟨inv_mem hy, fun x hx => ?_⟩
        have e : ⁅y⁻¹, x⁆ = y⁻¹ * ⁅y, x⁆⁻¹ * y := by
          simp only [commutatorElement_def]; group
        rw [e]
        have hy' : y⁻¹ ∈ Subgroup.normalizer (N : Set Γ) := inv_mem hy
        have := (Subgroup.mem_normalizer_iff.mp hy' _).mp (inv_mem (h x hx))
        simpa [mul_assoc] using this }
  have hAS : A ≤ S := fun y hy =>
    ⟨hAN hy, fun x hx => hA (Subgroup.commutator_mem_commutator hy hx)⟩
  have hBS : B ≤ S := fun y hy =>
    ⟨hBN hy, fun x hx => hB (Subgroup.commutator_mem_commutator hy hx)⟩
  rw [Subgroup.commutator_le]
  intro y hy x hx
  exact (sup_le hAS hBS hy).2 x hx

open scoped commutatorElement in
theorem commutator_sup_le_of_normalizes {G : Type*} [Group G] (H D : Subgroup G)
    (hHc : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) (hHD : H ≤ Subgroup.normalizer (D : Set G)) :
    ⁅H ⊔ D, H ⊔ D⁆ ≤ D := by
  have hMN : H ⊔ D ≤ Subgroup.normalizer (D : Set G) := sup_le hHD Subgroup.le_normalizer
  have hnorm : ∀ m ∈ H ⊔ D, ∀ d ∈ D, m * d * m⁻¹ ∈ D := fun m hm d hd =>
    (Subgroup.mem_normalizer_iff.1 (hMN hm) d).1 hd
  have hnorm' : ∀ m ∈ H ⊔ D, ∀ d ∈ D, m⁻¹ * d * m ∈ D := fun m hm d hd => by
    simpa using hnorm m⁻¹ (Subgroup.inv_mem _ hm) d hd
  have step1 : ∀ a ∈ H, ∀ b ∈ H ⊔ D, ⁅a, b⁆ ∈ D := by
    intro a ha b hb
    have hb' := hb
    rw [Subgroup.sup_eq_closure] at hb'
    induction hb' using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · rw [commutatorElement_def, hHc a ha x hx]
        simp
      · exact D.mul_mem (hnorm a ((le_sup_left : H ≤ H ⊔ D) ha) x hx) (D.inv_mem hx)
    | one => simp [commutatorElement_def]
    | mul x y hx hy ihx ihy =>
      have hxM : x ∈ H ⊔ D := by rwa [Subgroup.sup_eq_closure]
      have hyM : y ∈ H ⊔ D := by rwa [Subgroup.sup_eq_closure]
      have e : ⁅a, x * y⁆ = ⁅a, x⁆ * (x * ⁅a, y⁆ * x⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [e]
      exact D.mul_mem (ihx hxM) (hnorm x hxM _ (ihy hyM))
    | inv x hx ihx =>
      have hxM : x ∈ H ⊔ D := by rwa [Subgroup.sup_eq_closure]
      have e : ⁅a, x⁻¹⁆ = x⁻¹ * ⁅a, x⁆⁻¹ * x := by
        simp only [commutatorElement_def]; group
      rw [e]
      exact hnorm' x hxM _ (D.inv_mem (ihx hxM))
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have ha' := ha
  rw [Subgroup.sup_eq_closure] at ha'
  induction ha' using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact step1 x hx b hb
    · have : ⁅x, b⁆ = x * (b * x⁻¹ * b⁻¹) := by simp only [commutatorElement_def]; group
      rw [this]
      exact D.mul_mem hx (hnorm b hb _ (D.inv_mem hx))
  | one => simp [commutatorElement_def]
  | mul x y hx hy ihx ihy =>
    have hxM : x ∈ H ⊔ D := by rwa [Subgroup.sup_eq_closure]
    have hyM : y ∈ H ⊔ D := by rwa [Subgroup.sup_eq_closure]
    have e : ⁅x * y, b⁆ = x * ⁅y, b⁆ * x⁻¹ * ⁅x, b⁆ := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact D.mul_mem (hnorm x hxM _ (ihy hyM)) (ihx hxM)
  | inv x hx ihx =>
    have hxM : x ∈ H ⊔ D := by rwa [Subgroup.sup_eq_closure]
    have e : ⁅x⁻¹, b⁆ = x⁻¹ * ⁅x, b⁆⁻¹ * x := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact hnorm' x hxM _ (D.inv_mem (ihx hxM))

theorem commutator_sup_sup_eq_bot {H : Type*} [Group H] {A B C D : Subgroup H}
    (h1 : ⁅A, C⁆ = ⊥) (h2 : ⁅A, D⁆ = ⊥) (h3 : ⁅B, C⁆ = ⊥) (h4 : ⁅B, D⁆ = ⊥) :
    ⁅A ⊔ B, C ⊔ D⁆ = ⊥ := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  refine sup_le ?_ ?_
  · rw [Subgroup.le_centralizer_iff]
    exact sup_le (Subgroup.le_centralizer_iff.1 (Subgroup.commutator_eq_bot_iff_le_centralizer.1 h1))
      (Subgroup.le_centralizer_iff.1 (Subgroup.commutator_eq_bot_iff_le_centralizer.1 h2))
  · rw [Subgroup.le_centralizer_iff]
    exact sup_le (Subgroup.le_centralizer_iff.1 (Subgroup.commutator_eq_bot_iff_le_centralizer.1 h3))
      (Subgroup.le_centralizer_iff.1 (Subgroup.commutator_eq_bot_iff_le_centralizer.1 h4))

theorem commutator_top_eq_top_of_simple {G : Type*} [Group G] (hG : IsSimpleGroup G)
    (hnab : ∃ a b : G, a * b ≠ b * a) : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ := by
  have hn : (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆).Normal := inferInstance
  rcases @IsSimpleGroup.eq_bot_or_eq_top_of_normal G _ hG _ hn with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hnab
    apply hab
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot] at hmem
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = b * a := by rw [hmem, one_mul]
  · exact h

open scoped MatrixGroups commutatorElement in
open Subgroup in
theorem commutator_top_of_simple {S : Type} [Group S] (hS : IsSimpleGroup S)
    (hnab : ∃ a b : S, a * b ≠ b * a) : ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ = ⊤ := by
  have := hS
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆) with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hnab
    apply hab
    have hm : ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hm
    exact hm
  · exact h

theorem derivedSeries_add_le {G : Type*} [Group G] {N : Subgroup G} {d : ℕ}
    (h : Subgroup.derivedSeries G d ≤ N) (n : ℕ) :
    Subgroup.derivedSeries G (d + n) ≤ (Subgroup.derivedSeries N n).map N.subtype := by
  induction n with
  | zero => rwa [add_zero, Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  | succ n ih =>
    rw [← add_assoc, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

theorem eq_bot_of_commutator_eq {Q : Type*} [Group Q] [Group.IsSolvable Q] {X : Subgroup Q}
    (h : ⁅X, X⁆ = X) : X = ⊥ := by
  have key : ∀ n, X ≤ Subgroup.derivedSeries Q n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ, ← h]
      exact Subgroup.commutator_mono ih ih
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := Q)
  exact le_bot_iff.1 (hn ▸ key n)

lemma eq_bot_of_perfect {K : Type*} [Group K] [Group.IsSolvable K] (H : Subgroup K)
    (h : ⁅H, H⁆ = H) : H = ⊥ := by
  by_contra hne
  have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hne
  rw [h] at hlt
  exact lt_irrefl _ hlt

theorem eq_bot_of_perfect_of_isSolvable {Z : Type*} [Group Z] {M : Subgroup Z} (hperf : ⁅M, M⁆ = M)
    [Group.IsSolvable M] : M = ⊥ := by
  have : Group.IsPerfect M := Subgroup.isPerfect_iff.2 hperf
  by_contra h
  have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).2 h
  exact Group.IsPerfect.not_isSolvable M ‹_›

theorem eq_bot_of_solvable_normal_of_simple {G : Type*} [Group G] [IsSimpleGroup G]
    (hG : ∃ a b : G, a * b ≠ b * a) (R : Subgroup G) [R.Normal] (hR : Group.IsSolvable R) :
    R = ⊥ := by
  rcases (inferInstance : R.Normal).eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    rw [h] at hR
    have : Group.IsSolvable G := Group.isSolvable_of_surjective
      (f := (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom) (MulEquiv.surjective _)
    obtain ⟨a, b, hab⟩ := hG
    exact hab (IsSimpleGroup.comm_iff_isSolvable.mpr this a b)

open scoped commutatorElement in
theorem eq_top_of_not_le_center {G : Type*} [Group G] (hG1 : commutator G = ⊤)
    (hG2 : IsSimpleGroup (G ⧸ Subgroup.center G)) (N : Subgroup G) [N.Normal]
    (hN : ¬ N ≤ Subgroup.center G) : N = ⊤ := by
  let π : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
  have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective (Subgroup.center G)
  have hNmap : (N.map π).Normal := Subgroup.Normal.map inferInstance π hπsurj
  have hmap : N.map π = ⊤ := by
    rcases hG2.eq_bot_or_eq_top_of_normal (N.map π) with h | h
    · exfalso
      apply hN
      intro n hn
      have hmem : π n ∈ N.map π := Subgroup.mem_map_of_mem π hn
      rw [h, Subgroup.mem_bot] at hmem
      have h1 : (n : G ⧸ Subgroup.center G) = 1 := hmem
      exact (QuotientGroup.eq_one_iff n).mp h1
    · exact h
  have hdec : ∀ g : G, ∃ n ∈ N, ∃ z ∈ Subgroup.center G, g = n * z := by
    intro g
    have hg : π g ∈ N.map π := by
      rw [hmap]
      exact Subgroup.mem_top _
    obtain ⟨n, hn, hπn⟩ := Subgroup.mem_map.mp hg
    have hπn' : (n : G ⧸ Subgroup.center G) = (g : G ⧸ Subgroup.center G) := hπn
    have hz : n⁻¹ * g ∈ Subgroup.center G := QuotientGroup.eq.mp hπn'
    exact ⟨n, hn, n⁻¹ * g, hz, (mul_inv_cancel_left n g).symm⟩
  have hnh : ∀ n : G, n ∈ N → ∀ h : G, ⁅n, h⁆ ∈ N := by
    intro n hn h
    have hconj : h * n⁻¹ * h⁻¹ ∈ N :=
      Subgroup.Normal.conj_mem (H := N) n⁻¹ (N.inv_mem hn) h
    have h2 : ⁅n, h⁆ = n * (h * n⁻¹ * h⁻¹) := by
      rw [commutatorElement_def]
      group
    rw [h2]
    exact N.mul_mem hn hconj
  have hcen : ∀ n h z : G, z ∈ Subgroup.center G → ⁅n * z, h⁆ = ⁅n, h⁆ := by
    intro n h z hz
    have hc : h * z = z * h := Subgroup.mem_center_iff.mp hz h
    rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
    calc n * z * h * (z⁻¹ * n⁻¹) * h⁻¹ = n * (z * h * z⁻¹) * n⁻¹ * h⁻¹ := by group
      _ = n * (h * z * z⁻¹) * n⁻¹ * h⁻¹ := by rw [← hc]
      _ = n * h * n⁻¹ * h⁻¹ := by group
  have hcomm : commutator G ≤ N := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro g _ h _
    obtain ⟨n, hn, z, hz, rfl⟩ := hdec g
    rw [hcen n h z hz]
    exact hnh n hn h
  rw [hG1] at hcomm
  exact top_le_iff.mp hcomm

theorem eq_top_of_sup_center {Q : Type*} [Group Q] (hperf : commutator Q = ⊤)
    {N : Subgroup Q} (h : N ⊔ Subgroup.center Q = ⊤) : N = ⊤ := by
  have hN : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hg : g ∈ N ⊔ Subgroup.center Q := h ▸ Subgroup.mem_top g
    obtain ⟨a, ha, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    have hcc := Subgroup.mem_center_iff.mp hc
    have : a * c * n * (a * c)⁻¹ = a * n * a⁻¹ := by
      rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc c n, ← hcc n]
      group
    rw [this]
    exact N.mul_mem (N.mul_mem ha hn) (N.inv_mem ha)
  have hder : commutator Q ≤ N :=
    Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top (N := N)
      (H := Subgroup.center Q) h
  rw [hperf] at hder
  exact top_unique hder

theorem exists_abelian_normal {X : Type*} [Group X] [Finite X] [Nontrivial X]
    (hs : Group.IsSolvable X) :
    ∃ Z : Subgroup X, Z.Normal ∧ Z ≠ ⊥ ∧ ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a := by
  classical
  have hex : ∃ n : ℕ, Subgroup.derivedSeries X n = ⊥ := hs.solvable
  let m := Nat.find hex
  have hm : Subgroup.derivedSeries X m = ⊥ := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Subgroup.derivedSeries_zero] at hm
    exact (top_ne_bot (α := Subgroup X)) hm
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hne : Subgroup.derivedSeries X j ≠ ⊥ := Nat.find_min hex (by omega)
  refine ⟨Subgroup.derivedSeries X j, inferInstance, hne, fun a ha b hb => ?_⟩
  have hc := Subgroup.commutator_mem_commutator ha hb
  rw [← Subgroup.derivedSeries_succ, ← hj, hm] at hc
  have h1 : a * b * a⁻¹ * b⁻¹ = 1 := Subgroup.mem_bot.1 hc
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = b * a := by rw [h1, one_mul]

theorem exists_derivedSeries_succ_eq (G : Type*) [Group G] [Finite G] :
    ∃ n, Subgroup.derivedSeries G (n + 1) = Subgroup.derivedSeries G n := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G))
      (SetLike.coe_injective : Function.Injective (fun H : Subgroup G => (H : Set G)))
  obtain ⟨k, hk⟩ := WellFoundedLT.antitone_chain_condition (Subgroup.derivedSeries_antitone (G := G))
  exact ⟨k, (hk (k + 1) (Nat.le_succ k)).symm⟩

theorem exists_ne_comm {H : Type*} [Group H] [IsSimpleGroup H]
    (h : commutator H = ⊤) : ∃ a b : H, a * b ≠ b * a := by
  have : Group.IsPerfect H := ⟨h⟩
  by_contra hc
  apply Group.IsPerfect.not_isMulCommutative H
  refine IsMulCommutative.of_comm fun a b => ?_
  by_contra hab
  exact hc ⟨a, b, hab⟩

theorem exists_perfect_lift {A B : Type*} [Group A] [Group B] [Finite A] (f : A →* B)
    {P : Subgroup B} (hP : ⁅P, P⁆ = P) (hf : P ≤ f.range) :
    ∃ Q : Subgroup A, ⁅Q, Q⁆ = Q ∧ Q.map f = P := by
  classical
  obtain ⟨Q, hQ, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Subgroup A))
    {Q : Subgroup A | Q.map f = P} ⟨P.comap f, Subgroup.map_comap_eq_self hf⟩
  refine ⟨Q, ?_, hQ⟩
  have hle : ⁅Q, Q⁆ ≤ Q := Subgroup.commutator_le.mpr fun a ha b hb => by
    rw [commutatorElement_def]
    exact Q.mul_mem (Q.mul_mem (Q.mul_mem ha hb) (Q.inv_mem ha)) (Q.inv_mem hb)
  by_contra hne
  have hlt : ⁅Q, Q⁆ < Q := lt_of_le_of_ne hle hne
  refine hmin ⁅Q, Q⁆ ?_ hlt
  show (⁅Q, Q⁆).map f = P
  rw [Subgroup.map_commutator]
  show ⁅Q.map f, Q.map f⁆ = P
  rw [hQ, hP]

theorem exists_perfect_map_eq' {H G : Type*} [Group H] [Finite H] [Group G] (β : H →* G)
    {S : Subgroup G} (hS : S ≤ β.range) (hperf : ⁅S, S⁆ = S) :
    ∃ W : Subgroup H, ⁅W, W⁆ = W ∧ W.map β = S := by
  have hne : ∃ W : Subgroup H, W.map β = S :=
    ⟨S.comap β, by rw [Subgroup.map_comap_eq, inf_eq_right.2 hS]⟩
  obtain ⟨W, hW, hmin⟩ := (wellFounded_lt (α := Subgroup H)).has_min {W | W.map β = S} hne
  refine ⟨W, ?_, hW⟩
  by_contra hne'
  have h1 : (⁅W, W⁆).map β = S := by
    rw [Subgroup.map_commutator, hW, hperf]
  exact hmin ⁅W, W⁆ h1 (lt_of_le_of_ne (Subgroup.commutator_le_self W) hne')

theorem exists_perfect_map_eq_top {X Y : Type*} [Group X] [Finite X] [Group Y] (π : X →* Y)
    (hπ : Function.Surjective π) (hY : commutator Y = ⊤) :
    ∃ P : Subgroup X, ⁅P, P⁆ = P ∧ P.map π = ⊤ := by
  obtain ⟨P, hP, hmin⟩ := Set.exists_min_image {P : Subgroup X | P.map π = ⊤}
    (fun P => Nat.card P) (Set.toFinite _)
    ⟨⊤, by
      show Subgroup.map π ⊤ = ⊤
      rwa [Subgroup.map_top, MonoidHom.range_eq_top]⟩
  have hP' : P.map π = ⊤ := hP
  have hc : (⁅P, P⁆ : Subgroup X).map π = ⊤ := by
    rw [Subgroup.map_commutator, hP']
    exact hY
  have hle : ⁅P, P⁆ ≤ P := Subgroup.commutator_le.mpr fun g₁ h₁ g₂ h₂ => by
    rw [commutatorElement_def]
    exact P.mul_mem (P.mul_mem (P.mul_mem h₁ h₂) (P.inv_mem h₁)) (P.inv_mem h₂)
  exact ⟨P, Subgroup.eq_of_le_of_card_ge hle (hmin _ hc), hP'⟩

open Subgroup in
theorem exists_perfect_of_not_isSolvable {K : Type*} [Group K] [Finite K]
    (h : ¬ Group.IsSolvable K) : ∃ P : Subgroup K, ⁅P, P⁆ = P ∧ P ≠ ⊥ := by
  have : Finite (Subgroup K) :=
    Finite.of_injective (fun H : Subgroup K => (H : Set K)) SetLike.coe_injective
  have hanti : Antitone (Subgroup.derivedSeries K) := antitone_nat_of_succ_le fun n => by
    rw [Subgroup.derivedSeries_succ]
    exact commutator_le_self _
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition hanti
  refine ⟨Subgroup.derivedSeries K n, ?_, fun hb => h (Group.IsSolvable.mk ⟨n, hb⟩)⟩
  rw [← Subgroup.derivedSeries_succ]
  exact (hn (n + 1) n.le_succ).symm

theorem ff_solvable_congr {A B : Type} [Group A] [Group B] (e : A ≃* B) (h : Group.IsSolvable A) :
    Group.IsSolvable B :=
  Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

open scoped MatrixGroups in
open Subgroup in
theorem isSolvable_centralizer_of_mulEquiv {K B : Type*} [Group K] [Group B] (e : K ≃* B)
    {x : K} (h : Group.IsSolvable (centralizer ({e x} : Set B))) :
    Group.IsSolvable (centralizer ({x} : Set K)) := by
  let f : centralizer ({x} : Set K) →* centralizer ({e x} : Set B) :=
    { toFun := fun c => ⟨e c, by
        rw [mem_centralizer_singleton_iff]
        exact (mem_centralizer_singleton_iff.mp c.2).map e⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  exact Group.isSolvable_of_isSolvable_injective (f := f)
    fun a b hab => Subtype.ext (e.injective (congrArg Subtype.val hab))

open scoped commutatorElement in
open Subgroup in
theorem isSolvable_centralizer_subgroup {G : Type*} [Group G] (H : Subgroup G) (t : ↥H)
    (h : Group.IsSolvable ↥(centralizer ({(t : G)} : Set G))) :
    Group.IsSolvable ↥(centralizer ({t} : Set ↥H)) := by
  let f : ↥(centralizer ({t} : Set ↥H)) →* ↥(centralizer ({(t : G)} : Set G)) :=
    { toFun := fun x => ⟨(x : ↥H), by
        rw [mem_centralizer_singleton_iff]
        exact congrArg Subtype.val (mem_centralizer_singleton_iff.1 x.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine Group.isSolvable_of_isSolvable_injective (f := f) fun x y hxy => ?_
  exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(centralizer ({(t : G)} : Set G)) => (z : G))
    hxy))

theorem isSolvable_comap {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hker : Group.IsSolvable f.ker) {Y : Subgroup B} (hY : Group.IsSolvable Y) :
    Group.IsSolvable (Y.comap f) := by
  let g : ↥(Y.comap f) →* ↥Y := (f.comp (Y.comap f).subtype).codRestrict Y fun x => x.2
  have hgk : Group.IsSolvable g.ker := by
    let i : ↥g.ker →* ↥f.ker :=
      { toFun := fun x => ⟨((x : ↥(Y.comap f)) : A), by
          have := congrArg Subtype.val (MonoidHom.mem_ker.mp x.2)
          exact MonoidHom.mem_ker.mpr this⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hi : Function.Injective i := fun x y h => by
      have := congrArg (fun z : ↥f.ker => (z : A)) h
      exact Subtype.ext (Subtype.ext this)
    exact Group.isSolvable_of_isSolvable_injective hi
  exact Group.isSolvable_of_ker_le_range g.ker.subtype g (by rw [Subgroup.range_subtype])

theorem isSolvable_iff_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Group.IsSolvable A ↔ Group.IsSolvable B :=
  ⟨fun h => by have := h; exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective,
   fun h => by have := h; exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

theorem isSolvable_map_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) (Y : Subgroup A)
    (h : Group.IsSolvable (Y.map e.toMonoidHom)) : Group.IsSolvable Y :=
  Group.isSolvable_of_surjective (f := (Y.equivMapOfInjective e.toMonoidHom e.injective).symm
    |>.toMonoidHom) (MulEquiv.surjective _)

theorem isSolvable_of_forall_perfect {X : Type*} [Group X] [Finite X]
    (h : ∀ Q : Subgroup X, ⁅Q, Q⁆ = Q → Q = ⊥) : Group.IsSolvable X := by
  classical
  obtain ⟨_, ⟨m, rfl⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Subgroup X))
    (Set.range (Subgroup.derivedSeries X)) ⟨Subgroup.derivedSeries X 0, 0, rfl⟩
  have hperf : ⁅Subgroup.derivedSeries X m, Subgroup.derivedSeries X m⁆ = Subgroup.derivedSeries X m := by
    have hle : Subgroup.derivedSeries X (m + 1) ≤ Subgroup.derivedSeries X m := by
      rw [Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_le_self _
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd hlt (hmin _ ⟨m + 1, rfl⟩)
    · rw [← Subgroup.derivedSeries_succ]
      exact heq
  exact (Group.isSolvable_def X).2 ⟨m, h _ hperf⟩

theorem isSolvable_of_isCyclic' {H : Type*} [Group H] (h : IsCyclic H) : Group.IsSolvable H := by
  let _ : CommGroup H := IsCyclic.commGroup
  exact Group.isSolvable_of_comm fun a b => mul_comm a b

theorem isSolvable_of_le_of_isSolvable {X : Type*} [Group X] {H K : Subgroup X} (hHK : H ≤ K)
    (hK : Group.IsSolvable K) : Group.IsSolvable H :=
  Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hHK)

theorem isSolvable_of_mulEquiv' {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    [Group.IsSolvable Y] : Group.IsSolvable X :=
  Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective

theorem isSolvable_perm_three : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have : Group.IsSolvable ↥(alternatingGroup (Fin 3)) :=
    Group.isSolvable_of_comm (by decide)
  exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype Equiv.Perm.sign
    (by rw [Subgroup.range_subtype]; exact le_rfl)

theorem isSolvable_pi_const {ι T : Type*} [Group T] (hT : Group.IsSolvable T) :
    Group.IsSolvable (ι → T) := by
  obtain ⟨n, hn⟩ := hT.solvable
  refine ⟨n, ?_⟩
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  funext i
  have := Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom (fun _ : ι => T) i) n
    (Subgroup.mem_map_of_mem _ hg)
  rw [hn, Subgroup.mem_bot] at this
  exact this

theorem isSolvable_pi_of_finite {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Group.IsSolvable (G i)] : Group.IsSolvable (∀ i, G i) := by
  classical
  have := Fintype.ofFinite ι
  choose n hn using fun i => (inferInstance : Group.IsSolvable (G i)).solvable
  refine ⟨⟨Finset.univ.sup n, ?_⟩⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  funext i
  have h1 : x i ∈ Subgroup.derivedSeries (G i) (Finset.univ.sup n) :=
    Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom G i) _ ⟨x, hx, rfl⟩
  have h2 := Subgroup.derivedSeries_antitone (G i) (Finset.le_sup (Finset.mem_univ i)) h1
  rw [hn i] at h2
  exact Subgroup.mem_bot.1 h2

lemma isSolvable_sup_of_isSolvable_of_normal {G : Type*} [Group G] {H K : Subgroup G}
    [H.Normal] (hH : Group.IsSolvable ↥H) (hK : Group.IsSolvable ↥K) :
    Group.IsSolvable ↥(H ⊔ K) := by
  have : Group.IsSolvable ↥H := hH
  let M : Subgroup ↥(H ⊔ K) := H.subgroupOf (H ⊔ K)
  have hM : M.Normal := Subgroup.normal_subgroupOf
  have : M.Normal := hM
  have hMsolv : Group.IsSolvable ↥M :=
    Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe (le_sup_left : H ≤ H ⊔ K)).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe le_sup_left).injective
  let φ : ↥K →* ↥(H ⊔ K) ⧸ M :=
    (QuotientGroup.mk' M).comp (Subgroup.inclusion (le_sup_right : K ≤ H ⊔ K))
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective M y
    obtain ⟨a, ha, b, hb, rfl⟩ := (Subgroup.mem_sup_of_normal_left (s := H) (t := K)).mp hx
    refine ⟨⟨b, hb⟩, ?_⟩
    simp only [φ, MonoidHom.comp_apply]
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using (inferInstance : H.Normal).conj_mem' a ha b
  have : Group.IsSolvable ↥K := hK
  have : Group.IsSolvable ↥M := hMsolv
  have hQsolv : Group.IsSolvable (↥(H ⊔ K) ⧸ M) := Group.isSolvable_of_surjective hφ
  have : Group.IsSolvable (↥(H ⊔ K) ⧸ M) := hQsolv
  exact Group.isSolvable_of_subgroup_quotient M

theorem isSolvable_sup_of_le_centralizer {G : Type*} [Group G] {D C : Subgroup G}
    (hDC : D ≤ Subgroup.centralizer (C : Set G)) (hD : Group.IsSolvable D)
    (hC : Group.IsSolvable C) : Group.IsSolvable ↥(D ⊔ C) := by
  have := hD
  have := hC
  let φ : ↥D × ↥C →* G :=
    { toFun := fun p => (p.1 : G) * (p.2 : G)
      map_one' := by simp
      map_mul' := by
        rintro ⟨d, c⟩ ⟨d', c'⟩
        have hcomm : (c : G) * (d' : G) = (d' : G) * (c : G) :=
          (Subgroup.mem_centralizer_iff.mp (hDC d'.2) (c : G) c.2)
        calc ((d * d' : ↥D) : G) * ((c * c' : ↥C) : G)
            = (d : G) * ((d' : G) * (c : G)) * (c' : G) := by
              simp only [Subgroup.coe_mul]; group
          _ = (d : G) * ((c : G) * (d' : G)) * (c' : G) := by rw [hcomm]
          _ = ((d : G) * (c : G)) * ((d' : G) * (c' : G)) := by group }
  have hrange : φ.range = D ⊔ C := by
    apply le_antisymm
    · rintro x ⟨⟨d, c⟩, rfl⟩
      exact Subgroup.mul_mem_sup d.2 c.2
    · refine sup_le ?_ ?_
      · intro d hd
        exact ⟨(⟨d, hd⟩, 1), by simp [φ]⟩
      · intro c hc
        exact ⟨(1, ⟨c, hc⟩), by simp [φ]⟩
  have hsol : Group.IsSolvable φ.range := Group.isSolvable_of_surjective φ.rangeRestrict_surjective
  rw [hrange] at hsol
  exact hsol

theorem isSolvable_sup_of_le_normalizer' {Γ : Type*} [Group Γ] {T D : Subgroup Γ}
    (hD : D ≤ Subgroup.normalizer (T : Set Γ)) (hT : Group.IsSolvable T)
    (hD' : Group.IsSolvable D) : Group.IsSolvable ↥(D ⊔ T) := by
  have hnorm : (T.subgroupOf (D ⊔ T)).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer hD
  have hnormD : (T.subgroupOf D).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hD
  have hker : (QuotientGroup.mk' (T.subgroupOf (D ⊔ T))).ker ≤
      (T.subgroupOf (D ⊔ T)).subtype.range := by
    rw [QuotientGroup.ker_mk', Subgroup.range_subtype]
  let e₁ := Subgroup.subgroupOfEquivOfLe (le_sup_right : T ≤ D ⊔ T)
  have h1 : Group.IsSolvable ↥(T.subgroupOf (D ⊔ T)) :=
    Group.isSolvable_of_surjective (f := e₁.symm.toMonoidHom) e₁.symm.surjective
  let e₂ := QuotientGroup.quotientInfEquivProdNormalizerQuotient D T hD
  have h2 : Group.IsSolvable (↥(D ⊔ T) ⧸ T.subgroupOf (D ⊔ T)) := by
    have : Group.IsSolvable (↥D ⧸ T.subgroupOf D) :=
      Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective _)
    exact Group.isSolvable_of_surjective (f := e₂.toMonoidHom) e₂.surjective
  exact Group.isSolvable_of_ker_le_range _ _ hker

theorem isSolvable_sup_of_normalizes' {G : Type} [Group G] {R S : Subgroup G}
    (hR : Group.IsSolvable ↥R) (hS : Group.IsSolvable ↥S)
    (hSN : S ≤ Subgroup.normalizer (R : Set G)) : Group.IsSolvable ↥(R ⊔ S) := by
  have hle : R ≤ R ⊔ S := le_sup_left
  have hnorm : (R.subgroupOf (R ⊔ S)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mpr
      (sup_le Subgroup.le_normalizer hSN)
  have hRs : Group.IsSolvable ↥(R.subgroupOf (R ⊔ S)) :=
    Group.isSolvable_of_isSolvable_injective (f := (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hle).injective
  let φ : ↥S →* ↥(R ⊔ S) ⧸ R.subgroupOf (R ⊔ S) :=
    (QuotientGroup.mk' (R.subgroupOf (R ⊔ S))).comp (Subgroup.inclusion le_sup_right)
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective _ y
    have hv : (v : G) ∈ (↑(S ⊔ R) : Set G) := by rw [sup_comm]; exact v.2
    rw [Subgroup.coe_mul_of_left_le_normalizer_right S R hSN] at hv
    obtain ⟨s, hs, r, hr, hsr⟩ := hv
    refine ⟨⟨s, hs⟩, ?_⟩
    have hv' : v = Subgroup.inclusion le_sup_right ⟨s, hs⟩ *
        (⟨r, Subgroup.mem_sup_left hr⟩ : ↥(R ⊔ S)) := Subtype.ext hsr.symm
    show (QuotientGroup.mk' _) (Subgroup.inclusion le_sup_right ⟨s, hs⟩) = _
    rw [hv', map_mul]
    have : (QuotientGroup.mk' (R.subgroupOf (R ⊔ S))) (⟨r, Subgroup.mem_sup_left hr⟩ : ↥(R ⊔ S)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (by rw [Subgroup.mem_subgroupOf]; exact hr)
    rw [this, mul_one]
  have : Group.IsSolvable (↥(R ⊔ S) ⧸ R.subgroupOf (R ⊔ S)) :=
    Group.isSolvable_of_surjective hφ
  exact Group.isSolvable_of_ker_le_range (R.subgroupOf (R ⊔ S)).subtype
    (QuotientGroup.mk' (R.subgroupOf (R ⊔ S)))
    (by rw [QuotientGroup.ker_mk']; simp)

open scoped Pointwise in
open Subgroup in
theorem le_center_or_eq_top_of_perfect {H : Type*} [Group H] (hp : commutator H = ⊤)
    (hs : IsSimpleGroup (H ⧸ center H)) (N : Subgroup H) [N.Normal] :
    N ≤ center H ∨ N = ⊤ := by
  have hπ : Function.Surjective (QuotientGroup.mk' (center H)) := QuotientGroup.mk'_surjective _
  have hNorm : (N.map (QuotientGroup.mk' (center H))).Normal :=
    Subgroup.Normal.map inferInstance _ hπ
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map (QuotientGroup.mk' (center H))) with
    h | h
  · left
    rw [← QuotientGroup.ker_mk' (center H)]
    exact (Subgroup.map_eq_bot_iff _).mp h
  · right
    have hsup : N ⊔ center H = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : QuotientGroup.mk' (center H) y ∈ N.map (QuotientGroup.mk' (center H)) := by
        rw [h]
        exact mem_top _
      obtain ⟨n, hn, hny⟩ := hy
      have : n⁻¹ * y ∈ center H := by
        rw [← QuotientGroup.eq]
        exact hny
      have e : y = n * (n⁻¹ * y) := by group
      rw [e]
      exact mul_mem (mem_sup_left hn) (mem_sup_right this)
    have hle := Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top
      (H := center H) hsup
    rw [hp] at hle
    exact eq_top_iff.mpr hle

theorem le_derivedSeries {X : Type*} [Group X] {H : Subgroup X} (hH : ⁅H, H⁆ = H)
    (n : ℕ) : H ≤ Subgroup.derivedSeries X n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, ← hH]
    exact Subgroup.commutator_mono ih ih

open scoped commutatorElement in
open Subgroup in
theorem le_normalizer_commutator_left {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    H ≤ normalizer ((⁅H, K⁆ : Subgroup G) : Set G) := by
  intro a ha
  refine mem_normalizer_fintype fun y hy => ?_
  have hle : ⁅H, K⁆ ≤ (⁅H, K⁆).comap (MulAut.conj a).toMonoidHom := by
    rw [commutator_le]
    intro b hb c hc
    change a * ⁅b, c⁆ * a⁻¹ ∈ ⁅H, K⁆
    have e : a * ⁅b, c⁆ * a⁻¹ = ⁅a * b, c⁆ * ⁅a, c⁆⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact mul_mem (commutator_mem_commutator (mul_mem ha hb) hc)
      (inv_mem (commutator_mem_commutator ha hc))
  exact hle hy

theorem mcl_not_solvable_of_simple {Q : Type} [Group Q] [IsSimpleGroup Q]
    (h : ∃ a b : Q, a * b ≠ b * a) : ¬ Group.IsSolvable Q := fun hs => by
  obtain ⟨a, b, hab⟩ := h
  exact hab (IsSimpleGroup.comm_iff_isSolvable.mpr hs a b)

theorem not_isSolvable_of_perfect {X : Type*} [Group X] [Nontrivial X] (h : commutator X = ⊤) :
    ¬ Group.IsSolvable X := by
  have : Group.IsPerfect X := ⟨h⟩
  exact Group.IsPerfect.not_isSolvable X

theorem perfect_lift {M N : Type*} [Group M] [Finite M] [Group N] (f : M →* N)
    (hf : Function.Surjective f) {Q : Subgroup N} (hQ : ⁅Q, Q⁆ = Q) :
    ∃ P : Subgroup M, ⁅P, P⁆ = P ∧ P.map f = Q := by
  classical
  have hex : ∃ n : ℕ, ∃ P : Subgroup M, P.map f = Q ∧ Nat.card ↥P = n :=
    ⟨_, Q.comap f, Subgroup.map_comap_eq_self_of_surjective hf Q, rfl⟩
  obtain ⟨P, hPQ, hPn⟩ := Nat.find_spec hex
  refine ⟨P, ?_, hPQ⟩
  have hle : ⁅P, P⁆ ≤ P := Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact P.mul_mem (P.mul_mem (P.mul_mem ha hb) (P.inv_mem ha)) (P.inv_mem hb)
  have himg : (⁅P, P⁆).map f = Q := by rw [Subgroup.map_commutator, hPQ, hQ]
  have hmin := Nat.find_min' hex (m := Nat.card ↥⁅P, P⁆) ⟨⁅P, P⁆, himg, rfl⟩
  rw [← hPn] at hmin
  exact Subgroup.eq_of_le_of_card_ge hle hmin

theorem perfect_of_simple {G : Type*} [Group G] {A : Subgroup G} (hA : IsSimpleGroup ↥A)
    (hna : ∃ a ∈ A, ∃ b ∈ A, a * b ≠ b * a) : ⁅A, A⁆ = A := by
  apply le_antisymm
  · rw [Subgroup.commutator_le]
    intro g₁ h₁ g₂ h₂
    exact A.mul_mem (A.mul_mem (A.mul_mem h₁ h₂) (A.inv_mem h₁)) (A.inv_mem h₂)
  · let C : Subgroup ↥A := (⁅A, A⁆).subgroupOf A
    have : C.Normal := ⟨fun n hn g => by
      show ((g : G) * (n : G) * (g : G)⁻¹) ∈ ⁅A, A⁆
      have h1 : ((g : G) * (n : G) * (g : G)⁻¹ * (n : G)⁻¹) ∈ ⁅A, A⁆ :=
        Subgroup.commutator_mem_commutator g.2 n.2
      have h2 : ((g : G) * (n : G) * (g : G)⁻¹) = ((g : G) * (n : G) * (g : G)⁻¹ * (n : G)⁻¹) * n := by
        group
      rw [h2]
      exact (⁅A, A⁆).mul_mem h1 hn⟩
    rcases hA.eq_bot_or_eq_top_of_normal C with h | h
    · exfalso
      obtain ⟨a, ha, b, hb, hab⟩ := hna
      have h1 : (a * b * a⁻¹ * b⁻¹) ∈ ⁅A, A⁆ := Subgroup.commutator_mem_commutator ha hb
      have h2 : (⟨a * b * a⁻¹ * b⁻¹, A.mul_mem (A.mul_mem (A.mul_mem ha hb) (A.inv_mem ha))
        (A.inv_mem hb)⟩ : ↥A) ∈ C := h1
      rw [h, Subgroup.mem_bot] at h2
      have h3 : a * b * a⁻¹ * b⁻¹ = 1 := congrArg Subtype.val h2
      apply hab
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = b * a := by rw [h3, one_mul]
    · intro a ha
      have : (⟨a, ha⟩ : ↥A) ∈ C := by rw [h]; exact Subgroup.mem_top _
      exact this

theorem perfect_of_simple_sub {S : Type} [Group S] {D : Subgroup S} (hs : IsSimpleGroup ↥D)
    (hna : ∃ x y : ↥D, x * y ≠ y * x) : ⁅D, D⁆ = D := by
  obtain ⟨x, y, hxy⟩ := hna
  have hN : (⁅(⊤ : Subgroup ↥D), ⊤⁆ : Subgroup ↥D) = ⊥ ∨ ⁅(⊤ : Subgroup ↥D), ⊤⁆ = ⊤ :=
    IsSimpleGroup.eq_bot_or_eq_top_of_normal _
  rcases hN with h | h
  · exfalso
    apply hxy
    have hc : ∀ a b : ↥D, a * b = b * a := by
      intro a b
      have hab : a ∈ (⊤ : Subgroup ↥D) := trivial
      have hbb : b ∈ (⊤ : Subgroup ↥D) := trivial
      have hcomm : (⁅(⊤ : Subgroup ↥D), ⊤⁆ : Subgroup ↥D) = ⊥ := h
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hcomm
      exact (Subgroup.mem_centralizer_iff.1 (hcomm hab) b trivial).symm
    exact hc x y
  · have h1 : Subgroup.map D.subtype ⁅(⊤ : Subgroup ↥D), ⊤⁆ = ⁅D, D⁆ := by
      rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
    have h2 : Subgroup.map D.subtype (⊤ : Subgroup ↥D) = D := by
      rw [Subgroup.map_top, Subgroup.range_subtype]
    rw [← h1, h, h2]

theorem q_not_solvable_of_simple {L : Type*} [Group L] [IsSimpleGroup L]
    (hnc : ∃ a b : L, a * b ≠ b * a) : ¬ Group.IsSolvable L := by
  intro hs
  obtain ⟨a, b, hab⟩ := hnc
  have hn : (commutator L).Normal := inferInstance
  rcases hn.eq_bot_or_eq_top with h | h
  · apply hab
    have h1 : ⁅(⊤ : Subgroup L), (⊤ : Subgroup L)⁆ = ⊥ := h
    have h2 := Subgroup.commutator_eq_bot_iff_le_centralizer.mp h1 (Subgroup.mem_top a)
    exact (Subgroup.mem_centralizer_iff.mp h2 b (Subgroup.mem_top b)).symm
  · have : Group.IsPerfect L := ⟨h⟩
    have : Nontrivial L := ⟨⟨a * b, b * a, hab⟩⟩
    exact Group.IsPerfect.not_isSolvable L hs

theorem range_eq_bot_of_perfect {A S : Type*} [Group A] [Group S] [Group.IsSolvable S]
    (hA : commutator A = ⊤) (f : A →* S) : f.range = ⊥ := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := S)
  have h : ∀ k, Subgroup.derivedSeries A k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Subgroup.derivedSeries_succ, ih, ← commutator_def, hA]
  rw [MonoidHom.range_eq_map, ← h n, ← le_bot_iff, ← hn]
  exact Subgroup.map_derivedSeries_le_derivedSeries f n

theorem rtd_eq_bot_of_perfect_of_solvable {Y : Type*} [Group Y] {P S : Subgroup Y}
    (hS : Group.IsSolvable ↥S) (hPS : P ≤ S) (hP : ⁅P, P⁆ = P) : P = ⊥ := by
  by_contra hne
  have hP' : P.subgroupOf S ≠ ⊥ := by
    intro h
    exact hne (by
      rw [eq_bot_iff]
      intro x hx
      have : (⟨x, hPS hx⟩ : ↥S) ∈ P.subgroupOf S := hx
      rw [h, Subgroup.mem_bot] at this
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val this))
  have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hP'
  apply hlt.ne
  have hmap : (P.subgroupOf S).map S.subtype = P := Subgroup.map_subgroupOf_eq_of_le hPS
  refine Subgroup.map_injective S.subtype_injective ?_
  rw [Subgroup.map_commutator, hmap, hP]

open scoped commutatorElement in
open Subgroup in
theorem s12_commutator_eq_top_of_simple {H : Type*} [Group H] [IsSimpleGroup H]
    (hH : ¬ Group.IsSolvable H) : commutator H = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator H) with h | h
  · exfalso
    apply hH
    rw [← IsSimpleGroup.comm_iff_isSolvable]
    intro a b
    have hab : ⁅a, b⁆ ∈ commutator H :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hab
    exact hab
  · exact h

open scoped Pointwise commutatorElement in
theorem shift_commutator_sup_le {G : Type*} [Group G] {H Q : Subgroup G}
    (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (hN : H ≤ Subgroup.normalizer (Q : Set G)) :
    ⁅H ⊔ Q, H ⊔ Q⁆ ≤ Q := by
  have hset : ((H ⊔ Q : Subgroup G) : Set G) = (H : Set G) * (Q : Set G) :=
    Subgroup.coe_mul_of_left_le_normalizer_right _ _ hN
  have hconj : ∀ h ∈ H, ∀ q ∈ Q, h * q * h⁻¹ ∈ Q := fun h hh q hq =>
    (Subgroup.mem_normalizer_iff.1 (hN hh) q).1 hq
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [← SetLike.mem_coe, hset] at hx hy
  obtain ⟨h, hh, q, hq, rfl⟩ := hx
  obtain ⟨h', hh', q', hq', rfl⟩ := hy
  have e1 : ⁅h * q, h' * q'⁆ = (h * h') * (h'⁻¹ * q * h' * (q' * q⁻¹)) * (h' * h)⁻¹ *
      (h' * q'⁻¹ * h'⁻¹) := by
    rw [commutatorElement_def]
    group
  rw [e1, ← hH h hh h' hh']
  have hq1 : h'⁻¹ * q * h'⁻¹⁻¹ ∈ Q := hconj _ (inv_mem hh') q hq
  rw [inv_inv] at hq1
  exact mul_mem (hconj _ (mul_mem hh hh') _ (mul_mem hq1 (mul_mem hq' (inv_mem hq))))
    (hconj _ hh' _ (inv_mem hq'))

open scoped Pointwise commutatorElement in
theorem ssexc_commutator_eq_top_of_simple {X : Type*} [Group X] (hs : IsSimpleGroup X)
    (hnab : ∃ a b : X, a * b ≠ b * a) : commutator X = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator X) with hb | ht
  · exfalso
    obtain ⟨a, b, hab⟩ := hnab
    apply hab
    have h1 : ⁅a, b⁆ ∈ commutator X := Subgroup.commutator_mem_commutator trivial trivial
    rw [hb, Subgroup.mem_bot] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  · exact ht

theorem subsingleton_of_perfect {R : Type*} [Group R] [hs : Group.IsSolvable R]
    (hR : ⁅(⊤ : Subgroup R), (⊤ : Subgroup R)⁆ = ⊤) : Subsingleton R := by
  obtain ⟨n, hn⟩ := hs.solvable
  have h : ∀ k, Subgroup.derivedSeries R k = ⊤ := by
    intro k
    induction k with
    | zero => exact Subgroup.derivedSeries_zero R
    | succ k ih => rw [Subgroup.derivedSeries_succ, ih, hR]
  rw [h n] at hn
  constructor
  intro a b
  have ha : a ∈ (⊥ : Subgroup R) := hn ▸ Subgroup.mem_top a
  have hb : b ∈ (⊥ : Subgroup R) := hn ▸ Subgroup.mem_top b
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

theorem un_commutator_eq_self_of_simple {G : Type*} [Group G] (H : Subgroup G) (hs : IsSimpleGroup ↥H)
    (hn : ¬ ∀ x y : ↥H, x * y = y * x) : ⁅H, H⁆ = H := by
  have hmap : (⊤ : Subgroup ↥H).map H.subtype = H := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hmc := Subgroup.map_commutator (H₁ := (⊤ : Subgroup ↥H)) (H₂ := ⊤) H.subtype
  rw [hmap] at hmc
  rcases hs.eq_bot_or_eq_top_of_normal (commutator ↥H) with h | h
  · exfalso
    apply hn
    intro x y
    have hxy : x * y * x⁻¹ * y⁻¹ ∈ commutator ↥H :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [h, Subgroup.mem_bot] at hxy
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hxy)
  · rw [← hmc]
    have : (⁅(⊤ : Subgroup ↥H), ⊤⁆ : Subgroup ↥H) = ⊤ := h
    rw [this, hmap]

theorem uni_isSolvable_of_le {G : Type} [Group G] {A B : Subgroup G} (hAB : A ≤ B)
    [Group.IsSolvable ↥B] : Group.IsSolvable ↥A :=
  Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hAB)
    (Subgroup.inclusion_injective hAB)

open Subgroup in
theorem x101Cover_center_eq_bot {L : Type} [Group L] [IsSimpleGroup L]
    (hperf : commutator L = ⊤) : center L = ⊥ := by
  have : Group.IsPerfect L := ⟨hperf⟩
  exact TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative
    (Group.IsPerfect.not_isMulCommutative L)

section

open Matrix
variable {G : Type*} [Group G]

theorem t158g_eq_bot_of_perfect_of_le_solvable {H N : Subgroup G} [Group.IsSolvable ↥N] (hHN : H ≤ N)
    (hH : ⁅H, H⁆ = H) : H = ⊥ := by
  have hmap : (H.subgroupOf N).map N.subtype = H := by
    rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hHN]
  have hperf : ⁅H.subgroupOf N, H.subgroupOf N⁆ = H.subgroupOf N :=
    Subgroup.map_injective N.subtype_injective (by rw [Subgroup.map_commutator, hmap, hH])
  by_contra hne
  have hne' : H.subgroupOf N ≠ ⊥ := fun h => hne (by rw [← hmap, h, Subgroup.map_bot])
  exact (Group.IsSolvable.commutator_lt_of_ne_bot hne').ne hperf

end

section

open Subgroup
variable {H : Type*} [Group H]

theorem isSolvable_sup_of_normal (N₁ N₂ : Subgroup H) [hN₁ : N₁.Normal] [N₂.Normal]
    [Group.IsSolvable N₁] [Group.IsSolvable N₂] :
    Group.IsSolvable (N₁ ⊔ N₂ : Subgroup H) := by
  let L : Subgroup H := N₁ ⊔ N₂
  let M : Subgroup L := N₁.subgroupOf L
  have hM : M.Normal := Subgroup.normal_subgroupOf
  have hMsolv : Group.IsSolvable M :=
    Group.isSolvable_of_isSolvable_injective (f := (Subgroup.subgroupOfEquivOfLe
      (le_sup_left : N₁ ≤ L)).toMonoidHom) (Subgroup.subgroupOfEquivOfLe le_sup_left).injective
  let f : N₂ →* L ⧸ M :=
    (QuotientGroup.mk' M).comp (Subgroup.inclusion (le_sup_right : N₂ ≤ L))
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective M y
    obtain ⟨a, ha, b, hb, rfl⟩ := (Subgroup.mem_sup_of_normal_left (s := N₁) (t := N₂)).mp hx
    refine ⟨⟨b, hb⟩, ?_⟩
    simp only [f, MonoidHom.comp_apply]
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using hN₁.conj_mem' a ha b
  have : Group.IsSolvable (L ⧸ M) := Group.isSolvable_of_surjective hf
  exact Group.isSolvable_of_subgroup_quotient M

end

section

open scoped MatrixGroups
open Subgroup
variable {Y : Type*} [Group Y]

theorem commutator_eq_top_of_inf_eq_bot_of_sup_eq_top (hperf : commutator Y = ⊤)
    {L₁ L₂ : Subgroup Y} [L₂.Normal] (hinf : L₁ ⊓ L₂ = ⊥) (hsup : L₁ ⊔ L₂ = ⊤) :
    commutator L₁ = ⊤ := by
  let ρ : L₁ →* Y ⧸ L₂ := (QuotientGroup.mk' L₂).comp L₁.subtype
  have hρi : Function.Injective ρ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at hx
    have : (x : Y) ∈ L₁ ⊓ L₂ := ⟨x.2, hx⟩
    rw [hinf, mem_bot] at this
    exact (mem_bot).2 (Subtype.ext this)
  have hρs : Function.Surjective ρ := by
    intro y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective L₂ y
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_sup_of_normal_right.1 (hsup ▸ mem_top a :
      a ∈ L₁ ⊔ L₂)
    refine ⟨⟨b, hb⟩, ?_⟩
    change (QuotientGroup.mk' L₂) b = (QuotientGroup.mk' L₂) (b * c)
    rw [map_mul, show QuotientGroup.mk' L₂ c = 1 from (QuotientGroup.eq_one_iff c).2 hc,
      mul_one]
  let e : L₁ ≃* Y ⧸ L₂ := MulEquiv.ofBijective ρ ⟨hρi, hρs⟩
  have hq : commutator (Y ⧸ L₂) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective L₂ y
    have ha : a ∈ commutator Y := hperf ▸ mem_top a
    rw [_root_.commutator_def] at ha ⊢
    have := Subgroup.mem_map_of_mem (QuotientGroup.mk' L₂) ha
    rwa [map_commutator, map_top_of_surjective _ (QuotientGroup.mk'_surjective L₂)] at this
  rw [eq_top_iff]
  rintro x -
  have hx : e x ∈ commutator (Y ⧸ L₂) := hq ▸ mem_top _
  rw [_root_.commutator_def] at hx ⊢
  have := Subgroup.mem_map_of_mem e.symm.toMonoidHom hx
  rw [map_commutator, map_top_of_surjective _ e.symm.surjective] at this
  simpa using this

end

section

open scoped MatrixGroups
open scoped MatrixGroups commutatorElement Pointwise
open Subgroup Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_normalized (H₁ H₂ : Subgroup G) :
    H₁ ⊔ H₂ ≤ normalizer ((⁅H₁, H₂⁆ : Subgroup G) : Set G) := by
  have hle : ⁅H₁, H₂⁆ ≤ H₁ ⊔ H₂ := Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb))
      (inv_mem (Subgroup.mem_sup_left ha))) (inv_mem (Subgroup.mem_sup_right hb))
  have : (⁅H₁, H₂⁆.subgroupOf (H₁ ⊔ H₂)).Normal := inferInstance
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hle).1 this

end

section

open scoped MatrixGroups
open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem s2a2_le_normalizer_commutator [Finite G] {M A : Subgroup G} :
    M ≤ normalizer ((⁅M, A⁆ : Subgroup G) : Set G) := by
  intro g hg
  refine mem_normalizer_fintype fun x hx => ?_
  rw [Subgroup.commutator_def] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, hm, a, ha, rfl⟩ := hx
    have h1 : ⁅g * m, a⁆ * ⁅g, a⁆⁻¹ = g * ⁅m, a⁆ * g⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [← h1]
    exact mul_mem (Subgroup.commutator_mem_commutator (mul_mem hg hm) ha)
      (inv_mem (Subgroup.commutator_mem_commutator hg ha))
  | one => simp
  | mul x y _ _ hx hy =>
    rw [show g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) by group]
    exact mul_mem hx hy
  | inv x _ hx =>
    rw [show g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ by group]
    exact inv_mem hx

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

end

section

open scoped Pointwise
variable {X : Type} [Group X]

theorem isSolvable_sup_of_normalizes {A B : Subgroup X} (hAB : A ≤ Subgroup.normalizer (B : Set X))
    (hA : Group.IsSolvable ↥A) (hB : Group.IsSolvable ↥B) : Group.IsSolvable ↥(A ⊔ B) := by
  set Y := A ⊔ B
  have hBY : B ≤ Y := le_sup_right
  have hAY : A ≤ Y := le_sup_left
  have hBn : (B.subgroupOf Y).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer hAB
  have hBs : Group.IsSolvable ↥(B.subgroupOf Y) :=
    Group.isSolvable_of_surjective (f := (Subgroup.subgroupOfEquivOfLe hBY).symm.toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hBY).symm.surjective
  have hmul : (↑(A ⊔ B) : Set X) = ↑A * ↑B := Subgroup.coe_mul_of_left_le_normalizer_right A B hAB
  let ψ : ↥A →* ↥Y ⧸ B.subgroupOf Y :=
    (QuotientGroup.mk' (B.subgroupOf Y)).comp (Subgroup.inclusion hAY)
  have hψ : Function.Surjective ψ := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H y =>
      have hy : (y : X) ∈ (↑(A ⊔ B) : Set X) := y.2
      rw [hmul] at hy
      obtain ⟨a, ha, b, hb, hab⟩ := hy
      refine ⟨⟨a, ha⟩, ?_⟩
      show (QuotientGroup.mk (Subgroup.inclusion hAY ⟨a, ha⟩) : ↥Y ⧸ B.subgroupOf Y) =
        QuotientGroup.mk y
      rw [QuotientGroup.eq]
      refine Subgroup.mem_subgroupOf.mpr ?_
      show ((Subgroup.inclusion hAY ⟨a, ha⟩ : ↥Y) : X)⁻¹ * (y : X) ∈ B
      have : ((Subgroup.inclusion hAY ⟨a, ha⟩ : ↥Y) : X)⁻¹ * (y : X) = b := by
        show a⁻¹ * (y : X) = b
        rw [← hab]; group
      rw [this]
      exact hb
  have : Group.IsSolvable (↥Y ⧸ B.subgroupOf Y) := Group.isSolvable_of_surjective hψ
  exact Group.isSolvable_of_ker_le_range (B.subgroupOf Y).subtype
    (QuotientGroup.mk' (B.subgroupOf Y)) (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem s38d_commutator_sup_le {A N : Subgroup G} (h : A ≤ normalizer (N : Set G)) :
    ⁅A ⊔ N, A ⊔ N⁆ ≤ ⁅A, A⁆ ⊔ N := by
  have hAN : A ⊔ N ≤ normalizer (N : Set G) := sup_le h (le_normalizer)
  rw [commutator_le]
  intro g₁ hg₁ g₂ hg₂
  have e₁ : g₁ ∈ (A : Set G) * N := by
    rw [← coe_mul_of_left_le_normalizer_right A N h]; exact hg₁
  have e₂ : g₂ ∈ (A : Set G) * N := by
    rw [← coe_mul_of_left_le_normalizer_right A N h]; exact hg₂
  obtain ⟨a₁, ha₁, n₁, hn₁, rfl⟩ := e₁
  obtain ⟨a₂, ha₂, n₂, hn₂, rfl⟩ := e₂
  have e : ⁅a₁ * n₁, a₂ * n₂⁆ =
      (a₁ * ⁅n₁, a₂ * n₂⁆ * a₁⁻¹) * ⁅a₁, a₂⁆ * (a₂ * ⁅a₁, n₂⁆ * a₂⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [e]
  have hc1 : ⁅n₁, a₂ * n₂⁆ ∈ N := by
    rw [commutatorElement_def, mul_assoc, mul_assoc]
    refine N.mul_mem hn₁ ?_
    rw [← mul_assoc]
    exact (mem_normalizer_iff.mp (hAN hg₂) _).mp (N.inv_mem hn₁)
  have hc2 : ⁅a₁, n₂⁆ ∈ N := by
    rw [commutatorElement_def]
    exact N.mul_mem ((mem_normalizer_iff.mp (h ha₁) _).mp hn₂) (N.inv_mem hn₂)
  refine (⁅A, A⁆ ⊔ N).mul_mem ((⁅A, A⁆ ⊔ N).mul_mem (mem_sup_right ?_)
    (mem_sup_left (commutator_mem_commutator ha₁ ha₂))) (mem_sup_right ?_)
  · exact (mem_normalizer_iff.mp (h ha₁) _).mp hc1
  · exact (mem_normalizer_iff.mp (h ha₂) _).mp hc2

end

section

open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

theorem commutator_sup_le_sup {Y Z N : Subgroup G}
    (hY : Y ≤ Subgroup.normalizer (N : Set G)) (hZ : Z ≤ Subgroup.normalizer (N : Set G)) :
    ⁅Y ⊔ N, Z⁆ ≤ ⁅Y, Z⁆ ⊔ N := by
  rw [Subgroup.commutator_le]
  intro w hw z hz
  have hw' : w ∈ (Y : Set G) * (N : Set G) := by
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right Y N hY]
    exact hw
  obtain ⟨y, hy, c, hc, rfl⟩ := hw'
  have hcz : ⁅c, z⁆ ∈ N := by
    rw [commutatorElement_def]
    have : z * c⁻¹ * z⁻¹ ∈ N := (Subgroup.mem_normalizer_iff.mp (hZ hz) _).mp (inv_mem hc)
    simpa [mul_assoc] using N.mul_mem hc this
  have hycz : y * ⁅c, z⁆ * y⁻¹ ∈ N := (Subgroup.mem_normalizer_iff.mp (hY hy) _).mp hcz
  rw [show ⁅y * c, z⁆ = (y * ⁅c, z⁆ * y⁻¹) * ⁅y, z⁆ by simp only [commutatorElement_def]; group]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hycz)
    (Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator hy hz))

theorem plumb_isSolvable_sup_of_le_normalizer {N T : Subgroup G}
    (hTN : T ≤ Subgroup.normalizer (N : Set G)) (hN : Group.IsSolvable N)
    (hT : Group.IsSolvable T) : Group.IsSolvable (N ⊔ T : Subgroup G) := by
  set V := N ⊔ T
  have hNV : N ≤ V := le_sup_left
  have hTV : T ≤ V := le_sup_right
  have hVN : V ≤ Subgroup.normalizer (N : Set G) := sup_le Subgroup.le_normalizer hTN
  have : (N.subgroupOf V).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hNV).mpr hVN
  set π := QuotientGroup.mk' (N.subgroupOf V)
  set f : T →* V ⧸ N.subgroupOf V := π.comp (Subgroup.inclusion hTV)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective _ q
    have hv : (v : G) ∈ ((T ⊔ N : Subgroup G) : Set G) := by
      rw [sup_comm]
      exact v.2
    rw [Subgroup.coe_mul_of_left_le_normalizer_right T N hTN] at hv
    obtain ⟨t, ht, n, hn, htn⟩ := hv
    refine ⟨⟨t, ht⟩, ?_⟩
    change π (Subgroup.inclusion hTV ⟨t, ht⟩) = π v
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have h : ((Subgroup.inclusion hTV ⟨t, ht⟩)⁻¹ * v : V) = (t⁻¹ * v : G) := rfl
    rw [h, ← htn, inv_mul_cancel_left]
    exact hn
  have hNVsol : Group.IsSolvable (N.subgroupOf V) :=
    Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe hNV).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hNV).injective
  have hQsol : Group.IsSolvable (V ⧸ N.subgroupOf V) := Group.isSolvable_of_surjective hf
  refine Group.isSolvable_of_ker_le_range (N.subgroupOf V).subtype π ?_
  rw [QuotientGroup.ker_mk', Subgroup.range_subtype]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem commutator_sup_le_of_comm {N T : Subgroup G} (hTN : T ≤ normalizer (N : Set G))
    (hT : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) : ⁅N ⊔ T, N ⊔ T⁆ ≤ N := by
  have hdec : ∀ a ∈ N ⊔ T, ∃ t ∈ T, ∃ n ∈ N, a = t * n := by
    intro a ha
    rw [sup_comm] at ha
    have ha' : a ∈ ((T ⊔ N : Subgroup G) : Set G) := ha
    rw [coe_mul_of_left_le_normalizer_right T N hTN] at ha'
    obtain ⟨t, ht, n, hn, rfl⟩ := ha'
    exact ⟨t, ht, n, hn, rfl⟩
  have hconj : ∀ t ∈ T, ∀ n ∈ N, t * n * t⁻¹ ∈ N := fun t ht n hn =>
    (mem_normalizer_iff.1 (hTN ht) n).1 hn
  rw [commutator_le]
  intro a ha b hb
  obtain ⟨t₁, ht₁, n₁, hn₁, rfl⟩ := hdec a ha
  obtain ⟨t₂, ht₂, n₂, hn₂, rfl⟩ := hdec b hb
  have e : ⁅t₁ * n₁, t₂ * n₂⁆ = (t₁ * n₁ * t₁⁻¹) * ((t₁ * t₂) * (n₂ * n₁⁻¹) * (t₁ * t₂)⁻¹) *
      (⁅t₁, t₂⁆ * (t₂ * n₂⁻¹ * t₂⁻¹)) := by
    simp only [commutatorElement_def]
    group
  have h12 : ⁅t₁, t₂⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.2 (hT t₁ ht₁ t₂ ht₂)
  rw [e, h12, one_mul]
  exact mul_mem (mul_mem (hconj t₁ ht₁ n₁ hn₁)
    (hconj _ (mul_mem ht₁ ht₂) _ (mul_mem hn₂ (inv_mem hn₁))))
    (hconj t₂ ht₂ _ (inv_mem hn₂))

theorem commutator_sup_right_le {D X Y Q : Subgroup G} (hXQ : X ≤ normalizer (Q : Set G))
    (hYQ : Y ≤ normalizer (Q : Set G)) (hX : ⁅D, X⁆ ≤ Q) (hY : ⁅D, Y⁆ ≤ Q) :
    ⁅D, X ⊔ Y⁆ ≤ Q := by
  let C : Subgroup G :=
    { carrier := {y | y ∈ normalizer (Q : Set G) ∧ ∀ d ∈ D, ⁅d, y⁆ ∈ Q}
      one_mem' := ⟨one_mem _, fun d _ => by
        show ⁅d, (1 : G)⁆ ∈ Q
        rw [commutatorElement_one_right]
        exact Q.one_mem⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨mul_mem ha hb, fun d hd => ?_⟩
        have e : ⁅d, a * b⁆ = ⁅d, a⁆ * (a * ⁅d, b⁆ * a⁻¹) := by
          simp only [commutatorElement_def]
          group
        rw [e]
        exact Q.mul_mem (ha' d hd) ((mem_normalizer_iff.1 ha _).1 (hb' d hd))
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨inv_mem ha, fun d hd => ?_⟩
        have e : ⁅d, a⁻¹⁆ = a⁻¹ * (⁅d, a⁆)⁻¹ * a⁻¹⁻¹ := by
          simp only [commutatorElement_def]
          group
        rw [e]
        exact (mem_normalizer_iff.1 (inv_mem ha) _).1 (Q.inv_mem (ha' d hd)) }
  have hXY : X ⊔ Y ≤ C := sup_le (fun x hx => ⟨hXQ hx, fun d hd => hX
    (commutator_mem_commutator hd hx)⟩) fun y hy => ⟨hYQ hy, fun d hd => hY
    (commutator_mem_commutator hd hy)⟩
  rw [commutator_le]
  exact fun d hd z hz => (hXY hz).2 d hd

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem commutator_top_eq_top [IsSimpleGroup G] (hnonab : ∃ a b : G, a * b ≠ b * a) :
    ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hnonab
    apply hab
    have hc : ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := commutator_mem_commutator (mem_top a) (mem_top b)
    rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
    exact hc
  · exact h

theorem perfect_sup {A B : Subgroup G} (hA : ⁅A, A⁆ = A) (hB : ⁅B, B⁆ = B) :
    ⁅A ⊔ B, A ⊔ B⁆ = A ⊔ B := by
  refine le_antisymm (commutator_le.2 fun a ha b hb => ?_) (sup_le ?_ ?_)
  · exact (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb)
      (Subgroup.inv_mem _ ha)) (Subgroup.inv_mem _ hb))
  · calc A = ⁅A, A⁆ := hA.symm
      _ ≤ ⁅A ⊔ B, A ⊔ B⁆ := Subgroup.commutator_mono le_sup_left le_sup_left
  · calc B = ⁅B, B⁆ := hB.symm
      _ ≤ ⁅A ⊔ B, A ⊔ B⁆ := Subgroup.commutator_mono le_sup_right le_sup_right

theorem z_mem_normalizer_of_comm [Finite G] {Y : Subgroup G} {x : G}
    (h : ⁅Y, zpowers x⁆ = Y) : x ∈ normalizer (Y : Set G) := by
  have hle : ∀ a ∈ Y, x * a * x⁻¹ ∈ Y := by
    intro a ha
    have hc : ⁅a⁻¹, x⁆ ∈ ⁅Y, zpowers x⁆ :=
      Subgroup.commutator_mem_commutator (Y.inv_mem ha) (Subgroup.mem_zpowers x)
    rw [h] at hc
    have e : x * a * x⁻¹ = a * ⁅a⁻¹, x⁆ := by
      simp [commutatorElement_def, mul_assoc]
    rw [e]
    exact Y.mul_mem ha hc
  have hmap : Y.map (MulAut.conj x).toMonoidHom ≤ Y := by
    rintro _ ⟨a, ha, rfl⟩
    simpa [MulAut.conj_apply] using hle a ha
  have hEq : Y.map (MulAut.conj x).toMonoidHom = Y :=
    Subgroup.eq_of_le_of_card_ge hmap
      (by rw [Subgroup.card_map_of_injective (MulAut.conj x).injective])
  rw [Subgroup.mem_normalizer_iff]
  intro a
  refine ⟨fun ha => hle a ha, fun hax => ?_⟩
  have hax' : x * a * x⁻¹ ∈ Y.map (MulAut.conj x).toMonoidHom := by
    rw [hEq]
    exact hax
  obtain ⟨b, hb, hba⟩ := hax'
  have hba' : b = a := by simpa [MulAut.conj_apply] using hba
  rw [← hba']
  exact hb

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_sup_zpowers_le {N : Subgroup G} {t : G} (htN : t ∈ normalizer (N : Set G)) :
    ⁅N ⊔ zpowers t, N ⊔ zpowers t⁆ ≤ N := by
  have hle : zpowers t ≤ normalizer (N : Set G) := (zpowers_le).mpr htN
  have hconj : ∀ (k : ℤ) (n : G), n ∈ N → t ^ k * n * (t ^ k)⁻¹ ∈ N := fun k n hn =>
    (mem_normalizer_iff.mp (zpow_mem htN k) n).mp hn
  rw [commutator_le]
  intro x hx y hy
  rw [sup_comm, ← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right (zpowers t) N hle]
    at hx hy
  obtain ⟨u, hu, n, hn, rfl⟩ := hx
  obtain ⟨v, hv, m, hm, rfl⟩ := hy
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hu
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hv
  have e : ⁅t ^ i * n, t ^ j * m⁆ = (t ^ i * n * (t ^ i)⁻¹) *
      (t ^ (i + j) * m * (t ^ (i + j))⁻¹) * (t ^ (i + j) * n⁻¹ * (t ^ (i + j))⁻¹) *
      (t ^ j * m⁻¹ * (t ^ j)⁻¹) := by
    rw [commutatorElement_def]
    group
  rw [e]
  exact mul_mem (mul_mem (mul_mem (hconj i n hn) (hconj (i + j) m hm))
    (hconj (i + j) n⁻¹ (inv_mem hn))) (hconj j m⁻¹ (inv_mem hm))

end

section

open scoped commutatorElement
open Subgroup
variable {V : Type} [Group V]

theorem eq_bot_of_le_solvable {N X : Subgroup V} [Group.IsSolvable ↥N] (hXN : X ≤ N)
    (hX : ⁅X, X⁆ = X) : X = ⊥ := by
  by_contra hne
  set X' := X.subgroupOf N with hX'
  have hmap : X'.map N.subtype = X := map_subgroupOf_eq_of_le hXN
  have hne' : X' ≠ ⊥ := fun h => hne (by rw [← hmap, h, Subgroup.map_bot])
  have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hne'
  have heq : ⁅X', X'⁆ = X' := by
    apply map_injective N.subtype_injective
    rw [map_commutator, hmap, hX]
  exact (ne_of_lt hlt) heq

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type*} [Group X]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem commutator_normal_of_sup_eq_top {H K : Subgroup X} (h : H ⊔ K = ⊤) :
    (⁅H, K⁆ : Subgroup X).Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← h, sup_le_iff]
  exact ⟨Subgroup.normalizer_commutator_ge_left H K, Subgroup.normalizer_commutator_ge_right H K⟩

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
theorem le_commutator {K : Subgroup X} (hKs : IsSimpleGroup K) (hnab : ∃ a b : K, a * b ≠ b * a) :
    K ≤ commutator X := by
  have htop : commutator K = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator K) with h | h
    · obtain ⟨a, b, hab⟩ := hnab
      refine (hab ?_).elim
      have hmem : ⁅a, b⁆ ∈ commutator K :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot] at hmem
      exact commutatorElement_eq_one_iff_mul_comm.mp hmem
    · exact h
  intro k hk
  have hmem : (⟨k, hk⟩ : K) ∈ commutator K := htop ▸ Subgroup.mem_top _
  have hmap := Subgroup.mem_map_of_mem K.subtype hmem
  rw [Subgroup.map_subtype_commutator] at hmap
  exact Subgroup.commutator_mono le_top le_top hmap

end

section

open scoped commutatorElement
variable {D : Type} {C : Type} [Group D] [Group C] (ε : D ≃* C)

theorem not_isSolvable_map {X : Subgroup D} (h : ¬ Group.IsSolvable ↥X) :
    ¬ Group.IsSolvable ↥(X.map ε.toMonoidHom) := fun _hs =>
  h (Group.isSolvable_of_isSolvable_injective
    (f := (Subgroup.equivMapOfInjective X ε.toMonoidHom ε.injective).toMonoidHom)
    (Subgroup.equivMapOfInjective X ε.toMonoidHom ε.injective).injective)

theorem solvable_map_equiv {X : Subgroup D} (h : Group.IsSolvable ↥X) :
    Group.IsSolvable ↥(X.map ε.toMonoidHom) :=
  Group.isSolvable_of_surjective
    (f := (Subgroup.equivMapOfInjective X ε.toMonoidHom ε.injective).toMonoidHom)
    (Subgroup.equivMapOfInjective X ε.toMonoidHom ε.injective).surjective

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem mem_normalizer_commutator [Finite G] {H K : Subgroup G} {g : G}
    (hH : g ∈ Subgroup.normalizer (H : Set G)) (hK : g ∈ Subgroup.normalizer (K : Set G)) :
    g ∈ Subgroup.normalizer ((⁅H, K⁆ : Subgroup G) : Set G) := by
  refine Subgroup.mem_normalizer_fintype fun x hx => ?_
  have h1 : H.map (MulAut.conj g).toMonoidHom ≤ H := by
    rintro _ ⟨c, hc, rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp hH c).mp hc
  have h2 : K.map (MulAut.conj g).toMonoidHom ≤ K := by
    rintro _ ⟨c, hc, rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp hK c).mp hc
  have := Subgroup.commutator_mono h1 h2
  rw [← Subgroup.map_commutator] at this
  exact this ⟨x, hx, rfl⟩

theorem mem_sup_of_commutator_eq_bot {H N : Subgroup G} (h : ⁅H, N⁆ = ⊥) {x : G} :
    x ∈ H ⊔ N ↔ ∃ a ∈ H, ∃ b ∈ N, a * b = x := by
  have hle : H ≤ Subgroup.normalizer (N : Set G) :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer.1 h).trans
      (Subgroup.centralizer_le_normalizer _)
  have hco := Subgroup.coe_mul_of_left_le_normalizer_right H N hle
  constructor
  · intro hx
    have hx' : x ∈ (↑(H ⊔ N) : Set G) := hx
    rw [hco] at hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem_sup ha hb

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_sup_left_eq {Z T X : Subgroup G} (hZT : Z ≤ Subgroup.centralizer (T : Set G))
    (hZX : Z ≤ Subgroup.centralizer (X : Set G)) :
    ⁅Z ⊔ T, X⁆ = ⁅T, X⁆ := by
  apply le_antisymm
  · rw [Subgroup.commutator_le]
    intro y hy x hx
    have hZN : Z ≤ Subgroup.normalizer (T : Set G) :=
      hZT.trans (Subgroup.centralizer_le_normalizer _)
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right Z T hZN] at hy
    obtain ⟨z, hz, t, ht, rfl⟩ := hy
    have hzx : z * x = x * z := (Subgroup.mem_centralizer_iff.mp (hZX hz) x hx).symm
    have hzt : z * t = t * z := (Subgroup.mem_centralizer_iff.mp (hZT hz) t ht).symm
    have e : ⁅z * t, x⁆ = ⁅t, x⁆ := by
      have hc : Commute z (t * x * t⁻¹) :=
        ((Commute.mul_right (hzt : Commute z t) (hzx : Commute z x)).mul_right
          (Commute.inv_right (hzt : Commute z t)))
      rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
      calc z * t * x * (t⁻¹ * z⁻¹) * x⁻¹ = z * (t * x * t⁻¹) * z⁻¹ * x⁻¹ := by group
        _ = t * x * t⁻¹ * x⁻¹ := by rw [hc.eq, mul_inv_cancel_right]
    rw [e]
    exact Subgroup.commutator_mem_commutator ht hx
  · exact Subgroup.commutator_mono le_sup_right le_rfl

end

section

open scoped commutatorElement
variable {K : Type*} [Group K] [Finite K]

omit [Finite K] in
theorem eq_top_of_sup_eq_top_of_le_center (hperf : commutator K = ⊤) {Γ N : Subgroup K}
    (hN : N ≤ Subgroup.center K) (h : Γ ⊔ N = ⊤) : Γ = ⊤ := by
  have : N.Normal := Subgroup.normal_of_le_center hN
  have e1 : ∀ a n c : K, n ∈ N → ⁅a * n, c⁆ = ⁅a, c⁆ := by
    intro a n c hn
    rw [commutatorElement_mul_left_eq_conj_mul,
      Commute.commutator_eq (Subgroup.mem_center_iff.1 (hN hn) c).symm, mul_one, mul_inv_cancel,
      one_mul]
  have e2 : ∀ a b n : K, n ∈ N → ⁅a, b * n⁆ = ⁅a, b⁆ := by
    intro a b n hn
    rw [commutatorElement_mul_right_eq_mul_conj,
      Commute.commutator_eq (Subgroup.mem_center_iff.1 (hN hn) a), mul_one, mul_inv_cancel_right]
  have hmem : ∀ g : K, g ∈ Γ ⊔ N := fun g => by
    rw [h]
    exact Subgroup.mem_top g
  rw [eq_top_iff, ← hperf, _root_.commutator_def]
  refine Subgroup.commutator_le.2 fun g₁ _ g₂ _ => ?_
  obtain ⟨a₁, ha₁, n₁, hn₁, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hmem g₁)
  obtain ⟨a₂, ha₂, n₂, hn₂, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hmem g₂)
  rw [e1 _ _ _ hn₁, e2 _ _ _ hn₂]
  exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem ha₁ ha₂) (Γ.inv_mem ha₁)) (Γ.inv_mem ha₂)

end

section

open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

theorem le_normalizer_sup_of_commutator_le {Y X E : Subgroup Γ}
    (hEX : E ≤ Subgroup.normalizer (X : Set Γ)) (hYE : ⁅Y, E⁆ ≤ X) :
    E ≤ Subgroup.normalizer ((Y ⊔ X : Subgroup Γ) : Set Γ) := by
  have key : ∀ e ∈ E, (Y ⊔ X).map (MulAut.conj e).toMonoidHom ≤ Y ⊔ X := by
    intro e he
    rw [Subgroup.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      have h1 : ⁅y, e⁆ ∈ X := hYE (Subgroup.commutator_mem_commutator hy he)
      have e1 : (MulAut.conj e).toMonoidHom y = ⁅y, e⁆⁻¹ * y := by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, commutatorElement_def]
        group
      rw [e1]
      exact mul_mem (Subgroup.mem_sup_right (inv_mem h1)) (Subgroup.mem_sup_left hy)
    · rintro _ ⟨x, hx, rfl⟩
      exact Subgroup.mem_sup_right ((Subgroup.mem_normalizer_iff.1 (hEX he) x).1 hx)
  intro e he
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => key e he ⟨x, hx, rfl⟩, fun hx => ?_⟩
  have h1 := key e⁻¹ (inv_mem he) ⟨_, hx, rfl⟩
  have e1 : (MulAut.conj e⁻¹).toMonoidHom (e * x * e⁻¹) = x := by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  rwa [e1] at h1

end

section

open scoped commutatorElement MatrixGroups
open Subgroup
variable {G : Type*} [Group G]

theorem commutator_sup_le_sup_commutator_of_le_normalizer {Q M : Subgroup G}
    (hMN : M ≤ normalizer (Q : Set G)) : ⁅Q ⊔ M, Q ⊔ M⁆ ≤ Q ⊔ ⁅M, M⁆ := by
  rw [Subgroup.commutator_le]
  intro g₁ hg₁ g₂ hg₂
  have hg₁' : g₁ ∈ ((Q ⊔ M : Subgroup G) : Set G) := hg₁
  have hg₂' : g₂ ∈ ((Q ⊔ M : Subgroup G) : Set G) := hg₂
  rw [coe_mul_of_right_le_normalizer_left Q M hMN] at hg₁' hg₂'
  obtain ⟨q₁, hq₁, m₁, hm₁, rfl⟩ := hg₁'
  obtain ⟨q₂, hq₂, m₂, hm₂, rfl⟩ := hg₂'
  have hc : ∀ {m q : G}, m ∈ M → q ∈ Q → m * q * m⁻¹ ∈ Q := fun hm hq =>
    (mem_normalizer_iff.1 (hMN hm) _).1 hq
  have e : ⁅q₁ * m₁, q₂ * m₂⁆ = q₁ * (m₁ * q₂ * m₁⁻¹) * ⁅m₁, m₂⁆ * (m₂ * q₁⁻¹ * m₂⁻¹) * q₂⁻¹ := by
    rw [commutatorElement_def, commutatorElement_def]
    group
  rw [e]
  refine mul_mem (mul_mem (mul_mem (mul_mem (mem_sup_left hq₁) (mem_sup_left (hc hm₁ hq₂)))
    (mem_sup_right (commutator_mem_commutator hm₁ hm₂)))
    (mem_sup_left (hc hm₂ (inv_mem hq₁)))) (mem_sup_left (inv_mem hq₂))

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_sup_le148 {M C A : Subgroup G} (hAM : A ≤ Subgroup.normalizer (M : Set G))
    (hCM : C ≤ Subgroup.normalizer (M : Set G))
    (hCA : C ≤ Subgroup.centralizer (A : Set G)) : ⁅M ⊔ C, A⁆ ≤ M := by
  rw [Subgroup.commutator_le]
  intro g hg a ha
  have hg' : g ∈ ((M : Set G) * (C : Set G)) := by
    rw [← Subgroup.coe_mul_of_right_le_normalizer_left M C hCM]
    exact hg
  obtain ⟨m, hm, k, hk, rfl⟩ := hg'
  have hka : k * a = a * k := (Subgroup.mem_centralizer_iff.mp (hCA hk) a ha).symm
  have key : ⁅m * k, a⁆ = m * (a * m⁻¹ * a⁻¹) := by
    rw [commutatorElement_def]
    calc m * k * a * (m * k)⁻¹ * a⁻¹ = m * (k * a) * k⁻¹ * m⁻¹ * a⁻¹ := by group
      _ = m * (a * k) * k⁻¹ * m⁻¹ * a⁻¹ := by rw [hka]
      _ = m * (a * m⁻¹ * a⁻¹) := by group
  rw [key]
  exact M.mul_mem hm ((Subgroup.mem_normalizer_iff.mp (hAM ha) _).mp (M.inv_mem hm))

end

section

variable {A : Type*} [Group A]

theorem isSolvable_subgroupOf (R H : Subgroup A) [Group.IsSolvable R] :
    Group.IsSolvable (R.subgroupOf H) :=
  Group.isSolvable_of_isSolvable_injective (f := H.subtype.subgroupComap R)
    (MonoidHom.subgroupComap_injective _ _ H.subtype_injective)

end

section

variable {A : Type*} {B : Type*} [Group A] [Group B]

theorem isSolvable_map_iff (f : A →* B) (hf : Function.Injective f) (H : Subgroup A) :
    Group.IsSolvable ↥(H.map f) ↔ Group.IsSolvable ↥H := by
  let e : ↥H ≃* ↥(H.map f) := H.equivMapOfInjective f hf
  constructor
  · intro h
    exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  · intro h
    exact Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective

end

section

variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem derivedSeries_succ_le (n : ℕ) :
    Subgroup.derivedSeries G (n + 1) ≤ Subgroup.derivedSeries G n :=
  Subgroup.derivedSeries_antitone G (Nat.le_succ n)

end

section

variable {H : Type*} {H' : Type*} [Group H] [Group H'] {ρ : H →* H'}

theorem isSolvable_comap_of_ker {N' : Subgroup H'} [Group.IsSolvable N']
    (hk : Group.IsSolvable ρ.ker) : Group.IsSolvable (N'.comap ρ) := by
  have hle : ρ.ker ≤ N'.comap ρ := fun x hx => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
    exact one_mem _
  refine Group.isSolvable_of_ker_le_range (Subgroup.inclusion hle) (ρ.subgroupComap N')
    fun x hx => ?_
  have hx1 : ρ (x : H) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  exact ⟨⟨x, MonoidHom.mem_ker.mpr hx1⟩, rfl⟩

end

section

variable {R : Type} [Group R]

theorem perfect_of_equiv_simple {D : Subgroup R} {R' : Type} [Group R'] [IsSimpleGroup R']
    (hna : ∃ a b : R', a * b ≠ b * a) (e : ↥D ≃* R') : ⁅D, D⁆ = D := by
  have : Group.IsPerfect R' :=
    TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative fun hc => by
      obtain ⟨a, b, hab⟩ := hna
      exact hab (isMulCommutative_iff.mp hc a b)
  have : Group.IsPerfect ↥D := Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  exact Subgroup.commutator_eq_self

end

section

universe u

lemma center_map_le_center_of_commutator_eq_bot {G : Type*} [Group G] {A B : Subgroup G}
    [B.Normal] (hsup : A ⊔ B = ⊤) (hcomm : ⁅A, B⁆ = ⊥) :
    (Subgroup.center ↥A).map A.subtype ≤ Subgroup.center G := by
  rintro _ ⟨z, hz, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ A ⊔ B := by rw [hsup]; exact Subgroup.mem_top g
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  have hza : a * (z : G) = (z : G) * a :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨a, ha⟩)
  have hzb : b * (z : G) = (z : G) * b :=
    Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm z.2) b hb
  calc (a * b) * (z : G) = a * (b * (z : G)) := by group
    _ = a * ((z : G) * b) := by rw [hzb]
    _ = (a * (z : G)) * b := by group
    _ = ((z : G) * a) * b := by rw [hza]
    _ = (z : G) * (a * b) := by group

open scoped commutatorElement Pointwise in
theorem commutator_le_of_sup_normalizer {G : Type*} [Group G]
    {T N : Subgroup G} (hTN : T ≤ Subgroup.normalizer (N : Set G))
    (hT : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) : ⁅T ⊔ N, T ⊔ N⁆ ≤ N := by
  have hconj : ∀ s ∈ T, ∀ m ∈ N, s * m * s⁻¹ ∈ N := fun s hs m hm =>
    (Subgroup.mem_normalizer_iff.1 (hTN hs) m).1 hm
  have hmul : ∀ x ∈ T ⊔ N, ∃ t ∈ T, ∃ n ∈ N, x = t * n := by
    intro x hx
    have hx' : x ∈ (T : Set G) * (N : Set G) := by
      rw [← Subgroup.coe_mul_of_left_le_normalizer_right T N hTN]
      exact hx
    obtain ⟨t, ht, n, hn, rfl⟩ := hx'
    exact ⟨t, ht, n, hn, rfl⟩
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨t, ht, n, hn, rfl⟩ := hmul x hx
  obtain ⟨t', ht', n', hn', rfl⟩ := hmul y hy
  have hn₁ : t'⁻¹ * n * t' ∈ N := by simpa using hconj t'⁻¹ (inv_mem ht') n hn
  have hn₂ : t' * n'⁻¹ * t'⁻¹ ∈ N := hconj t' ht' _ (inv_mem hn')
  have hinv : (t * t')⁻¹ = t⁻¹ * t'⁻¹ := by rw [hT t ht t' ht', mul_inv_rev]
  have key : ⁅t * n, t' * n'⁆ =
      ((t * t') * ((t'⁻¹ * n * t') * n' * n⁻¹) * (t * t')⁻¹) * (t' * n'⁻¹ * t'⁻¹) := by
    rw [commutatorElement_def, hinv]
    group
  rw [key]
  exact mul_mem (hconj _ (mul_mem ht ht') _ (mul_mem (mul_mem hn₁ hn') (inv_mem hn))) hn₂

open scoped commutatorElement in
open Subgroup in
theorem commutator_sup_central_eq {G : Type*} [Group G] {H Z : Subgroup G}
    (hZ : Z ≤ Subgroup.center G) : ⁅H ⊔ Z, H ⊔ Z⁆ = ⁅H, H⁆ := by
  refine le_antisymm ?_ (Subgroup.commutator_mono le_sup_left le_sup_left)
  have : Z.Normal :=
    ⟨fun z hz g => by
      have hc := Subgroup.mem_center_iff.mp (hZ hz) g
      rw [hc, mul_assoc, mul_inv_cancel, mul_one]
      exact hz⟩
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨h1, h1H, z1, z1Z, rfl⟩ :=
    Subgroup.mem_sup_of_normal_right (s := H) (t := Z) |>.mp hx
  obtain ⟨h2, h2H, z2, z2Z, rfl⟩ :=
    Subgroup.mem_sup_of_normal_right (s := H) (t := Z) |>.mp hy
  have hz1c : z1 ∈ Subgroup.center G := hZ z1Z
  have hz2c : z2 ∈ Subgroup.center G := hZ z2Z
  have h1' : ⁅z1, h2 * z2⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz1c _).symm
  have h2' : ⁅h1, z2⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz2c h1)
  have e1 : ⁅h1 * z1, h2 * z2⁆ = ⁅h1, h2 * z2⁆ := by
    rw [commutatorElement_mul_left_eq_conj_mul, h1']
    group
  have e2 : ⁅h1, h2 * z2⁆ = ⁅h1, h2⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj, h2']
    group
  rw [e1, e2]
  exact Subgroup.commutator_mem_commutator h1H h2H

lemma commutator_sup_le_of_le_center {G : Type*} [Group G] {J K : Subgroup G}
    (hK : K ≤ Subgroup.center G) : ⁅J ⊔ K, J ⊔ K⁆ ≤ ⁅J, J⁆ := by
  have : K.Normal := ⟨fun k hk g => by
    have h := Subgroup.mem_center_iff.mp (hK hk) g
    rw [h]
    simpa using hk⟩
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨jx, hjx, kx, hkx, rfl⟩ := (Subgroup.mem_sup_of_normal_right (s := J) (t := K)).mp hx
  obtain ⟨jy, hjy, ky, hky, rfl⟩ := (Subgroup.mem_sup_of_normal_right (s := J) (t := K)).mp hy
  have hcx : ∀ z : G, kx * z * kx⁻¹ = z := by
    intro z
    rw [← Subgroup.mem_center_iff.mp (hK hkx) z]
    group
  have hcy : ∀ z : G, ky * z * ky⁻¹ = z := by
    intro z
    rw [← Subgroup.mem_center_iff.mp (hK hky) z]
    group
  convert Subgroup.commutator_mem_commutator hjx hjy using 1
  rw [commutatorElement_def, commutatorElement_def]
  rw [mul_inv_rev, mul_inv_rev]
  rw [show (jx * kx) * (jy * ky) * (kx⁻¹ * jx⁻¹) * (ky⁻¹ * jy⁻¹) =
      jx * (kx * (jy * ky) * kx⁻¹) * jx⁻¹ * ky⁻¹ * jy⁻¹ by group]
  rw [hcx]
  rw [show jx * (jy * ky) * jx⁻¹ * ky⁻¹ * jy⁻¹ =
      jx * jy * (ky * jx⁻¹ * ky⁻¹) * jy⁻¹ by group]
  rw [hcy]

theorem cyclic_automorphism_solvable (H : Type*) [Group H] [IsCyclic H] :
    Group.IsSolvable (MulAut H) :=
  Group.isSolvable_of_isSolvable_injective
    (f := (IsCyclic.mulAutMulEquiv H).toMonoidHom) (IsCyclic.mulAutMulEquiv H).injective

theorem eq_bot_of_commutator_eq_self_of_le {Y : Type*} [Group Y] {W Z : Subgroup Y} (hWZ : W ≤ Z)
    (hZ : Group.IsSolvable Z) (hW : ⁅W, W⁆ = W) : W = ⊥ := by
  have : Group.IsSolvable W :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hWZ)
      (Subgroup.inclusion_injective hWZ)
  by_contra hne
  have : Nontrivial W := (Subgroup.nontrivial_iff_ne_bot W).mpr hne
  have htop : commutator W = ⊤ := by
    apply Subgroup.map_injective W.subtype_injective
    rw [Subgroup.map_subtype_commutator, hW, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial W).ne htop

theorem exists_mulEquiv_sup_prod {X : Type*} [Group X] {V₁ V₂ : Subgroup X}
    (hs : IsSimpleGroup V₁) (hp : ⁅V₁, V₁⁆ = V₁) (hcomm : ⁅V₁, V₂⁆ = ⊥) :
    Nonempty (↥(V₁ ⊔ V₂) ≃* V₁ × V₂) := by
  have hc : ∀ a ∈ V₁, ∀ b ∈ V₂, Commute a b := fun a ha b hb => by
    have := Subgroup.commutator_mem_commutator ha hb
    rw [hcomm, Subgroup.mem_bot] at this
    exact commutatorElement_eq_one_iff_mul_comm.mp this
  have hbot : V₁ ⊓ V₂ = ⊥ := by
    have hN : ((V₁ ⊓ V₂).subgroupOf V₁).Normal := by
      refine ⟨fun n hn g => ?_⟩
      have hn2 : (n : X) ∈ V₂ := (Subgroup.mem_subgroupOf.mp hn).2
      have hcg : Commute (g : X) n := (hc g g.2 n hn2).symm.symm
      rw [Subgroup.mem_subgroupOf]
      have : (g : X) * n * (g : X)⁻¹ = n := by
        rw [hcg.eq, mul_assoc, mul_inv_cancel, mul_one]
      change (g : X) * (n : X) * (g : X)⁻¹ ∈ V₁ ⊓ V₂
      rw [this]
      exact Subgroup.mem_subgroupOf.mp hn
    rcases hs.eq_bot_or_eq_top_of_normal ((V₁ ⊓ V₂).subgroupOf V₁) with h | h
    · rw [eq_bot_iff]
      intro x hx
      have hx1 : x ∈ V₁ := hx.1
      have : (⟨x, hx1⟩ : V₁) ∈ (V₁ ⊓ V₂).subgroupOf V₁ := hx
      rw [h, Subgroup.mem_bot] at this
      rw [Subgroup.mem_bot]
      exact congrArg Subtype.val this
    · exfalso
      have hle : V₁ ≤ V₂ := fun x hx => by
        have : (⟨x, hx⟩ : V₁) ∈ (V₁ ⊓ V₂).subgroupOf V₁ := by rw [h]; trivial
        exact (Subgroup.mem_subgroupOf.mp this).2
      have h1 : ⁅V₁, V₁⁆ ≤ ⊥ := hcomm ▸ Subgroup.commutator_mono le_rfl hle
      rw [hp] at h1
      obtain ⟨a, b, hab⟩ := hs.exists_pair_ne
      have ha : (a : X) = 1 := Subgroup.mem_bot.mp (h1 a.2)
      have hb : (b : X) = 1 := Subgroup.mem_bot.mp (h1 b.2)
      exact hab (Subtype.ext (ha.trans hb.symm))
  let θ : V₁ × V₂ →* X := V₁.subtype.noncommCoprod V₂.subtype fun a b => hc a a.2 b b.2
  have hθ : Function.Injective θ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨a, b⟩ hab
    have h1 : (a : X) * b = 1 := hab
    have hb : (b : X) = (a : X)⁻¹ := (inv_eq_of_mul_eq_one_right h1).symm
    have hmem : (a : X) ∈ V₁ ⊓ V₂ := ⟨a.2, by
      have : (a : X)⁻¹ ∈ V₂ := hb ▸ b.2
      simpa using V₂.inv_mem this⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have ha1 : a = 1 := Subtype.ext hmem
    have hb1 : b = 1 := Subtype.ext (by rw [hb, hmem, inv_one]; rfl)
    rw [ha1, hb1]
    rfl
  have hrange : θ.range = V₁ ⊔ V₂ := by
    have := MonoidHom.noncommCoprod_range V₁.subtype V₂.subtype fun a b => hc a a.2 b b.2
    rwa [Subgroup.range_subtype, Subgroup.range_subtype] at this
  exact ⟨((MonoidHom.ofInjective hθ).trans (MulEquiv.subgroupCongr hrange)).symm⟩

theorem ggK1A_isSolvable_map {G R : Type} [Group G] [Group R] (π : G →* R)
    {H : Subgroup G} (hH : Group.IsSolvable ↥H) : Group.IsSolvable ↥(H.map π) := by
  have := hH
  exact Group.isSolvable_of_surjective (f := π.subgroupMap H) (π.subgroupMap_surjective H)

theorem ggQ2s08bc_center_eq_bot {K : Type} [Group K] (hS : IsSimpleGroup K)
    (hperf : commutator K = ⊤) : Subgroup.center K = ⊥ := by
  rcases hS.eq_bot_or_eq_top_of_normal (Subgroup.center K) with h | h
  · exact h
  · exfalso
    have hc : ∀ a b : K, a * b = b * a := fun a b =>
      Subgroup.mem_center_iff.mp (by rw [h]; exact Subgroup.mem_top b) a
    have : Group.IsSolvable K := Group.isSolvable_of_comm hc
    have := hS.toNontrivial
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial K).ne hperf

open scoped commutatorElement in
theorem ggTBJsudB_le_of_le_sup_center {G : Type*} [Group G] {P Q : Subgroup G}
    (hP : ⁅P, P⁆ = P) (h : P ≤ Q ⊔ Subgroup.center G) : P ≤ Q := by
  rw [← hP, Subgroup.commutator_le]
  intro g₁ hg₁ g₂ hg₂
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (h hg₁)
  obtain ⟨y', hy', z', hz', rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (h hg₂)
  have hzc : ∀ a : G, a * z = z * a := fun a => Subgroup.mem_center_iff.1 hz a
  have hzc' : ∀ a : G, a * z' = z' * a := fun a => Subgroup.mem_center_iff.1 hz' a
  have e : ⁅y * z, y' * z'⁆ = ⁅y, y'⁆ := by
    rw [commutatorElement_def, commutatorElement_def]
    calc y * z * (y' * z') * (y * z)⁻¹ * (y' * z')⁻¹
        = y * (z * (y' * z')) * z⁻¹ * y⁻¹ * (z'⁻¹ * y'⁻¹) := by group
      _ = y * ((y' * z') * z) * z⁻¹ * y⁻¹ * (z'⁻¹ * y'⁻¹) := by rw [← hzc (y' * z')]
      _ = y * (y' * z') * y⁻¹ * (z'⁻¹ * y'⁻¹) := by group
      _ = y * y' * (z' * y⁻¹) * (z'⁻¹ * y'⁻¹) := by group
      _ = y * y' * (y⁻¹ * z') * (z'⁻¹ * y'⁻¹) := by rw [← hzc' y⁻¹]
      _ = y * y' * y⁻¹ * y'⁻¹ := by group
  rw [e, commutatorElement_def]
  exact Q.mul_mem (Q.mul_mem (Q.mul_mem hy hy') (Q.inv_mem hy)) (Q.inv_mem hy')

theorem isSolvable_mulAut_congr {S S' : Type*} [Group S] [Group S'] (e : S ≃* S')
    (h : Group.IsSolvable (MulAut S')) : Group.IsSolvable (MulAut S) :=
  Group.isSolvable_of_isSolvable_injective (f := (MulAut.congr e).toMonoidHom)
    (MulAut.congr e).injective

theorem isSolvable_of_ker_le_center {G G' : Type*} [Group G] [Group G'] (π : G →* G')
    (hZ : π.ker ≤ Subgroup.center G) [Group.IsSolvable G'] : Group.IsSolvable G := by
  have : Group.IsSolvable ↥π.ker :=
    Group.isSolvable_of_comm fun a b => Subtype.ext (Subgroup.mem_center_iff.mp (hZ b.2) a)
  exact Group.isSolvable_of_ker_le_range π.ker.subtype π (by rw [Subgroup.range_subtype])

theorem isSolvable_of_mulEquiv_lifted {H K : Type} [Group H] [Group K] (f : H ≃* K)
    [Group.IsSolvable K] : Group.IsSolvable H :=
  Group.isSolvable_of_surjective (f := f.symm.toMonoidHom) f.symm.surjective

theorem isSolvable_pi {κ : Type} [Fintype κ] {H : κ → Type} [∀ j, Group (H j)]
    (hH : ∀ j, Group.IsSolvable (H j)) : Group.IsSolvable (∀ j, H j) := by
  classical
  choose n hn using fun j => (hH j).solvable
  refine ⟨Finset.univ.sup n, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  funext j
  have hle : Subgroup.derivedSeries (H j) (Finset.univ.sup n) ≤ Subgroup.derivedSeries (H j) (n j) :=
    Subgroup.derivedSeries_antitone (H j) (Finset.le_sup (Finset.mem_univ j))
  have hmap := Subgroup.map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom H j) (Finset.univ.sup n)
  have hxj : (Pi.evalMonoidHom H j) x ∈ Subgroup.derivedSeries (H j) (n j) :=
    hle (hmap ⟨x, hx, rfl⟩)
  rw [hn j, Subgroup.mem_bot] at hxj
  exact hxj

theorem isSolvable_quotient_of_eq' {A : Type*} [Group A] {X Y : Subgroup A} [X.Normal]
    [Y.Normal] (hXY : X = Y) (h : Group.IsSolvable (A ⧸ X)) : Group.IsSolvable (A ⧸ Y) := by
  subst hXY
  exact h

theorem k328dax_hom_trivial {G H : Type*} [Group G] [Group H] [Group.IsSolvable H]
    (hG : commutator G = ⊤) (f : G →* H) : f = 1 := by
  obtain ⟨m, hm⟩ := Group.IsSolvable.solvable (G := H)
  have hder : ∀ j, Subgroup.derivedSeries G j = ⊤ := fun j => by
    induction j with
    | zero => exact Subgroup.derivedSeries_zero G
    | succ j ih => rw [Subgroup.derivedSeries_succ, ih]; exact hG
  have h1 := Subgroup.map_derivedSeries_le_derivedSeries f m
  rw [hder m, hm] at h1
  ext g
  simpa using h1 ⟨g, Subgroup.mem_top g, rfl⟩

theorem ksm_solvable_comap_conj {X : Type} [Group X] (S : Subgroup (MulAut X))
    [Group.IsSolvable ↥S] : Group.IsSolvable ↥(S.comap (MulAut.conj : X →* MulAut X)) := by
  have hcent : ∀ x : X, MulAut.conj x = 1 → ∀ y : X, x * y = y * x := by
    intro x hx y
    have h1 := DFunLike.congr_fun hx y
    rw [MulAut.conj_apply, MulAut.one_apply] at h1
    exact mul_inv_eq_iff_eq_mul.1 h1
  let ψ : ↥(S.comap (MulAut.conj : X →* MulAut X)) →* ↥S :=
    ((MulAut.conj : X →* MulAut X).comp
      (S.comap (MulAut.conj : X →* MulAut X)).subtype).codRestrict S
      (fun x => Subgroup.mem_comap.1 x.2)
  have : Group.IsSolvable ↥ψ.ker := by
    apply Group.isSolvable_of_comm
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    have ha : MulAut.conj (a : ↥(S.comap (MulAut.conj : X →* MulAut X))).1 = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.1 a.2)
    exact hcent (a : ↥(S.comap (MulAut.conj : X →* MulAut X))).1 ha
      (b : ↥(S.comap (MulAut.conj : X →* MulAut X))).1
  exact Group.isSolvable_of_ker_le_range ψ.ker.subtype ψ
    (fun x hx => MonoidHom.mem_range.2 ⟨⟨x, hx⟩, rfl⟩)

theorem le_ker_of_perfect {G A : Type*} [Group G] [Group A] [Group.IsSolvable A] (φ : G →* A)
    {J : Subgroup G} (hJ : ⁅J, J⁆ = J) : J ≤ φ.ker := by
  have hle : ∀ n, J ≤ Subgroup.derivedSeries G n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ, ← hJ]
      exact Subgroup.commutator_mono ih ih
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := A)
  intro x hx
  have h1 : φ x ∈ Subgroup.derivedSeries A n :=
    Subgroup.map_derivedSeries_le_derivedSeries φ n (Subgroup.mem_map_of_mem φ (hle n hx))
  rw [hn, Subgroup.mem_bot] at h1
  exact h1

theorem le_map_derivedSeries {X Y : Type*} [Group X] [Group Y] (ψ : X →* Y) {R : Subgroup Y}
    (hR : R ≤ ψ.range) (hRp : ⁅R, R⁆ = R) (n : ℕ) : R ≤ (Subgroup.derivedSeries X n).map ψ := by
  induction n with
  | zero => rwa [Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map]
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator, ← hRp]
    exact Subgroup.commutator_mono ih ih

open scoped commutatorElement in
open Subgroup in
theorem le_of_perfect_le_sup_of_solvable {X : Type*} [Group X] {J C N : Subgroup X}
    (hJ : ⁅J, J⁆ = J) (hCN : C ≤ normalizer (N : Set X))
    (hC : Group.IsSolvable ↥C) (hJCN : J ≤ C ⊔ N) : J ≤ N := by
  by_contra hJN
  let _ : Group.IsSolvable ↥C := hC
  set M : Subgroup X := C ⊔ N with hM
  have hMN : M ≤ normalizer (N : Set X) := sup_le hCN le_normalizer
  have hNM : N ≤ M := le_sup_right
  have : (N.subgroupOf M).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hNM).mpr hMN
  set π := QuotientGroup.mk' (N.subgroupOf M) with hπ
  have hsurj : Function.Surjective (π.comp (Subgroup.inclusion (le_sup_left : C ≤ M))) := by
    intro q
    obtain ⟨⟨m, hm⟩, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf M) q
    have hm' := hm
    rw [hM, ← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right C N hCN] at hm'
    obtain ⟨c, hc, n, hn, rfl⟩ := hm'
    refine ⟨⟨c, hc⟩, ?_⟩
    rw [MonoidHom.comp_apply, hπ, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq]
    show ((Subgroup.inclusion le_sup_left ⟨c, hc⟩ : M)⁻¹ * ⟨c * n, hm⟩ : M) ∈ N.subgroupOf M
    rw [Subgroup.mem_subgroupOf]
    simpa using hn
  have hsol : Group.IsSolvable (↥M ⧸ N.subgroupOf M) :=
    Group.isSolvable_of_surjective hsurj
  have hJM : J ≤ M := by
    rw [hM]
    exact hJCN
  set ψ := π.comp (Subgroup.inclusion hJM) with hψ
  have : Group.IsPerfect ↥J := Subgroup.isPerfect_iff.mpr hJ
  have hperf : Group.IsPerfect ψ.range := Group.IsPerfect.range ψ
  have hsolr : Group.IsSolvable ψ.range := inferInstance
  have hsub : Subsingleton ψ.range := by
    by_contra hn
    rw [not_subsingleton_iff_nontrivial] at hn
    have : Nontrivial ψ.range := hn
    exact Group.IsPerfect.not_isSolvable (G := ψ.range) hsolr
  have hJN' : J ≤ N := by
    intro x hx
    have h1 : ψ ⟨x, hx⟩ = 1 := by
      have := Subsingleton.elim (⟨ψ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩ : ψ.range) 1
      exact congrArg Subtype.val this
    rw [hψ, MonoidHom.comp_apply, hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf] at h1
    exact h1
  exact hJN hJN'

theorem le_of_perfect_of_two_quotient {G : Type*} [Group G] [Finite G] {L N : Subgroup G}
    (hL : ⁅L, L⁆ = L) (hLN : L ≤ Subgroup.normalizer (N : Set G))
    (h2 : ∀ y ∈ L, ∃ k : ℕ, y ^ 2 ^ k ∈ N) : L ≤ N := by
  have : Group.IsPerfect L := Subgroup.isPerfect_iff.mpr hL
  have hMn : ((L ⊓ N).subgroupOf L).Normal := by
    rw [Subgroup.normal_subgroupOf_iff inf_le_left]
    intro h k hh hk
    exact ⟨L.mul_mem (L.mul_mem hk hh.1) (L.inv_mem hk),
      (Subgroup.mem_normalizer_iff.mp (hLN hk) h).mp hh.2⟩
  have hQ2 : IsPGroup 2 (L ⧸ (L ⊓ N).subgroupOf L) := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := h2 (y : G) y.2
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨(y ^ 2 ^ k).2, by simpa using hk⟩
  have : Group.IsPerfect (L ⧸ (L ⊓ N).subgroupOf L) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  have hQs : Subsingleton (L ⧸ (L ⊓ N).subgroupOf L) := by
    by_contra hns
    have : Nontrivial (L ⧸ (L ⊓ N).subgroupOf L) := not_subsingleton_iff_nontrivial.mp hns
    exact Group.IsPerfect.not_isNilpotent _ (IsPGroup.isNilpotent hQ2)
  exact (Subgroup.subgroupOf_eq_top.mp (QuotientGroup.subsingleton_iff.mp hQs)).trans inf_le_right

theorem map_eq_one_of_commutator_eq_top {P S : Type*} [Group P] [Group S] [Group.IsSolvable S]
    (hP : commutator P = ⊤) (φ : P →* S) (x : P) : φ x = 1 := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := S)
  have hder : ∀ m, Subgroup.derivedSeries P m = ⊤ := by
    intro m
    induction m with
    | zero => exact Subgroup.derivedSeries_zero P
    | succ m ih => rw [Subgroup.derivedSeries_succ, ih, ← commutator_def, hP]
  have hx : φ x ∈ (Subgroup.derivedSeries P n).map φ := ⟨x, by rw [hder]; trivial, rfl⟩
  have := Subgroup.map_derivedSeries_le_derivedSeries φ n hx
  rwa [hn, Subgroup.mem_bot] at this

theorem oaG_viaEmbedding_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) σ) (Fin.castSucc i) =
      Fin.castSucc (σ i) := by
  rw [Equiv.Perm.viaEmbeddingHom_apply]
  exact Equiv.Perm.viaEmbedding_apply σ Fin.castSuccEmb i

lemma pel_eq_one_of_solvable_perfect {D : Type*} [Group D] [Group.IsSolvable D]
    (hD : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤) (d : D) : d = 1 := by
  have hder : ∀ n : ℕ, Subgroup.derivedSeries D n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Subgroup.derivedSeries_succ, ih, hD]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Subgroup.derivedSeries D n = ⊥ := Group.IsSolvable.solvable
  have htb : (⊤ : Subgroup D) = ⊥ := by rw [← hder n, hn]
  have hd : d ∈ (⊥ : Subgroup D) := by
    rw [← htb]
    exact Subgroup.mem_top d
  exact Subgroup.mem_bot.mp hd

theorem perfect_eq_bot_of_le {G : Type*} [Group G] {A P : Subgroup G}
    (hA : Group.IsSolvable A) (hP : ⁅P, P⁆ = P) (hPA : P ≤ A) : P = ⊥ := by
  have : Group.IsPerfect P := Subgroup.isPerfect_iff.mpr hP
  have : Group.IsSolvable P :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hPA)
  rcases subsingleton_or_nontrivial P with h | h
  · exact Subgroup.eq_bot_of_subsingleton P
  · exact absurd ‹Group.IsSolvable P› (Group.IsPerfect.not_isSolvable P)

theorem perfect_le_of_quotient_solvable {H : Type*} [Group H] {M P : Subgroup H} [M.Normal]
    (hq : Group.IsSolvable (H ⧸ M)) (hP : ⁅P, P⁆ = P) : P ≤ M := by
  set π := QuotientGroup.mk' M with hπ
  have h1 : ⁅P.map π, P.map π⁆ = P.map π := by
    rw [← Subgroup.map_commutator, hP]
  have hPs : Group.IsSolvable ↥(P.map π) := inferInstance
  have : Group.IsPerfect ↥(P.map π) := Subgroup.isPerfect_iff.2 h1
  have h3 : P.map π = ⊥ := by
    by_contra hne
    have : Nontrivial ↥(P.map π) := (Subgroup.nontrivial_iff_ne_bot _).2 hne
    exact Group.IsPerfect.not_isSolvable ↥(P.map π) hPs
  intro g hg
  have : π g ∈ P.map π := ⟨g, hg, rfl⟩
  rw [h3, Subgroup.mem_bot] at this
  exact (QuotientGroup.eq_one_iff g).1 this

open scoped Pointwise commutatorElement in
theorem qd46_le_normalizer_commutator {G₀ : Type*} [Group G₀] [Finite G₀]
    (H₁ H₂ : Subgroup G₀) : H₂ ≤ Subgroup.normalizer ((⁅H₁, H₂⁆ : Subgroup G₀) : Set G₀) := by
  intro t ht
  apply Subgroup.mem_normalizer_fintype
  intro x hx
  have key : ⁅H₁, H₂⁆ ≤ (⁅H₁, H₂⁆ : Subgroup G₀).comap (MulAut.conj t).toMonoidHom := by
    rw [Subgroup.commutator_le]
    intro h hh k hk
    change t * ⁅h, k⁆ * t⁻¹ ∈ ⁅H₁, H₂⁆
    have e : t * ⁅h, k⁆ * t⁻¹ = ⁅h, t⁆⁻¹ * ⁅h, t * k⁆ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator hh ht))
      (Subgroup.commutator_mem_commutator hh (H₂.mul_mem ht hk))
  exact key hx

theorem top_eq_bot_of_isSolvable_of_commutator_eq_top {K : Type*} [Group K] (hsol : Group.IsSolvable K)
    (htop : commutator K = ⊤) : (⊤ : Subgroup K) = ⊥ := by
  obtain ⟨n, hn⟩ := (Group.isSolvable_def K).mp hsol
  have hall : ∀ m, Subgroup.derivedSeries K m = ⊤ := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Subgroup.derivedSeries_succ, ih, ← commutator_def, htop]
  rw [← hall n, hn]

section

open Subgroup
variable {G : Type*} [Group G] [Finite G] {M : Subgroup G}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
omit [Finite G] in
theorem isSolvable_commutator_self {M : Subgroup G} (h : Group.IsSolvable M) :
    Group.IsSolvable (⁅M, M⁆ : Subgroup G) := by
  have := h
  exact Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective (Subgroup.commutator_le_self M))

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

open scoped Pointwise in
omit [Finite G] in
theorem isSolvable_sup_of_isSolvable_normalizing {K O : Subgroup G} (hK : Group.IsSolvable K)
    (hO : Group.IsSolvable O) (hKO : K ≤ normalizer (O : Set G)) :
    Group.IsSolvable (K ⊔ O : Subgroup G) := by
  set W := K ⊔ O
  have hWO : W ≤ normalizer (O : Set G) := sup_le hKO Subgroup.le_normalizer
  have hOn : (O.subgroupOf W).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (le_sup_right : O ≤ W)).mpr hWO
  have hOW : Group.IsSolvable (O.subgroupOf W) := Group.isSolvable_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe (le_sup_right : O ≤ W)).symm.toMonoidHom)
    (MulEquiv.surjective _)
  have hq : Group.IsSolvable (W ⧸ O.subgroupOf W) := by
    refine Group.isSolvable_of_surjective
      (f := (QuotientGroup.mk' (O.subgroupOf W)).comp (Subgroup.inclusion le_sup_left)) ?_
    intro q
    induction q using QuotientGroup.induction_on with
    | H w =>
      have hw : (w : G) ∈ (K : Set G) * (O : Set G) := by
        rw [← Subgroup.coe_mul_of_left_le_normalizer_right K O hKO]
        exact w.2
      obtain ⟨a, ha, x, hx, hax⟩ := hw
      refine ⟨⟨a, ha⟩, ?_⟩
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
      refine Subgroup.mem_subgroupOf.mpr ?_
      change a⁻¹ * (w : G) ∈ O
      rw [← hax, inv_mul_cancel_left]
      exact hx
  exact Group.isSolvable_of_ker_le_range (O.subgroupOf W).subtype
    (QuotientGroup.mk' (O.subgroupOf W)) (by
      intro x hx
      rw [MonoidHom.mem_ker, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
      exact ⟨⟨x, hx⟩, rfl⟩)

end

section

open scoped commutatorElement
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem w16f_commutator_sup_sup_self {A B : Subgroup (MulAut W)}
    (hA : ⁅A, A⁆ = A) (hB : ⁅B, B⁆ = B) : ⁅A ⊔ B, A ⊔ B⁆ = A ⊔ B := by
  refine le_antisymm (Subgroup.commutator_le_of_le le_rfl le_rfl) (sup_le ?_ ?_)
  · calc A = ⁅A, A⁆ := hA.symm
      _ ≤ ⁅A ⊔ B, A ⊔ B⁆ := Subgroup.commutator_mono le_sup_left le_sup_left
  · calc B = ⁅B, B⁆ := hB.symm
      _ ≤ ⁅A ⊔ B, A ⊔ B⁆ := Subgroup.commutator_mono le_sup_right le_sup_right

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem res1U3T_commutator_le_of_decomp {R A K : Subgroup G}
    (hdec : R ≤ ⁅R, A⁆ ⊔ R ⊓ Subgroup.centralizer (A : Set G))
    (hKR : K ≤ R) (hKn : ∀ x ∈ R, ∀ k ∈ K, x * k * x⁻¹ ∈ K) (hRA : ⁅R, A⁆ ≤ K)
    (hCC : ∀ s ∈ R ⊓ Subgroup.centralizer (A : Set G), ∀ t ∈ R ⊓ Subgroup.centralizer (A : Set G),
      ⁅s, t⁆ ∈ K) :
    ⁅R, R⁆ ≤ K := by
  let cen : Set G → Subgroup G := fun T =>
    { carrier := {y | y ∈ R ∧ ∀ t ∈ T, ⁅t, y⁆ ∈ K}
      mul_mem' := fun {y₁ y₂} h₁ h₂ => ⟨R.mul_mem h₁.1 h₂.1, fun t ht => by
        have e : ⁅t, y₁ * y₂⁆ = ⁅t, y₁⁆ * (y₁ * ⁅t, y₂⁆ * y₁⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [e]
        exact K.mul_mem (h₁.2 t ht) (hKn y₁ h₁.1 _ (h₂.2 t ht))⟩
      one_mem' := ⟨R.one_mem, fun t _ => by simp⟩
      inv_mem' := fun {y} h => ⟨R.inv_mem h.1, fun t ht => by
        have e : ⁅t, y⁻¹⁆ = y⁻¹ * ⁅t, y⁆⁻¹ * y⁻¹⁻¹ := by
          simp only [commutatorElement_def]; group
        rw [e]
        exact hKn y⁻¹ (R.inv_mem h.1) _ (K.inv_mem (h.2 t ht))⟩ }
  have hRAcen : ∀ T : Set G, T ⊆ R → ⁅R, A⁆ ≤ cen T := by
    intro T hT u hu
    refine ⟨hKR (hRA hu), fun t ht => ?_⟩
    rw [commutatorElement_def]
    exact K.mul_mem (hKn t (hT ht) u (hRA hu)) (K.inv_mem (hRA hu))
  have hstageA : ∀ s ∈ R ⊓ Subgroup.centralizer (A : Set G), ∀ y ∈ R, ⁅s, y⁆ ∈ K := by
    intro s hs y hy
    have hle : R ≤ cen {s} := hdec.trans (sup_le (hRAcen {s} (by
        rintro _ rfl; exact hs.1)) (fun u hu => ⟨hu.1, fun t ht => by
          rw [Set.mem_singleton_iff.mp ht]; exact hCC s hs u hu⟩))
    exact (hle hy).2 s rfl
  have hle : R ≤ cen (R : Set G) := hdec.trans (sup_le (hRAcen (R : Set G) le_rfl)
    (fun s hs => ⟨hs.1, fun t ht => by
      have h := K.inv_mem (hstageA s hs t ht)
      rwa [commutatorElement_inv] at h⟩))
  rw [Subgroup.commutator_le]
  intro x hx y hy
  exact (hle hy).2 x hx

end

section

open scoped commutatorElement
variable {W : Type} [Group W]

theorem mcltf_commutator_eq_self (L : Subgroup W) [IsSimpleGroup L]
    (hna : ∃ a b : L, a * b ≠ b * a) : ⁅L, L⁆ = L := by
  rw [← Subgroup.isPerfect_iff, Group.isPerfect_def]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator L) with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hna
    have hc : ⁅a, b⁆ ∈ commutator L := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
    exact hab hc
  · exact h

end

section

variable {E : Type u} [Group E]

theorem derivedSeries_subgroup_le (A : Subgroup E) (r : ℕ) :
    (Subgroup.derivedSeries A r).map A.subtype ≤ Subgroup.derivedSeries E r :=
  Subgroup.map_derivedSeries_le_derivedSeries A.subtype r

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.GLTheoremA.T123CB

public theorem exists_isPerfect_ne_bot {G : Type*} [Group G] [Finite G]
    (h : ¬ Group.IsSolvable G) : ∃ D : Subgroup G, Group.IsPerfect ↥D ∧ D ≠ ⊥ := by
  obtain ⟨k, hk⟩ := exists_derivedSeries_succ_eq G
  refine ⟨Subgroup.derivedSeries G k, ?_, fun hbot => h ⟨⟨k, hbot⟩⟩⟩
  rw [Subgroup.isPerfect_iff, ← Subgroup.derivedSeries_succ, hk]

end CFSG.LocalAnalysis.GLTheoremA.T123CB

namespace CFSG.HardMathSupport.Dickson.Sec6.OrthBlocks
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem isSolvable_iSup_of_commute {ι : Type*} [Finite ι] (H : ι → Subgroup G)
    (hcomm : Pairwise fun i j : ι => ∀ x y : G, x ∈ H i → y ∈ H j → Commute x y)
    (hsol : ∀ i, Group.IsSolvable ↥(H i)) : Group.IsSolvable ↥(⨆ i, H i) := by
  classical
  cases nonempty_fintype ι
  have := hsol
  have : Group.IsSolvable (∀ i, ↥(H i)) := isSolvable_pi_of_finite
  have h1 : Group.IsSolvable ↥(Subgroup.noncommPiCoprod hcomm).range :=
    Group.isSolvable_of_surjective (Subgroup.noncommPiCoprod hcomm).rangeRestrict_surjective
  rwa [Subgroup.noncommPiCoprod_range] at h1

end CFSG.HardMathSupport.Dickson.Sec6.OrthBlocks
