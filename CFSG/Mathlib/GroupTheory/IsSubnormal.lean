module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.Order.CompletePartialOrder
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Init.WF
public import TauCeti.GroupTheory.DerivedCentralQuotient

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.IsSubnormal`

Lemmas about notions from `Mathlib.GroupTheory.IsSubnormal` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

open Subgroup in
theorem center_eq_bot_of_isSimpleGroup' {X : Type*} [Group X] (hX : IsSimpleGroup X)
    (hna : ¬ ∀ a b : X, a * b = b * a) : center X = ⊥ := by
  rcases hX.eq_bot_or_eq_top_of_normal (center X) with h | h
  · exact h
  · exfalso
    apply hna
    intro a b
    exact (mem_center_iff.1 (h ▸ mem_top a : a ∈ center X) b).symm

theorem center_eq_bot_of_ne {A : Type*} [Group A] [IsSimpleGroup A] {x y : A}
    (hxy : x * y ≠ y * x) : Subgroup.center A = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center A) with h | h
  · exact h
  · exact absurd (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top x) y).symm hxy

theorem center_eq_bot_of_simple_nonabelian' {G : Type} [Group G] [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) :
    Subgroup.center G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
  · exact h
  · exfalso
    apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center G := by
      rw [h]
      exact Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.1 ha b).symm

theorem center_eq_bot_of_simple_noncomm {Y : Type} [Group Y] [IsSimpleGroup Y] (hY : ¬ ∀ a b : Y, a * b = b * a) :
    Subgroup.center Y = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Y) with h | h
  · exact h
  · exfalso
    apply hY
    intro a b
    have ha : a ∈ Subgroup.center Y := h ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.mp ha b).symm

open Subgroup in
theorem centralizer_ne_top_of_ne_bot {G : Type*} [Group G] (hG : IsSimpleGroup G)
    (hnonab : ∃ a b : G, a * b ≠ b * a) {X : Subgroup G} (hX : X ≠ ⊥) :
    centralizer (X : Set G) ≠ ⊤ := by
  intro htop
  obtain ⟨a, b, hab⟩ := hnonab
  apply hX
  rcases hG.eq_bot_or_eq_top_of_normal (center G) with hZ | hZ
  · rw [eq_bot_iff, ← hZ]
    intro x hx
    rw [mem_center_iff]
    intro g
    exact (mem_centralizer_iff.mp (htop ▸ mem_top g) x hx).symm
  · exact absurd (mem_center_iff.mp (hZ ▸ mem_top b) a) hab

theorem centralizer_top_eq_bot {J : Type} [Group J] [IsSimpleGroup J] (hnab : ∃ a b : J, a * b ≠ b * a) :
    Subgroup.centralizer ((⊤ : Subgroup J) : Set J) = ⊥ := by
  rw [Subgroup.coe_top, Subgroup.centralizer_univ]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center J) with h | h
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := hnab
    have hb : b ∈ Subgroup.center J := h ▸ Subgroup.mem_top b
    exact hab (Subgroup.mem_center_iff.1 hb a)

theorem eq_bot_or_eq_top_of_isSubnormal {Q : Type*} [Group Q] [IsSimpleGroup Q] {J : Subgroup Q}
    (hJ : J.IsSubnormal) : J = ⊥ ∨ J = ⊤ := by
  induction hJ with
  | top => exact Or.inr rfl
  | step lower upper hle hup hnorm ih =>
    rcases ih with h | h
    · left
      exact eq_bot_iff.2 (h ▸ hle)
    · rw [h] at hnorm
      have hN : lower.Normal := ⟨fun n hn g => by
        have h1 : (⟨n, trivial⟩ : ↥(⊤ : Subgroup Q)) ∈ lower.subgroupOf ⊤ := hn
        exact hnorm.conj_mem _ h1 ⟨g, trivial⟩⟩
      exact IsSimpleGroup.eq_bot_or_eq_top_of_normal lower

theorem eq_one_of_mem_center_of_simple {G : Type*} [Group G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) {z : G} (hz : z ∈ Subgroup.center G) : z = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
  · rwa [h, Subgroup.mem_bot] at hz
  · obtain ⟨a, b, hab⟩ := hnonab
    have ha : a ∈ Subgroup.center G := by rw [h]; exact Subgroup.mem_top a
    exact absurd ((Subgroup.mem_center_iff.mp ha b).symm) hab

theorem isSimpleGroup_of_center_eq_bot {G : Type*} [Group G]
    [IsSimpleGroup (G ⧸ Subgroup.center G)] (h : Subgroup.center G = ⊥) : IsSimpleGroup G :=
  ((QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot).symm.isSimpleGroup

theorem isSubnormal_comap {H X : Type*} [Group H] [Group X] (α : H →* X) {B : Subgroup X}
    (hB : B.IsSubnormal) : (B.comap α).IsSubnormal := by
  exact Subgroup.IsSubnormal.comap α hB

theorem isSubnormal_map_of_normal_range {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (hfn : f.range.Normal) {H : Subgroup G} (hH : H.IsSubnormal) : (H.map f).IsSubnormal := by
  have h1 : H.map f ≤ f.range := Subgroup.map_le_range f H
  have h2 : ((H.map f).subgroupOf f.range).IsSubnormal := by
    have : (H.map f).subgroupOf f.range = H.map f.rangeRestrict := by
      ext ⟨x, hx⟩
      obtain ⟨g, rfl⟩ := hx
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map]
      constructor
      · rintro ⟨h, hh, hf⟩
        exact ⟨h, hh, Subtype.ext hf⟩
      · rintro ⟨h, hh, hf⟩
        exact ⟨h, hh, congrArg Subtype.val hf⟩
    rw [this]
    exact hH.map f.rangeRestrict_surjective
  exact Subgroup.IsSubnormal.trans h1 h2 hfn.isSubnormal

theorem isSubnormal_map_subgroupOf {A B : Type*} [Group A] [Group B] (f : A →* B)
    {V S : Subgroup A} (hSV : S ≤ V) (hsub : (S.subgroupOf V).IsSubnormal) :
    ((S.map f).subgroupOf (V.map f)).IsSubnormal := by
  have hsurj := f.subgroupMap_surjective V
  have h1 := hsub.map hsurj
  have h2 : (S.subgroupOf V).map (f.subgroupMap V) = (S.map f).subgroupOf (V.map f) := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hvS, hvz⟩
      refine ⟨⟨v, hSV hvS⟩, hvS, ?_⟩
      exact Subtype.ext hvz
  rwa [h2] at h1

theorem isSubnormal_of_chain {G : Type*} [Group G] {J M₁ M₂ : Subgroup G} (hJM : J ≤ M₁)
    (hJ : ∀ x ∈ M₁, ∀ y ∈ J, x * y * x⁻¹ ∈ J) (hM : ∀ x ∈ M₂, ∀ y ∈ M₁, x * y * x⁻¹ ∈ M₁) :
    (J.subgroupOf M₂).IsSubnormal := by
  refine Subgroup.IsSubnormal.step (J.subgroupOf M₂) (M₁.subgroupOf M₂) ?_ ?_ ?_
  · intro x hx
    exact hJM hx
  · refine Subgroup.Normal.isSubnormal ⟨fun n hn g => ?_⟩
    exact hM g g.2 n hn
  · refine ⟨fun n hn g => ?_⟩
    exact hJ g g.2 n hn

theorem isSubnormal_subgroupOf_map {G H : Type*} [Group G] [Group H] (f : G →* H)
    {I C : Subgroup G} (hIC : I ≤ C) (h : (I.subgroupOf C).IsSubnormal) :
    ((I.map f).subgroupOf (C.map f)).IsSubnormal := by
  have h1 := h.map (f.subgroupMap_surjective C)
  have h2 : (I.subgroupOf C).map (f.subgroupMap C) = (I.map f).subgroupOf (C.map f) := by
    ext ⟨n, hn⟩
    constructor
    · rintro ⟨⟨g, hgC⟩, hg, hgn⟩
      exact ⟨g, hg, congrArg Subtype.val hgn⟩
    · rintro ⟨g, hgI, rfl⟩
      exact ⟨⟨g, hIC hgI⟩, hgI, Subtype.ext rfl⟩
  rwa [h2] at h1

theorem isSubnormal_subgroupOf_of_normal {Y : Type*} [Group Y] {H R D : Subgroup Y} (hHR : H ≤ R)
    (hRD : R ≤ D) (hsub : (H.subgroupOf R).IsSubnormal) (hN : (R.subgroupOf D).Normal) :
    (H.subgroupOf D).IsSubnormal := by
  have hle : H.subgroupOf D ≤ R.subgroupOf D := fun x hx => hHR hx
  refine Subgroup.IsSubnormal.trans hle ?_ hN.isSubnormal
  let e : ↥R ≃* ↥(R.subgroupOf D) := (Subgroup.subgroupOfEquivOfLe hRD).symm
  have h2 := hsub.map (f := e.toMonoidHom) e.surjective
  convert h2 using 1
  ext ⟨⟨x, hxD⟩, hxR⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · intro hxH
    refine ⟨⟨x, hxR⟩, ?_, rfl⟩
    exact hxH
  · rintro ⟨⟨y, hyR⟩, hy, hyx⟩
    have : y = x := congrArg (fun q : ↥(R.subgroupOf D) => ((q : ↥D) : Y)) hyx
    subst this
    exact hy

theorem isSubnormal_subgroupOf_of_normal' {G : Type} [Group G] {K N M : Subgroup G} (hKN : K ≤ N)
    (hK : (K.subgroupOf N).Normal) (hN : (N.subgroupOf M).IsSubnormal) :
    (K.subgroupOf M).IsSubnormal := by
  refine Subgroup.IsSubnormal.trans (H := K.subgroupOf M) (K := N.subgroupOf M)
    (fun x hx => hKN hx) ?_ hN
  refine Subgroup.Normal.isSubnormal ⟨fun x hx y => ?_⟩
  have hx' : ((x : ↥M) : G) ∈ K := hx
  have hxN : ((x : ↥M) : G) ∈ N := hKN hx'
  have hyN : ((y : ↥M) : G) ∈ N := y.2
  exact hK.conj_mem ⟨((x : ↥M) : G), hxN⟩ hx' ⟨((y : ↥M) : G), hyN⟩

theorem isSubnormal_subgroupOf_of_normal_chain {G : Type*} [Group G] {D M X : Subgroup G}
    (hDM : D ≤ M) (hMX : M ≤ X) (hD : (D.subgroupOf M).Normal) (hM : (M.subgroupOf X).Normal) :
    (D.subgroupOf X).IsSubnormal := by
  have hDX : D.subgroupOf X ≤ M.subgroupOf X := fun x hx => hDM hx
  refine Subgroup.IsSubnormal.trans hDX ?_ hM.isSubnormal
  let e := Subgroup.subgroupOfEquivOfLe hMX
  have heq : (D.subgroupOf X).subgroupOf (M.subgroupOf X) =
      (D.subgroupOf M).comap e.toMonoidHom := by
    ext x
    rfl
  rw [heq]
  exact (hD.comap e.toMonoidHom).isSubnormal

theorem isSubnormal_subgroupOf_sub {G : Type} [Group G] {W M X : Subgroup G}
    (hMW : M ≤ W) (h : (X.subgroupOf M).IsSubnormal) :
    ((X.subgroupOf W).subgroupOf (M.subgroupOf W)).IsSubnormal := by
  have heq : (X.subgroupOf M).comap (Subgroup.subgroupOfEquivOfLe hMW).toMonoidHom =
      (X.subgroupOf W).subgroupOf (M.subgroupOf W) := by
    ext z
    rfl
  rw [← heq]
  exact h.comap _

theorem ker_eq_center_of_simple {K X : Type} [Group K] [Group X] [IsSimpleGroup X]
    (hna : ∃ a b : X, a * b ≠ b * a) (ψ : K →* X) (hψ : Function.Surjective ψ)
    (hker : ψ.ker ≤ Subgroup.center K) : ψ.ker = Subgroup.center K := by
  refine le_antisymm hker fun z hz => ?_
  have hcen : ψ z ∈ Subgroup.center X := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨k, rfl⟩ := hψ g
    rw [← map_mul, ← map_mul]
    exact congrArg ψ (Subgroup.mem_center_iff.mp hz k)
  have hbot : Subgroup.center X = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center X) with h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := hna
      exact hab (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a)
  rw [hbot, Subgroup.mem_bot] at hcen
  exact hcen

open Subgroup in
theorem nonabelian_of_centralizer_eq_bot {K : Type} [Group K] (S : Subgroup K)
    [IsSimpleGroup ↥S] (hC : centralizer (S : Set K) = ⊥) : ∃ a b : ↥S, a * b ≠ b * a := by
  by_contra h
  push Not at h
  have hS : S = ⊥ := by
    rw [eq_bot_iff, ← hC]
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact congrArg Subtype.val (h ⟨y, hy⟩ ⟨x, hx⟩)
  obtain ⟨a, ha⟩ := exists_ne (1 : ↥S)
  have : (a : K) ∈ (⊥ : Subgroup K) := hS ▸ a.2
  exact ha (Subtype.ext (by simpa using this))

theorem not_subset_center_of_ne_one {G : Type} [Group G] [IsSimpleGroup G]
    (hnab : ∃ a b : G, a * b ≠ b * a) {z : G} (hz : z ≠ 1) :
    ¬ ({z} : Set G) ⊆ Subgroup.center G := by
  intro h
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h0 | h1
  · exact hz (by simpa [h0] using h (Set.mem_singleton z))
  · obtain ⟨a, b, hab⟩ := hnab
    have ha : a ∈ Subgroup.center G := by rw [h1]; trivial
    exact hab (Subgroup.mem_center_iff.mp ha b).symm

theorem subgroupOf_isSubnormal_of_le {Z : Type*} [Group Z] {H A B : Subgroup Z} (hAB : A ≤ B)
    (h : (H.subgroupOf B).IsSubnormal) : (H.subgroupOf A).IsSubnormal := by
  have h1 := h.comap (Subgroup.inclusion hAB)
  have h2 : (H.subgroupOf B).comap (Subgroup.inclusion hAB) = H.subgroupOf A := by
    ext a
    simp [Subgroup.mem_subgroupOf]
  rwa [h2] at h1

section

open Subgroup
variable {G : Type*} [Group G]

theorem isSubnormal_subgroupOf_of_le_normalizer {A B : Subgroup G} (hAB : A ≤ B)
    (hBN : B ≤ normalizer (A : Set G)) : (A.subgroupOf B).IsSubnormal :=
  ((normal_subgroupOf_iff_le_normalizer hAB).mpr hBN).isSubnormal

end

section

open Subgroup
variable {G : Type} [Group G]

theorem center_eq_bot_of_simple' (hG : IsSimpleGroup G)
    (hna : ∃ a b : G, a * b ≠ b * a) : center G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) with h | h
  · exact h
  · obtain ⟨a, b, hab⟩ := hna
    exact absurd (mem_center_iff.mp (h ▸ mem_top a : a ∈ center G) b).symm hab

theorem centralizer_ne_top [IsSimpleGroup G] (hnab : ∃ a b : G, a * b ≠ b * a) {ρ : G}
    (hρ : ρ ≠ 1) : centralizer ({ρ} : Set G) ≠ ⊤ := by
  intro h
  have hcen : ρ ∈ center G := by
    rw [mem_center_iff]
    intro g
    exact mem_centralizer_singleton_iff.1 (h ▸ mem_top g)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) with h0 | h0
  · exact hρ (mem_bot.1 (h0 ▸ hcen))
  · obtain ⟨a, b, hab⟩ := hnab
    exact hab (mem_center_iff.1 (h0 ▸ mem_top b) a)

end

section

open scoped Classical Pointwise
open scoped commutatorElement
variable {A : Type u} [Group A]

theorem quotient_involution_central_of_factorization
    (O : Subgroup A) [O.Normal] (x : A)
    (hfactor : O ⊔ Subgroup.centralizer {x} = ⊤) :
    (QuotientGroup.mk' O) x ∈ Subgroup.center (A ⧸ O) := by
  let q := QuotientGroup.mk' O
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective O y
  have hg : g ∈ O ⊔ Subgroup.centralizer {x} := hfactor ▸ Subgroup.mem_top g
  obtain ⟨o, ho, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  have hoq : q o = 1 := (QuotientGroup.eq_one_iff o).mpr ho
  change q (o * c) * q x = q x * q (o * c)
  rw [map_mul, hoq, one_mul, ← map_mul, ← map_mul,
    Subgroup.mem_centralizer_singleton_iff.mp hc]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem asm_centralizer_ne_top (hG : IsSimpleGroup G) (hnab : ∃ u v : G, u * v ≠ v * u) {a : G}
    (ha : a ≠ 1) : centralizer ({a} : Set G) ≠ ⊤ := by
  intro htop
  have hZ : a ∈ center G := Subgroup.mem_center_iff.mpr fun g =>
    mem_centralizer_singleton_iff.mp (htop ▸ Subgroup.mem_top g)
  rcases hG.eq_bot_or_eq_top_of_normal (center G) with h | h
  · exact ha (Subgroup.mem_bot.mp (h ▸ hZ))
  · obtain ⟨u, v, huv⟩ := hnab
    exact huv (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top v) u)

omit [Finite G] in
theorem isSubnormal_restrict {S H K : Subgroup G} (h : (S.subgroupOf H).IsSubnormal) (hKH : K ≤ H) :
    (S.subgroupOf K).IsSubnormal := by
  have := h.comap (Subgroup.inclusion hKH)
  convert this using 1
  ext x
  simp [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.inclusion]

omit [Finite G] in
theorem isSubnormal_subgroupOf_mono {E Y X : Subgroup G} (hYX : Y ≤ X)
    (h : (E.subgroupOf X).IsSubnormal) : (E.subgroupOf Y).IsSubnormal := by
  have := h.comap (Subgroup.inclusion hYX)
  rwa [Subgroup.comap_inclusion_subgroupOf] at this

omit [Finite G] in
theorem isSubnormal_subgroupOf_trans' {E Y X : Subgroup G} (hEY : E ≤ Y) (hYX : Y ≤ X)
    (hE : (E.subgroupOf Y).IsSubnormal) (hY : (Y.subgroupOf X).IsSubnormal) :
    (E.subgroupOf X).IsSubnormal := by
  let ι : ↥(Y.subgroupOf X) →* ↥Y := (Subgroup.subgroupOfEquivOfLe hYX).toMonoidHom
  have hcomap : (E.subgroupOf Y).comap ι = (E.subgroupOf X).subgroupOf (Y.subgroupOf X) := by
    ext g
    exact Iff.rfl
  have h1 : ((E.subgroupOf X).subgroupOf (Y.subgroupOf X)).IsSubnormal := by
    rw [← hcomap]
    exact hE.comap ι
  exact Subgroup.IsSubnormal.trans (fun x hx => hEY hx) h1 hY

end

section

theorem center_eq_bot_of_noncomm {S : Type} [Group S] [IsSimpleGroup S] {a b : S} (hab : a * b ≠ b * a) :
    Subgroup.center S = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
  · exact h
  · exfalso
    have ha : a ∈ Subgroup.center S := by
      rw [h]
      exact Subgroup.mem_top a
    exact hab ((Subgroup.mem_center_iff.1 ha b).symm)

theorem center_eq_bot_of_simple_of_not_comm {G : Type*} [Group G] [IsSimpleGroup G]
    (hna : ¬ ∀ x y : G, x * y = y * x) : Subgroup.center G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
  · exact h
  · exfalso
    apply hna
    intro x y
    exact (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top y)) x

open Subgroup in
theorem center_quot_eq_bot {K : Type*} [Group K]
    (hS : IsSimpleGroup (K ⧸ center K))
    (hnonab : ∃ a b : K ⧸ center K, a * b ≠ b * a) :
    center (K ⧸ center K) = ⊥ := by
  have := hS
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center (K ⧸ center K)) with h | h
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := hnonab
    exact hab (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top a) b).symm

theorem exists_noncomm_of_center_eq_bot {X : Type} [Group X] [IsSimpleGroup X]
    (hZ : Subgroup.center X = ⊥) : ∃ a b : X, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ := exists_ne (1 : X)
  have hxc : x ∈ Subgroup.center X := Subgroup.mem_center_iff.mpr fun g => hcon g x
  rw [hZ, Subgroup.mem_bot] at hxc
  exact hx hxc

theorem fstar_center_eq_bot {X : Type*} [Group X] {J : Subgroup X}
    (hJ : IsSimpleGroup J) (hnab : ∃ x ∈ J, ∃ y ∈ J, x * y ≠ y * x) :
    Subgroup.center J = ⊥ := by
  by_contra hne
  rcases hJ.eq_bot_or_eq_top_of_normal (Subgroup.center J) with h | h
  · exact hne h
  · obtain ⟨x, hx, y, hy, hxy⟩ := hnab
    have hx' : (⟨x, hx⟩ : J) ∈ Subgroup.center J := by rw [h]; trivial
    exact hxy (congrArg Subtype.val (Subgroup.mem_center_iff.mp hx' ⟨y, hy⟩)).symm

theorem fstar_inf_centralizer {G : Type*} [Group G] {L : Subgroup G}
    (hsimple : IsSimpleGroup ↥L) (hnonab : ∃ a ∈ L, ∃ b ∈ L, a * b ≠ b * a) :
    L ⊓ Subgroup.centralizer (L : Set G) = ⊥ := by
  have hnc : ¬ IsMulCommutative ↥L := by
    intro hc
    obtain ⟨a, ha, b, hb, hab⟩ := hnonab
    exact hab (congrArg Subtype.val (isMulCommutative_iff.mp hc ⟨a, ha⟩ ⟨b, hb⟩))
  have hZ : Subgroup.center ↥L = ⊥ :=
    TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative hnc
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨hxL, hxC⟩ := Subgroup.mem_inf.mp hx
  have hxZ : (⟨x, hxL⟩ : ↥L) ∈ Subgroup.center ↥L := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext (by simpa using hxC g.1 g.2)
  rw [hZ, Subgroup.mem_bot] at hxZ
  exact congrArg Subtype.val hxZ

open scoped commutatorElement in
open Subgroup in
theorem isSimpleGroup_quotient_of_maximal {M : Type*} [Group M] {S : Subgroup M}
    [S.Normal] (hS : S ≠ ⊤) (hmax : ∀ T : Subgroup M, T.Normal → S ≤ T → T = S ∨ T = ⊤) :
    IsSimpleGroup (M ⧸ S) := by
  have : Nontrivial (M ⧸ S) := by
    obtain ⟨g, -, hg⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hS)
    exact ⟨⟨QuotientGroup.mk g, 1, fun h => hg ((QuotientGroup.eq_one_iff g).1 h)⟩⟩
  refine { eq_bot_or_eq_top_of_normal := fun T hT => ?_ }
  have hle : S ≤ T.comap (QuotientGroup.mk' S) := fun x hx => by
    simp [(QuotientGroup.eq_one_iff x).2 hx]
  rcases hmax _ (hT.comap _) hle with h | h
  · refine Or.inl (eq_bot_iff.2 fun t ht => ?_)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
    have : g ∈ T.comap (QuotientGroup.mk' S) := ht
    rw [h] at this
    exact (Subgroup.mem_bot).2 ((QuotientGroup.eq_one_iff g).2 this)
  · refine Or.inr (eq_top_iff.2 fun t _ => ?_)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
    have : g ∈ T.comap (QuotientGroup.mk' S) := by rw [h]; exact mem_top g
    exact this

theorem isSubnormal_of_normalizerCondition
    {G : Type*} [Group G] [Finite G] (hnc : NormalizerCondition G)
    (H : Subgroup G) :
    Subgroup.IsSubnormal H := by
  classical
  let μ : Subgroup G → ℕ := fun H => Nat.card G - Nat.card H
  refine (measure μ).wf.induction H ?_
  intro H ih
  by_cases htop : H = ⊤
  · simp [htop]
  · have hlt : H < Subgroup.normalizer (H : Set G) := hnc H (lt_top_iff_ne_top.mpr htop)
    have hcard_lt : Nat.card H < Nat.card (Subgroup.normalizer (H : Set G)) := by
      have hset : (H : Set G) ⊂ (Subgroup.normalizer (H : Set G) : Set G) := hlt
      simpa using
        (Set.Finite.card_lt_card
          (Set.toFinite (Subgroup.normalizer (H : Set G) : Set G)) hset)
    have hnorm_card_le : Nat.card (Subgroup.normalizer (H : Set G)) ≤ Nat.card G :=
      Subgroup.card_le_card_group (H := Subgroup.normalizer (H : Set G))
    have hnorm_subnormal : Subgroup.IsSubnormal (Subgroup.normalizer (H : Set G)) := by
      exact ih (Subgroup.normalizer (H : Set G)) (by
        change Nat.card G - Nat.card (Subgroup.normalizer (H : Set G)) < Nat.card G - Nat.card H
        omega)
    exact Subgroup.IsSubnormal.step H (Subgroup.normalizer (H : Set G)) hlt.le hnorm_subnormal inferInstance

theorem isSubnormal_subgroupOf_of_eq {X : Type*} [Group X] {K A B : Subgroup X}
    (hAB : A = B) (h : (K.subgroupOf A).IsSubnormal) : (K.subgroupOf B).IsSubnormal := by
  subst hAB
  exact h

theorem k328r3p_subnormal {M : Type} [Group M] (C : Subgroup M) :
    ((⁅C, C⁆ : Subgroup M).subgroupOf C).IsSubnormal := by
  have h : (⁅C, C⁆ : Subgroup M).subgroupOf C = _root_.commutator ↥C := by
    rw [← Subgroup.map_subtype_commutator]
    exact Subgroup.comap_map_eq_self_of_injective C.subtype_injective _
  rw [h]
  exact Subgroup.Normal.isSubnormal inferInstance

theorem quot_center_equiv {Q S : Type} [Group Q] [Group S] [IsSimpleGroup S]
    (hQ : Nontrivial (Q ⧸ Subgroup.center Q)) (e : Q ≃* S) :
    Nonempty ((Q ⧸ Subgroup.center Q) ≃* S) := by
  have : IsSimpleGroup Q := e.isSimpleGroup
  have hZ : Subgroup.center Q = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with h1 | h1
    · exact h1
    · exfalso
      have : Subsingleton (Q ⧸ Subgroup.center Q) := by
        rw [h1]
        exact QuotientGroup.subsingleton_quotient_top
      exact not_subsingleton (Q ⧸ Subgroup.center Q) ‹_›
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).trans e⟩

theorem quotient_simple_of_coatom
    {source : Type u} [Group source]
    (maximal : Subgroup source) [maximal.Normal] (hmaximal : IsCoatom maximal) :
    IsSimpleGroup (source ⧸ maximal) := by
  let : Nontrivial (source ⧸ maximal) := QuotientGroup.nontrivial_iff.mpr hmaximal.ne_top
  constructor
  intro subgroup hnormal
  have hcontained : maximal ≤ subgroup.comap (QuotientGroup.mk' maximal) := by
    intro element helement
    change (QuotientGroup.mk' maximal) element ∈ subgroup
    rw [show (QuotientGroup.mk' maximal) element = 1 from
      (QuotientGroup.eq_one_iff element).mpr helement]
    exact subgroup.one_mem
  by_cases hequal : subgroup.comap (QuotientGroup.mk' maximal) = maximal
  · left
    apply Subgroup.comap_injective (QuotientGroup.mk'_surjective maximal)
    rw [hequal]
    ext element
    exact (QuotientGroup.eq_one_iff element).symm
  · right
    have htop : subgroup.comap (QuotientGroup.mk' maximal) = ⊤ :=
      hmaximal.lt_iff.mp (lt_of_le_of_ne hcontained (Ne.symm hequal))
    apply Subgroup.comap_injective (QuotientGroup.mk'_surjective maximal)
    rw [htop, Subgroup.comap_top]

/-- The quotient of a group by a maximal normal subgroup has only the two trivial subgroups. -/
lemma quotient_subgroup_eq_bot_or_top_of_coatom {R : Type*} [Group R]
    {K : Subgroup R} [K.Normal] (hK : IsCoatom K) :
    ∀ H : Subgroup (R ⧸ K), H = ⊥ ∨ H = ⊤ := by
  intro H
  have hK_le_comap : K ≤ H.comap (QuotientGroup.mk' K) := by
    intro x hx
    have hx1 : QuotientGroup.mk' K x = 1 := (QuotientGroup.eq_one_iff (N := K) (x := x)).2 hx
    simp [hx1]
  rcases (hK.le_iff.mp hK_le_comap) with htop | hK_eq
  · right
    calc
      H = (H.comap (QuotientGroup.mk' K)).map (QuotientGroup.mk' K) :=
        (Subgroup.map_comap_eq_self_of_surjective (f := QuotientGroup.mk' K)
          (h := QuotientGroup.mk'_surjective K) H).symm
      _ = (⊤ : Subgroup R).map (QuotientGroup.mk' K) := by simp [htop]
      _ = ⊤ := Subgroup.map_top_of_surjective (f := QuotientGroup.mk' K)
        (QuotientGroup.mk'_surjective K)
  · left
    calc
      H = (H.comap (QuotientGroup.mk' K)).map (QuotientGroup.mk' K) :=
        (Subgroup.map_comap_eq_self_of_surjective (f := QuotientGroup.mk' K)
          (h := QuotientGroup.mk'_surjective K) H).symm
      _ = K.map (QuotientGroup.mk' K) := by simp [hK_eq]
      _ = ⊥ := by simp

theorem s888_isSubnormal_subgroupOf_of_two_step {A : Type*} [Group A] {H L C : Subgroup A}
    (hHL : H ≤ L) (hH : ∀ h ∈ H, ∀ l ∈ L, l * h * l⁻¹ ∈ H)
    (hL : ∀ l ∈ L, ∀ c ∈ C, c * l * c⁻¹ ∈ L) : (H.subgroupOf C).IsSubnormal := by
  have hLn : (L.subgroupOf C).Normal := by
    constructor
    intro l hl c
    rw [Subgroup.mem_subgroupOf] at hl ⊢
    exact hL _ hl _ c.2
  refine Subgroup.IsSubnormal.step _ (L.subgroupOf C) ?_ hLn.isSubnormal ?_
  · intro x hx
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact hHL hx
  · constructor
    intro h hh g
    have hh' : ((h : ↥C) : A) ∈ H := Subgroup.mem_subgroupOf.mp (Subgroup.mem_subgroupOf.mp hh)
    have hg : ((g : ↥C) : A) ∈ L := Subgroup.mem_subgroupOf.mp g.2
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    exact hH _ hh' _ hg

section

open Subgroup
variable {G : Type} [Group G]

theorem aor_isSubnormal_subgroupOf_restrict {K M E : Subgroup G} (hEM : E ≤ M)
    (h : (K.subgroupOf M).IsSubnormal) : (K.subgroupOf E).IsSubnormal := by
  have hEq : (K.subgroupOf M).comap (Subgroup.inclusion hEM) = K.subgroupOf E := by
    ext x
    simp [Subgroup.mem_subgroupOf]
  rw [← hEq]
  exact h.comap _

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem isSubnormal_inf_subgroupOf {C K W : Subgroup G} (hK : (K.subgroupOf C).IsSubnormal)
    (hWC : W ≤ C) : (K.subgroupOf W).IsSubnormal := by
  have := hK.comap (Subgroup.inclusion hWC)
  rwa [Subgroup.comap_inclusion_subgroupOf] at this

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem cn_isSubnormal_inf {K D D' H : Subgroup X} (hHD : H ≤ D) (hHD' : H ≤ D')
    (hK : (K.subgroupOf D).IsSubnormal) : ((K ⊓ D').subgroupOf H).IsSubnormal := by
  have h1 : (K ⊓ D').subgroupOf H = (K.subgroupOf D).comap (Subgroup.inclusion hHD) := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_inf]
    exact ⟨fun h => h.1, fun h => ⟨h, hHD' x.2⟩⟩
  rw [h1]
  exact hK.comap _

end

end

end CFSG
