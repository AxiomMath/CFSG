module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.Topology.Defs.Basic
public import TauCeti.Algebra.Group.Subgroup.Map
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Subtype.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Order.CompletePartialOrder

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Subgroup.Map`

Lemmas about notions from `Mathlib.Algebra.Group.Subgroup.Map` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u v

namespace CFSG

theorem TS16RYPG_subgroupOf_map {G : Type} [Group G] (A : Subgroup G) (E : Subgroup A) :
    (E.map A.subtype).subgroupOf A = E :=
  Subgroup.comap_map_eq_self_of_injective A.subtype_injective E

open Subgroup in
theorem am_normalizer_le {A : Type} [Group A] {X Y : Subgroup A} (S : Subgroup X)
    (h : normalizer ((S.map X.subtype : Subgroup A) : Set A) ⊓ X ≤ Y) :
    normalizer (S : Set X) ≤ Y.subgroupOf X := by
  intro g hg
  have hS : (S.map X.subtype).subgroupOf X = S :=
    Subgroup.comap_map_eq_self_of_injective X.subtype_injective S
  have hSX : S.map X.subtype ≤ X := Subgroup.map_subtype_le S
  have hg' : g ∈ (normalizer ((S.map X.subtype : Subgroup A) : Set A)).subgroupOf X := by
    rw [Subgroup.subgroupOf_normalizer_eq hSX, hS]
    exact hg
  show (g : A) ∈ Y
  exact h (Subgroup.mem_inf.mpr ⟨hg', g.2⟩)

theorem burnsideC56_fin_sub {G : Type} [Group G] {X K : Subgroup G} (h : X ≤ K) :
    (X.subgroupOf K).map K.subtype = X := by
  rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr h]

theorem burnsideF4h_le_normalizer_map {E M : Type} [Group E] [Group M] (φ : M →* E)
    {P L : Subgroup M} (h : P ≤ Subgroup.normalizer (L : Set M)) :
    P.map φ ≤ Subgroup.normalizer ((L.map φ : Subgroup E) : Set E) := by
  rintro _ ⟨x, hx, rfl⟩
  exact Subgroup.le_normalizer_map φ ⟨x, h hx, rfl⟩

theorem burnsideF4j_map_trans {A B C : Type} [Group A] [Group B] [Group C] (f : A ≃* B) (e : B ≃* C)
    (X : Subgroup A) : X.map (f.trans e).toMonoidHom = (X.map f.toMonoidHom).map e.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

theorem closure_eq_top_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (V : Subgroup G)
    (h : Subgroup.closure {k : H | ∃ x ∈ V.map e.toMonoidHom, x ≠ 1 ∧ k * x = x * k} = ⊤) :
    Subgroup.closure {g : G | ∃ x ∈ V, x ≠ 1 ∧ g * x = x * g} = ⊤ := by
  have himg : e.symm.toMonoidHom ''
      {k : H | ∃ x ∈ V.map e.toMonoidHom, x ≠ 1 ∧ k * x = x * k} =
      {g : G | ∃ x ∈ V, x ≠ 1 ∧ g * x = x * g} := by
    ext g
    constructor
    · rintro ⟨k, ⟨x', hx', hx'1, hkx⟩, rfl⟩
      obtain ⟨x, hxV, rfl⟩ := Subgroup.mem_map.1 hx'
      refine ⟨x, hxV, fun hx => hx'1 (by rw [hx, map_one]), ?_⟩
      show e.symm k * x = x * e.symm k
      apply e.injective
      simp only [map_mul, MulEquiv.apply_symm_apply]
      exact hkx
    · rintro ⟨x, hxV, hx1, hgx⟩
      refine ⟨e g, ⟨e x, Subgroup.mem_map.2 ⟨x, hxV, rfl⟩,
        fun h1 => hx1 (e.injective (h1.trans (map_one e).symm)), ?_⟩, e.symm_apply_apply g⟩
      rw [← map_mul, ← map_mul, hgx]
  rw [← himg, ← MonoidHom.map_closure, h,
    Subgroup.map_top_of_surjective e.symm.toMonoidHom e.symm.surjective]

theorem closure_subgroupOf {G : Type*} [Group G] {H : Subgroup G} {S : Set G} (hSH : S ⊆ H) :
    (Subgroup.closure S).subgroupOf H = Subgroup.closure (H.subtype ⁻¹' S) :=
  ((MonoidHom.closure_preimage_eq_of_injective H.subtype H.subtype_injective
      (by simpa using hSH)).trans
    (Subgroup.comap_subtype _ _)).symm

theorem coe_mem_map {Γ : Type} [Group Γ] (X : Subgroup Γ) (B' : Subgroup ↥X)
    (y : ↥X) : (y : Γ) ∈ B'.map X.subtype ↔ y ∈ B' := by
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hzy' : z = y := Subtype.ext hzy
    exact hzy' ▸ hz
  · intro hy
    exact ⟨y, hy, rfl⟩

theorem coe_mem_normalizer_map {X : Type*} [Group X] {K : Subgroup X} {T : Subgroup K}
    {b : K} (hb : b ∈ Subgroup.normalizer (T : Set K)) :
    (b : X) ∈ Subgroup.normalizer ((T.map K.subtype : Subgroup X) : Set X) :=
  Subgroup.le_normalizer_map K.subtype ⟨b, hb, rfl⟩

theorem conj_inv_mem_subgroupOf {M : Type*} [Group M] {A S : Subgroup M} {g x : A}
    (h : (g : M)⁻¹ * x * g ∈ S) : g⁻¹ * x * g ∈ S.subgroupOf A := h

theorem conj_mem_subgroupOf {M : Type*} [Group M] {A S : Subgroup M} {g x : A}
    (h : (g : M) * x * (g : M)⁻¹ ∈ S) : g * x * g⁻¹ ∈ S.subgroupOf A := h

theorem e2_mem_normalizer_map_iff {M E : Type} [Group M] [Group E] (φ : M →* E)
    (hφ : Function.Injective φ) (S : Subgroup M) (m : M) :
    φ m ∈ Subgroup.normalizer ((S.map φ : Subgroup E) : Set E) ↔
      m ∈ Subgroup.normalizer (S : Set M) := by
  have hmem : ∀ (A : Subgroup M) (y : M), φ y ∈ A.map φ ↔ y ∈ A := by
    intro A y
    constructor
    · rintro ⟨t, ht, hts⟩
      rwa [← hφ hts]
    · intro hy
      exact ⟨y, hy, rfl⟩
  constructor
  · intro h
    rw [Subgroup.mem_normalizer_iff]
    intro s
    have h1 := Subgroup.mem_normalizer_iff.1 h (φ s)
    rw [← map_mul, ← map_inv, ← map_mul] at h1
    rw [← hmem S s, h1, hmem S (m * s * m⁻¹)]
  · intro h
    exact Subgroup.le_normalizer_map φ ⟨m, h, rfl⟩

theorem fi_mem_normalizer_map {A B : Type*} [Group A] [Group B] (ψ : A ≃* B) {S : Subgroup A} {e : A}
    (he : e ∈ Subgroup.normalizer (S : Set A)) :
    ψ e ∈ Subgroup.normalizer ((S.map ψ.toMonoidHom : Subgroup B) : Set B) := by
  rw [Subgroup.mem_normalizer_iff] at he ⊢
  intro h
  rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
  have := he (ψ.symm h)
  simpa [map_mul, map_inv] using this

theorem ggExists_surjective_of_map_eq {G H : Type*} [Group G] [Group H] (f : G →* H)
    {N : Subgroup G} {M : Subgroup H} (hm : N.map f = M) :
    ∃ σ : ↥N →* ↥M, Function.Surjective σ := by
  refine ⟨((f.comp N.subtype).codRestrict M (fun n => hm ▸ Subgroup.mem_map_of_mem _ n.2)), ?_⟩
  intro m
  have hm' : (m : H) ∈ N.map f := hm ▸ m.2
  obtain ⟨n, hn, hnm⟩ := hm'
  exact ⟨⟨n, hn⟩, Subtype.ext hnm⟩

theorem glTwoSol_conj_map {G : Type*} [Group G] {P : Subgroup G} (Y : Subgroup ↥P) [Y.Normal]
    {p y : G} (hp : p ∈ P) (hy : y ∈ Y.map P.subtype) : p * y * p⁻¹ ∈ Y.map P.subtype := by
  obtain ⟨y', hy', rfl⟩ := hy
  exact ⟨⟨p, hp⟩ * y' * ⟨p, hp⟩⁻¹, (inferInstance : Y.Normal).conj_mem y' hy' ⟨p, hp⟩, rfl⟩

theorem isCyclic_map_of_isCyclic {G H : Type*} [Group G] [Group H] (θ : G →* H) (C : Subgroup G)
    [IsCyclic C] : IsCyclic ↥(C.map θ) :=
  isCyclic_of_surjective (θ.subgroupMap C) (θ.subgroupMap_surjective C)

theorem isMulCommutative_of_map {G G' : Type*} [Group G] [Group G']
    (f : G →* G') (hf : Function.Injective f) {P : Subgroup G} (h : IsMulCommutative (P.map f)) :
    IsMulCommutative P :=
  .of_setLike_mul_comm fun a ha b hb => hf (by
    simpa using setLike_mul_comm (Subgroup.mem_map_of_mem f ha) (Subgroup.mem_map_of_mem f hb))

theorem kg7One_mem_normalizer_map_iff {G : Type} [Group G] {L : Subgroup G}
    (S : Subgroup ↥L) (l : ↥L) :
    (l : G) ∈ Subgroup.normalizer ((S.map L.subtype : Subgroup G) : Set G) ↔
      l ∈ Subgroup.normalizer (S : Set ↥L) := by
  have hmem : ∀ h : ↥L, (h : G) ∈ S.map L.subtype ↔ h ∈ S := fun h =>
    Subgroup.mem_map_iff_mem L.subtype_injective
  constructor
  · intro hl
    rw [Subgroup.mem_normalizer_iff] at hl ⊢
    intro h
    rw [← hmem, ← hmem (l * h * l⁻¹)]
    simpa using hl (h : G)
  · intro hl
    rw [Subgroup.mem_normalizer_iff] at hl ⊢
    intro h
    constructor
    · rintro ⟨h₀, hh₀, rfl⟩
      exact ⟨l * h₀ * l⁻¹, (hl h₀).1 hh₀, by simp⟩
    · intro hh
      obtain ⟨t, ht, hteq⟩ := hh
      have hhL : h ∈ L := by
        have : h = (l : G)⁻¹ * (t : G) * (l : G) := by
          have h1 : (t : G) = (l : G) * h * (l : G)⁻¹ := hteq
          rw [h1]
          group
        rw [this]
        exact L.mul_mem (L.mul_mem (L.inv_mem l.2) t.2) l.2
      refine ⟨⟨h, hhL⟩, ?_, rfl⟩
      have h2 : l * ⟨h, hhL⟩ * l⁻¹ = t := by
        apply Subtype.ext
        have h1 : (t : G) = (l : G) * h * (l : G)⁻¹ := hteq
        simp [h1]
      exact (hl ⟨h, hhL⟩).2 (h2 ▸ ht)

theorem kg_normalizer_map {G H : Type} [Group G] [Group H] (φ : G ≃* H) (S : Subgroup G) {g : G}
    (hg : g ∈ Subgroup.normalizer (S : Set G)) :
    φ g ∈ Subgroup.normalizer ((S.map φ.toMonoidHom : Subgroup H) : Set H) := by
  rw [Subgroup.mem_normalizer_iff] at hg ⊢
  intro x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
  have key : φ.symm (φ g * x * (φ g)⁻¹) = g * φ.symm x * g⁻¹ := by
    simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]
  rw [key]
  exact hg (φ.symm x)

theorem ks_normalizer_map {G N : Type*} [Group G] [Group N] (ρ : G →* N)
    (_hρ : Function.Injective ρ) (K : Subgroup G) {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) :
    ρ g ∈ Subgroup.normalizer ((K.map ρ : Subgroup N) : Set N) := by
  rw [Subgroup.mem_normalizer_iff] at hg ⊢
  intro h
  constructor
  · intro hh
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hh
    refine Subgroup.mem_map.mpr ⟨g * k * g⁻¹, (hg k).mp hk, ?_⟩
    simp only [map_mul, map_inv]
  · intro hh
    obtain ⟨k, hk, hkeq⟩ := Subgroup.mem_map.mp hh
    refine Subgroup.mem_map.mpr ⟨g⁻¹ * k * g, ?_, ?_⟩
    · apply (hg (g⁻¹ * k * g)).mpr
      rw [show g * (g⁻¹ * k * g) * g⁻¹ = k by group]
      exact hk
    · rw [map_mul, map_mul, map_inv, hkeq]
      group

theorem le_closure_centralizers_of_equiv {Y Q : Type} [Group Y] [Group Q] {H A : Subgroup Y}
    (_hAH : A ≤ H) (e : ↥H ≃* Q)
    (h : Subgroup.closure {c : Q | ∃ b ∈ (A.subgroupOf H).map e.toMonoidHom, b ≠ 1 ∧
      c * b = b * c} = ⊤) :
    H ≤ Subgroup.closure {x : Y | x ∈ H ∧ ∃ b ∈ A, b ≠ 1 ∧ x * b = b * x} := by
  intro x hx
  set SH : Set ↥H := {y | ∃ b ∈ A.subgroupOf H, b ≠ 1 ∧ y * b = b * y} with hSHdef
  have hsub1 : e.symm.toMonoidHom '' {c : Q | ∃ b ∈ (A.subgroupOf H).map e.toMonoidHom, b ≠ 1 ∧
      c * b = b * c} ⊆ SH := by
    rintro _ ⟨c, ⟨_, ⟨a, ha, rfl⟩, hb1, hcb⟩, rfl⟩
    refine ⟨a, ha, fun h => hb1 (by simp [h]), ?_⟩
    have := congrArg e.symm hcb
    simpa [map_mul] using this
  have hSH : Subgroup.closure SH = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have h1 : e y ∈ Subgroup.closure {c : Q | ∃ b ∈ (A.subgroupOf H).map e.toMonoidHom, b ≠ 1 ∧
        c * b = b * c} := by rw [h]; trivial
    have h2 : e.symm.toMonoidHom (e y) ∈ (Subgroup.closure {c : Q | ∃ b ∈
        (A.subgroupOf H).map e.toMonoidHom, b ≠ 1 ∧ c * b = b * c}).map e.symm.toMonoidHom :=
      ⟨_, h1, rfl⟩
    rw [MonoidHom.map_closure] at h2
    simpa using (Subgroup.closure_mono hsub1) h2
  have hsub2 : H.subtype '' SH ⊆ {x : Y | x ∈ H ∧ ∃ b ∈ A, b ≠ 1 ∧ x * b = b * x} := by
    rintro _ ⟨y, ⟨b, hb, hb1, hyb⟩, rfl⟩
    refine ⟨y.2, (b : Y), hb, fun h => hb1 (Subtype.ext h), ?_⟩
    exact congrArg Subtype.val hyb
  have h3 : H.subtype ⟨x, hx⟩ ∈ (Subgroup.closure SH).map H.subtype :=
    ⟨⟨x, hx⟩, by rw [hSH]; trivial, rfl⟩
  rw [MonoidHom.map_closure] at h3
  exact (Subgroup.closure_mono hsub2) h3

theorem mapEquiv_of_injOn {X Y : Type*} [Group X] [Group Y] (T : Subgroup X) (f : X →* Y)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y) : Nonempty (↥T ≃* ↥(T.map f)) := by
  have : Function.Injective (f.subgroupMap T) := by
    intro x y hxy
    exact Subtype.ext (hinj x x.2 y y.2 (congrArg Subtype.val hxy))
  exact ⟨MulEquiv.ofBijective _ ⟨this, f.subgroupMap_surjective T⟩⟩

theorem map_eq_of_forall_eq {H : Type*} [Group H] (f : H ≃* H) {A : Subgroup H}
    (hf : ∀ m ∈ A, f m = m) : A.map f.toMonoidHom = A := by
  ext m
  constructor
  · rintro ⟨m', hm', rfl⟩
    rw [show f.toMonoidHom m' = m' from hf m' hm']
    exact hm'
  · intro hm
    exact ⟨m, hm, hf m hm⟩

theorem map_equiv_symm_of_eq {X D : Type} [Group X] [Group D] (e : X ≃* D)
    {M : Subgroup X} {Q : Subgroup D} (h : Q = M.map e.toMonoidHom) :
    Q.map e.symm.toMonoidHom = M := by
  rw [h, Subgroup.map_map]
  have : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id X := by
    ext x
    simp
  rw [this, Subgroup.map_id]

theorem map_inf_comap_eq {Y Z : Type*} [Group Y] [Group Z] (φ : Y →* Z) (A : Subgroup Y)
    (B : Subgroup Z) : (A ⊓ B.comap φ).map φ = A.map φ ⊓ B := by
  refine le_antisymm (le_inf (Subgroup.map_mono inf_le_left) ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  · rintro _ ⟨⟨y, hy, rfl⟩, hyB⟩
    exact ⟨y, ⟨hy, hyB⟩, rfl⟩

theorem map_le_map_equiv_iff {U V : Type} [Group U] [Group V] (e : U ≃* V)
    {A B : Subgroup U} : A.map e.toMonoidHom ≤ B.map e.toMonoidHom ↔ A ≤ B := by
  constructor
  · intro h
    exact (Subgroup.map_le_map_iff_of_injective e.injective).mp h
  · exact Subgroup.map_mono

theorem map_le_normalizer_map_of_le {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    {D T : Subgroup X} (hDT : D ≤ Subgroup.normalizer (T : Set X)) :
    D.map e.toMonoidHom ≤ Subgroup.normalizer ((T.map e.toMonoidHom : Subgroup Y) : Set Y) := by
  rw [← Subgroup.map_equiv_normalizer_eq]
  exact Subgroup.map_mono hDT

theorem map_map_mulEquiv {G : Type*} [Group G] (H : Subgroup G) (φ ψ : G ≃* G) :
    (H.map φ.toMonoidHom).map ψ.toMonoidHom = H.map (φ.trans ψ).toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

theorem map_mem_normalizer {M Q : Type*} [Group M] [Group Q] (ι : M →* Q)
    {V : Subgroup M} {s : M} (hs : s ∈ Subgroup.normalizer (V : Set M)) :
    ι s ∈ Subgroup.normalizer ((V.map ι : Subgroup Q) : Set Q) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hs ⊢
  have hcomp : ((MulAut.conj (ι s) : MulAut Q) : Q →* Q).comp ι =
      ι.comp ((MulAut.conj s : MulAut M) : M →* M) := by
    ext m
    simp [MulAut.conj_apply, map_mul, map_inv]
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, hs]

theorem map_ne_top_equiv {X Y : Type} [Group X] [Group Y] (f : X ≃* Y) {A : Subgroup X}
    (h : A ≠ ⊤) : A.map f.toMonoidHom ≠ ⊤ := by
  intro htop
  apply h
  apply Subgroup.map_injective (show Function.Injective f.toMonoidHom from f.injective)
  rw [htop, Subgroup.map_top_of_surjective _ f.surjective]

theorem map_refl_eq {H : Type} [Group H] (X : Subgroup H) :
    X.map (MulEquiv.refl H).toMonoidHom = X := by
  ext x
  simp

theorem map_subgroupOfEquivOfLe_subgroupOf {G : Type*} [Group G] {K H A : Subgroup G}
    (hHK : H ≤ K) :
    ((A.subgroupOf K).subgroupOf (H.subgroupOf K)).map
        (Subgroup.subgroupOfEquivOfLe hHK).toMonoidHom = A.subgroupOf H := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [Subgroup.subgroupOfEquivOfLe] using hx
  · intro hy
    refine ⟨(Subgroup.subgroupOfEquivOfLe hHK).symm y, ?_, by simp⟩
    simpa [Subgroup.mem_subgroupOf] using hy

theorem map_subtype_le_normalizer {X : Type} [Group X] {Y : Subgroup X} {P M : Subgroup ↥Y}
    (h : M ≤ Subgroup.normalizer (P : Set ↥Y)) :
    M.map Y.subtype ≤ Subgroup.normalizer ((P.map Y.subtype : Subgroup X) : Set X) := by
  rintro _ ⟨m, hm, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have hm' := Subgroup.mem_normalizer_iff.mp (h hm)
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨m * p * m⁻¹, (hm' p).mp hp, by simp⟩
  · rintro ⟨p, hp, hpx⟩
    have hxe : x = (m : X)⁻¹ * (p : X) * (m : X) := by
      have : (p : X) = (m : X) * x * (m : X)⁻¹ := hpx
      rw [this]
      group
    have hxY : x ∈ Y := by
      rw [hxe]
      exact Y.mul_mem (Y.mul_mem (Y.inv_mem m.2) p.2) m.2
    have hxP : (⟨x, hxY⟩ : ↥Y) ∈ P := by
      rw [hm' ⟨x, hxY⟩]
      have : m * ⟨x, hxY⟩ * m⁻¹ = p := by
        apply Subtype.ext
        have : (p : X) = (m : X) * x * (m : X)⁻¹ := hpx
        simpa using this.symm
      rw [this]
      exact hp
    exact ⟨⟨x, hxY⟩, hxP, rfl⟩

theorem map_subtype_normalizer_le {G : Type} [Group G] {M : Subgroup G} (Ti : Subgroup ↥M) :
    (Subgroup.normalizer (Ti : Set ↥M)).map M.subtype ≤
      Subgroup.normalizer ((Ti.map M.subtype : Subgroup G) : Set G) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨x * t * x⁻¹, (Subgroup.mem_normalizer_iff.1 hx t).1 ht, by simp⟩
  · rintro ⟨t, ht, hth⟩
    have hinv := (Subgroup.mem_normalizer_iff.1 ((Subgroup.normalizer (Ti : Set ↥M)).inv_mem hx) t).1 ht
    refine ⟨x⁻¹ * t * x, by simpa [mul_assoc] using hinv, ?_⟩
    have : (x : G) * h * (x : G)⁻¹ = (t : G) := hth.symm
    show (x : G)⁻¹ * (t : G) * (x : G) = h
    rw [← this]
    group

theorem map_symm_map' {X Y : Type*} [Group X] [Group Y] (φ : X ≃* Y) (K : Subgroup Y) :
    (K.map φ.symm.toMonoidHom).map φ.toMonoidHom = K := by
  ext x
  simp

open scoped commutatorElement in
theorem map_symm_map_equiv {G H : Type} [Group G] [Group H] (e : G ≃* H) (N : Subgroup G) :
    (N.map e.toMonoidHom).map e.symm.toMonoidHom = N := by
  ext x
  simp

theorem map_top_mulEquiv {H : Type*} [Group H] (φ : H ≃* H) :
    (⊤ : Subgroup H).map φ.toMonoidHom = ⊤ := by
  rw [← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.mpr φ.surjective

theorem mem_map_subgroupOf_iff {A G : Type*} [Group A] [Group G] {L K : Subgroup A}
    (ψ : ↥L ≃* G) (m : ↥L) : ψ m ∈ (K.subgroupOf L).map ψ.toMonoidHom ↔ (m : A) ∈ K := by
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, Subgroup.mem_subgroupOf]

theorem mem_normalizer_comap {A B : Type*} [Group A] [Group B] (f : A →* B) {U : Subgroup B}
    {t : A} (ht : f t ∈ Subgroup.normalizer (U : Set B)) :
    t ∈ Subgroup.normalizer ((U.comap f : Subgroup A) : Set A) := by
  rw [Subgroup.mem_normalizer_iff]
  intro a
  rw [Subgroup.mem_comap, Subgroup.mem_comap, map_mul, map_mul, map_inv]
  exact Subgroup.mem_normalizer_iff.mp ht (f a)

open Subgroup in
theorem mem_normalizer_inf_of_subgroupOf {G : Type*} [Group G] {M Q : Subgroup G} {g : M}
    (hg : g ∈ normalizer ((Q.subgroupOf M : Subgroup M) : Set M)) :
    (g : G) ∈ normalizer ((Q ⊓ M : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff]
  intro y
  by_cases hy : y ∈ M
  · have h1 := (mem_normalizer_iff.mp hg) ⟨y, hy⟩
    simp only [mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at h1
    rw [mem_inf, mem_inf]
    exact ⟨fun h2 => ⟨h1.mp h2.1, mul_mem (mul_mem g.2 hy) (inv_mem g.2)⟩,
      fun h2 => ⟨h1.mpr h2.1, hy⟩⟩
  · have h2 : (g : G) * y * (g : G)⁻¹ ∉ M := by
      intro h3
      apply hy
      have := mul_mem (mul_mem (inv_mem g.2) h3) g.2
      rwa [show (g : G)⁻¹ * ((g : G) * y * (g : G)⁻¹) * g = y by group] at this
    exact ⟨fun h3 => absurd h3.2 hy, fun h3 => absurd h3.2 h2⟩

theorem mem_normalizer_map_iff {H K : Type*} [Group H] [Group K] (ψ : H ≃* K) (L : Subgroup H)
    (m : H) : ψ m ∈ Subgroup.normalizer ((L.map ψ.toMonoidHom : Subgroup K) : Set K) ↔
      m ∈ Subgroup.normalizer (L : Set H) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  simp only [Subgroup.mem_map_equiv, map_mul, map_inv, MulEquiv.symm_apply_apply]
  constructor
  · intro h x
    simpa using h (ψ x)
  · intro h k
    exact h (ψ.symm k)

open Subgroup in
theorem mem_normalizer_map_mulEquiv {Q K : Type} [Group Q] [Group K] (e : Q ≃* K) (H : Subgroup Q)
    (n : Q) :
    e n ∈ normalizer ((H.map e.toMonoidHom : Subgroup K) : Set K) ↔ n ∈ normalizer (H : Set Q) := by
  have key : ∀ x : Q, e x ∈ H.map e.toMonoidHom ↔ x ∈ H := fun x =>
    Subgroup.mem_map_iff_mem (f := e.toMonoidHom) e.injective
  have hc : ∀ x : Q, e (n * x * n⁻¹) = e n * e x * (e n)⁻¹ := fun x => by simp
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    have h1 := h (e x)
    rwa [← hc x, key, key] at h1
  · intro h y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← hc x, key, key]
    exact h x

theorem mem_normalizer_map_mulEquiv_cs5 {G G' : Type} [Group G] [Group G'] (e : G ≃* G')
    (S : Subgroup G) (g : G') :
    g ∈ Subgroup.normalizer ((S.map e.toMonoidHom : Subgroup G') : Set G') ↔
      e.symm g ∈ Subgroup.normalizer (S : Set G) := by
  rw [← Subgroup.map_equiv_normalizer_eq S e, Subgroup.mem_map_equiv]

theorem mem_normalizer_map_of_normal {X : Type*} [Group X] {H : Subgroup X} (P : Subgroup H)
    [hP : P.Normal] {h : X} (hh : h ∈ H) :
    h ∈ Subgroup.normalizer ((P.map H.subtype : Subgroup X) : Set X) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    obtain ⟨q, hq, rfl⟩ := Subgroup.mem_map.mp hx
    exact Subgroup.mem_map.mpr ⟨⟨h, hh⟩ * q * (⟨h, hh⟩ : H)⁻¹, hP.conj_mem q hq _, rfl⟩
  · intro hx
    obtain ⟨q, hq, hqx⟩ := Subgroup.mem_map.mp hx
    have hq' : (q : X) = h * x * h⁻¹ := hqx
    refine Subgroup.mem_map.mpr
      ⟨⟨h⁻¹, H.inv_mem hh⟩ * q * (⟨h⁻¹, H.inv_mem hh⟩ : H)⁻¹, hP.conj_mem q hq _, ?_⟩
    show h⁻¹ * (q : X) * h⁻¹⁻¹ = x
    rw [hq']
    group

theorem mem_normalizer_of_map_inj {S P : Type} [Group S] [Group P] {f : S →* P}
    (hf : Function.Injective f) {U : Subgroup S} {x : S}
    (hx : f x ∈ Subgroup.normalizer ((U.map f : Subgroup P) : Set P)) :
    x ∈ Subgroup.normalizer (U : Set S) := by
  rw [Subgroup.mem_normalizer_iff] at hx ⊢
  intro y
  have key : ∀ z : S, f z ∈ U.map f ↔ z ∈ U := fun z => Subgroup.mem_map_iff_mem hf
  have h2 := key (x * y * x⁻¹)
  rw [map_mul, map_mul, map_inv] at h2
  exact (key y).symm.trans ((hx (f y)).trans h2)

theorem mem_normalizer_of_map_injective' {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) {K : Subgroup G} {x : G}
    (hx : f x ∈ Subgroup.normalizer ((K.map f : Subgroup H) : Set H)) :
    x ∈ Subgroup.normalizer (K : Set G) := by
  have := Subgroup.le_normalizer_comap f
    (show x ∈ (Subgroup.normalizer ((K.map f : Subgroup H) : Set H)).comap f from hx)
  rwa [Subgroup.comap_map_eq_self_of_injective hf] at this

theorem mem_normalizer_of_normal_subgroupOf {G : Type*} [Group G] {H R : Subgroup G}
    (hHR : H ≤ R) (hN : (H.subgroupOf R).Normal) {y : G} (hy : y ∈ R) :
    y ∈ Subgroup.normalizer (H : Set G) := by
  have key : ∀ z ∈ R, ∀ h ∈ H, z * h * z⁻¹ ∈ H := fun z hz h hh =>
    hN.conj_mem ⟨h, hHR hh⟩ hh ⟨z, hz⟩
  refine Subgroup.mem_normalizer_iff.2 fun h => ⟨key y hy h, fun hh => ?_⟩
  have h1 := key y⁻¹ (inv_mem hy) _ hh
  have e : y⁻¹ * (y * h * y⁻¹) * y⁻¹⁻¹ = h := by group
  rwa [e] at h1

theorem mem_normalizer_subgroupOf_iff10 {Γ : Type*} [Group Γ] {M T : Subgroup Γ} (hTM : T ≤ M)
    (m : ↥M) : m ∈ Subgroup.normalizer ((T.subgroupOf M : Subgroup ↥M) : Set ↥M) ↔
      (∀ x ∈ T, (m : Γ) * x * (m : Γ)⁻¹ ∈ T) ∧ (∀ x ∈ T, (m : Γ)⁻¹ * x * (m : Γ) ∈ T) := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact (h ⟨x, hTM hx⟩).mp hx
    · have h1 : (⟨(m : Γ)⁻¹ * x * (m : Γ), M.mul_mem (M.mul_mem
          (M.inv_mem m.2) (hTM hx)) m.2⟩ : ↥M) ∈ T.subgroupOf M ↔ _ := h _
      have h2 : m * ⟨(m : Γ)⁻¹ * x * (m : Γ), M.mul_mem (M.mul_mem
          (M.inv_mem m.2) (hTM hx)) m.2⟩ * m⁻¹ = ⟨x, hTM hx⟩ := by
        apply Subtype.ext
        show (m : Γ) * ((m : Γ)⁻¹ * x * (m : Γ)) * (m : Γ)⁻¹ = x
        group
      rw [h2] at h1
      exact h1.mpr hx
  · rintro ⟨h1, h2⟩ y
    constructor
    · intro hy
      exact h1 _ hy
    · intro hy
      have h4 := h2 ((m * y * m⁻¹ : ↥M) : Γ) hy
      have h3 : (m : Γ)⁻¹ * ((m * y * m⁻¹ : ↥M) : Γ) * (m : Γ) = (y : Γ) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [h3] at h4
      exact h4

theorem mem_normalizer_subgroupOf_iff_coe_mem {Y : Type*} [Group Y] {S T : Subgroup Y} (hTS : T ≤ S)
    (x : S) :
    x ∈ Subgroup.normalizer ((T.subgroupOf S : Subgroup S) : Set S) ↔
      (x : Y) ∈ Subgroup.normalizer (T : Set Y) := by
  rw [← Subgroup.subgroupOf_normalizer_eq hTS, Subgroup.mem_subgroupOf]

theorem model3Plumb_map_top {G : Type*} [Group G] {Y : Subgroup G} :
    (⊤ : Subgroup ↥Y).map Y.subtype = Y := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, _, rfl⟩ := Subgroup.mem_map.mp hx
    exact z.2
  · intro hx
    exact Subgroup.mem_map.mpr ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩

open Subgroup in
theorem normal_of_normIn {Y : Type*} [Group Y] {H₁ Q : Subgroup Y} (hQ : Q ≤ H₁)
    (h : ∀ k ∈ H₁, ∀ q ∈ Q, k * q * k⁻¹ ∈ Q) : (Q.subgroupOf H₁).Normal :=
  (normal_subgroupOf_iff hQ).2 fun q a hq ha => h a ha q hq

theorem normal_subgroupOf_map {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {L J : Subgroup G} (hLJ : L ≤ J) (h : (L.subgroupOf J).Normal) :
    ((L.map e.toMonoidHom).subgroupOf (J.map e.toMonoidHom)).Normal := by
  rw [Subgroup.normal_subgroupOf_iff hLJ] at h
  rw [Subgroup.normal_subgroupOf_iff (Subgroup.map_mono hLJ)]
  rintro _ _ ⟨l, hl, rfl⟩ ⟨j, hj, rfl⟩
  exact ⟨j * l * j⁻¹, h l j hl hj, by simp⟩

theorem normal_subgroupOf_of_forall_conj {S : Type*} [Group S] {R C : Subgroup S}
    (h : ∀ g ∈ C, ∀ r ∈ R, g * r * g⁻¹ ∈ R) : (R.subgroupOf C).Normal :=
  ⟨fun x hx g => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact h g g.2 x hx⟩

theorem normalizer_map_equiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (Q : Subgroup G) :
    Subgroup.normalizer ((Q.map e.toMonoidHom : Subgroup G') : Set G') =
      (Subgroup.normalizer (Q : Set G)).map e.toMonoidHom :=
  (Subgroup.map_normalizer_eq_of_bijective Q e.bijective).symm

theorem normalizer_map_mem {Δ Γ : Type} [Group Δ] [Group Γ] (φ : Δ →* Γ)
    (_hφ : Function.Injective φ) {P : Subgroup Δ} {g : Δ}
    (hg : g ∈ Subgroup.normalizer (P : Set Δ)) :
    φ g ∈ Subgroup.normalizer ((P.map φ : Subgroup Γ) : Set Γ) := by
  rw [Subgroup.mem_normalizer_iff] at hg ⊢
  intro h
  constructor
  · intro hh
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hh
    refine Subgroup.mem_map.2 ⟨g * x * g⁻¹, (hg x).1 hx, ?_⟩
    rw [map_mul, map_mul, map_inv]
  · intro hh
    obtain ⟨y, hy, hyeq⟩ := Subgroup.mem_map.1 hh
    refine Subgroup.mem_map.2 ⟨g⁻¹ * y * g, ?_, ?_⟩
    · apply (hg (g⁻¹ * y * g)).2
      have e : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
      rw [e]
      exact hy
    · rw [map_mul, map_mul, map_inv, hyeq]
      group

theorem normalizer_map_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) {x : X} {U : Subgroup X}
    (h : x ∈ Subgroup.normalizer (U : Set X)) :
    e x ∈ Subgroup.normalizer ((U.map e.toMonoidHom : Subgroup Y) : Set Y) := by
  rw [Subgroup.mem_normalizer_iff] at h ⊢
  intro y
  obtain ⟨y', rfl⟩ := e.surjective y
  have hmem : ∀ z : X, e z ∈ (U.map e.toMonoidHom : Subgroup Y) ↔ z ∈ U := fun z =>
    ⟨fun hz => by
      obtain ⟨w, hw, hwz⟩ := Subgroup.mem_map.mp hz
      exact (e.injective hwz) ▸ hw, fun hz => Subgroup.mem_map.mpr ⟨z, hz, rfl⟩⟩
  rw [hmem y', ← map_inv, ← map_mul, ← map_mul, hmem]
  exact h y'

theorem normalizer_map_subtype {P : Type} [Group P] {M : Subgroup P} {U B : Subgroup ↥M}
    (h : U ≤ Subgroup.normalizer (B : Set ↥M)) :
    U.map M.subtype ≤ Subgroup.normalizer ((B.map M.subtype : Subgroup P) : Set P) := by
  rintro _ ⟨u, hu, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have hu' := Subgroup.mem_normalizer_iff.mp (h hu)
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨u * b * u⁻¹, (hu' b).mp hb, by simp⟩
  · rintro ⟨b', hb', hb'x⟩
    have hxe : x = (u : P)⁻¹ * (b' : P) * (u : P) := by
      have : (b' : P) = (u : P) * x * (u : P)⁻¹ := hb'x
      rw [this]
      group
    have hxM : x ∈ M := by
      rw [hxe]
      exact M.mul_mem (M.mul_mem (M.inv_mem u.2) b'.2) u.2
    have hxB : (⟨x, hxM⟩ : ↥M) ∈ B := by
      rw [hu' ⟨x, hxM⟩]
      have : u * ⟨x, hxM⟩ * u⁻¹ = b' := by
        apply Subtype.ext
        have : (b' : P) = (u : P) * x * (u : P)⁻¹ := hb'x
        simpa using this.symm
      rw [this]
      exact hb'
    exact ⟨⟨x, hxM⟩, hxB, rfl⟩

open Subgroup in
theorem normalizer_map_subtype_mem {A : Type} [Group A] {K : Subgroup A} (Q : Subgroup K)
    {x : K} (hx : x ∈ normalizer (Q : Set K)) :
    (x : A) ∈ normalizer ((Q.map K.subtype : Subgroup A) : Set A) := by
  have hQ := Subgroup.mem_normalizer_iff.mp hx
  have e1 : ∀ y : K, (y : A) ∈ Q.map K.subtype ↔ y ∈ Q := fun y =>
    Subgroup.mem_map_iff_mem K.subtype_injective
  rw [Subgroup.mem_normalizer_iff]
  intro h
  by_cases hh : h ∈ K
  · obtain ⟨h', rfl⟩ : ∃ h' : K, (h' : A) = h := ⟨⟨h, hh⟩, rfl⟩
    have key : (x : A) * (h' : A) * (x : A)⁻¹ = ((x * h' * x⁻¹ : K) : A) := by simp
    rw [key]
    exact (e1 h').trans ((hQ h').trans (e1 _).symm)
  · have h1 : h ∉ Q.map K.subtype := fun hm => hh (Subgroup.map_subtype_le Q hm)
    have h2 : (x : A) * h * (x : A)⁻¹ ∉ Q.map K.subtype := by
      intro hm
      apply hh
      have hm' : (x : A) * h * (x : A)⁻¹ ∈ K := Subgroup.map_subtype_le Q hm
      have heq : h = (x : A)⁻¹ * ((x : A) * h * (x : A)⁻¹) * (x : A) := by group
      rw [heq]
      exact K.mul_mem (K.mul_mem (K.inv_mem x.2) hm') x.2
    exact iff_of_false h1 h2

theorem normalizer_of_normal_subgroupOf {X : Type} [Group X] {Q Y : Subgroup X} (hQY : Q ≤ Y)
    (hQN : (Q.subgroupOf Y).Normal) : Y ≤ Subgroup.normalizer (Q : Set X) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    exact (Subgroup.normal_subgroupOf_iff hQY).mp hQN h x hh hx
  · intro hh
    have := (Subgroup.normal_subgroupOf_iff hQY).mp hQN _ x⁻¹ hh (inv_mem hx)
    simpa [mul_assoc] using this

open Subgroup in
theorem normalizer_subtype_eq {A : Type} [Group A] (L : Subgroup A) (U : Subgroup L) :
    (normalizer ((U.map L.subtype : Subgroup A) : Set A)).subgroupOf L =
      normalizer (U : Set L) := by
  have h2 : (U.map L.subtype).subgroupOf L = U :=
    Subgroup.comap_map_eq_self_of_injective L.subtype_injective U
  have h := Subgroup.subgroupOf_normalizer_eq (Subgroup.map_subtype_le U)
  rw [h2] at h
  exact h

theorem s16c11_big_modelb_map_subtype_normalizer {X : Type*} [Group X] (C : Subgroup X) (K : Subgroup C)
    (hK : K.Normal) : C ≤ Subgroup.normalizer ((K.map C.subtype : Subgroup X) : Set X) := by
  have h := Subgroup.le_normalizer_map (H := K) C.subtype
  rw [Subgroup.normalizer_eq_top_iff.mpr hK, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  exact h

theorem s9g2_normalizer_map {Q J : Type} [Group Q] [Group J] (e : Q ≃* J) {B : Subgroup Q} {s : Q}
    (hs : s ∈ Subgroup.normalizer (B : Set Q)) :
    e s ∈ Subgroup.normalizer ((B.map e.toMonoidHom : Subgroup J) : Set J) := by
  rw [Subgroup.mem_normalizer_iff]
  intro z
  rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
  have := Subgroup.mem_normalizer_iff.mp hs (e.symm z)
  simpa using this

theorem selfCent_map_mulEquiv {p : ℕ} {R R' : Type} [Group R] [Group R'] (e : R ≃* R')
    {E : Subgroup R} (hsc : ∀ g : R, (∀ x ∈ E, g * x = x * g) → g ^ p = 1 → g ∈ E) :
    ∀ g : R', (∀ x ∈ E.map e.toMonoidHom, g * x = x * g) → g ^ p = 1 →
      g ∈ E.map e.toMonoidHom := by
  intro g hg hgp
  refine ⟨e.symm g, hsc (e.symm g) (fun x hx => ?_) ?_, e.apply_symm_apply g⟩
  · apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact hg (e x) ⟨x, hx, rfl⟩
  · apply e.injective
    rw [map_pow, e.apply_symm_apply, hgp, map_one]

theorem sixFF_ff7_aux_conj_of_normalIn {G : Type} [Group G] {X Tp : Subgroup G} (hX : X ≤ Tp)
    (hN : (X.subgroupOf Tp).Normal) : ∀ g ∈ Tp, ∀ x ∈ X, g * x * g⁻¹ ∈ X :=
  fun g hg x hx =>
    Subgroup.mem_subgroupOf.mp (hN.conj_mem ⟨x, hX hx⟩ (Subgroup.mem_subgroupOf.mpr hx) ⟨g, hg⟩)

theorem subgroupOf_le_subgroupOf {G : Type*} [Group G] {Γ X Y : Subgroup G} (h : X ≤ Y) :
    X.subgroupOf Γ ≤ Y.subgroupOf Γ := fun _ hx => Subgroup.mem_subgroupOf.2
  (h (Subgroup.mem_subgroupOf.1 hx))

theorem subgroupOf_normal_of_conj {Q : Type*} [Group Q] {L N : Subgroup Q}
    (hN : ∀ l ∈ L, ∀ n ∈ N, l * n * l⁻¹ ∈ N) : (N.subgroupOf L).Normal :=
  ⟨fun n hn g => hN g g.2 n hn⟩

theorem subgroupOf_normal_of_le {G : Type} [Group G] {H K : Subgroup G}
    (hHn : H ≤ Subgroup.normalizer (K : Set G)) : (K.subgroupOf H).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  exact (Subgroup.mem_normalizer_iff.mp (hHn g.2) (n : G)).mp hn

theorem transfer_normalizer {Γ Δ : Type*} [Group Γ] [Group Δ] (f : Γ →* Δ)
    {A W : Subgroup Γ} (hA : A ≤ Subgroup.normalizer (W : Set Γ)) :
    A.map f ≤ Subgroup.normalizer ((W.map f : Subgroup Δ) : Set Δ) :=
  (Subgroup.map_mono hA).trans (Subgroup.le_normalizer_map f)

section

open ComplexConjugate
variable {G : Type*} [Group G] [Fintype G] {L : Subgroup G} [Fintype ↥L] {A : Set G} {H : Subgroup ↥L}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
omit [Fintype G] in
omit [Fintype ↥L] in
theorem eq_sdiff_map_of_eq_image
    (hA : A = (fun x : ↥L => (x : G)) '' ((H : Set ↥L) \ {1})) :
    A = ((H.map L.subtype : Subgroup G) : Set G) \ {1} := by
  subst hA
  ext x
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe,
    Subgroup.mem_map, Subgroup.coe_subtype]
  exact ⟨fun ⟨y, ⟨hyH, hy1⟩, hyx⟩ => hyx ▸ ⟨⟨y, hyH, rfl⟩, fun h => hy1 (by exact_mod_cast h)⟩,
    fun ⟨⟨y, hyH, hyx⟩, hx1⟩ => ⟨y, ⟨hyH, fun h => hx1 (by rw [← hyx, h]; rfl)⟩, hyx⟩⟩

end

section

open Equiv
variable {G : Type} [Group G]

theorem subgroupOf_le20 {A B K : Subgroup G} (h : A ≤ B) : A.subgroupOf K ≤ B.subgroupOf K :=
  fun _ hx => Subgroup.mem_subgroupOf.mpr (h (Subgroup.mem_subgroupOf.mp hx))

end

section

open Matrix
variable {G : Type*} {G' : Type*} [Group G] [Group G']

theorem map_subgroupOf_of_coe_of_injective (f : G →* G') (hf : Function.Injective f)
    {X : Subgroup G} {X' : Subgroup G'} (e : X ≃* X') (he : ∀ x : X, (e x : G') = f x)
    (L : Subgroup G) : (L.subgroupOf X).map e.toMonoidHom = (L.map f).subgroupOf X' := by
  ext y
  rw [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, Subgroup.mem_subgroupOf.mp hx, (he x).symm⟩
  · rintro ⟨g, hg, hgy⟩
    refine ⟨e.symm y, Subgroup.mem_subgroupOf.mpr ?_, e.apply_symm_apply y⟩
    have h1 : f (e.symm y : G) = (y : G') := by rw [← he, e.apply_symm_apply]
    rw [hf (h1.trans hgy.symm)]
    exact hg

end

section

open Matrix
variable {H : Type} [Group H]

end

section

open Subgroup
variable {A : Type} [Group A]

theorem mem_normalizer_subgroupOf_iff' {U K : Subgroup A} (hUK : U ≤ K) (g : ↥K) :
    g ∈ normalizer ((U.subgroupOf K : Subgroup ↥K) : Set ↥K) ↔
      (g : A) ∈ normalizer (U : Set A) := by
  rw [← Subgroup.subgroupOf_normalizer_eq hUK]
  rfl

end

section

open Subgroup
variable {B : Type*} [Group B]

theorem map_equiv_map_equiv_symm (α : B ≃* B) (X : Subgroup B) :
    (X.map α.symm.toMonoidHom).map α.toMonoidHom = X := by
  rw [Subgroup.map_map]
  have : α.toMonoidHom.comp α.symm.toMonoidHom = MonoidHom.id B := by
    ext y; simp
  rw [this, Subgroup.map_id]

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem coe_mem_map_subtype_iff_D4 {H : Subgroup G} {K' : Subgroup H} {x : H} :
    (x : G) ∈ K'.map H.subtype ↔ x ∈ K' :=
  mem_map_iff_mem H.subtype_injective

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem isMulCommutative_of_map_subtype {U : Subgroup G} {S : Subgroup ↥U}
    (h : IsMulCommutative ↥(S.map U.subtype)) : IsMulCommutative ↥S := by
  have := h
  refine IsMulCommutative.of_comm fun a b => ?_
  have ha : ((a : ↥U) : G) ∈ S.map U.subtype := ⟨a, a.2, rfl⟩
  have hb : ((b : ↥U) : G) ∈ S.map U.subtype := ⟨b, b.2, rfl⟩
  exact Subtype.ext (Subtype.ext (setLike_mul_comm ha hb))

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem le_normalizer_of_subgroupOf_normal {Z K : Subgroup G} (hZK : Z ≤ K)
    (hn : (Z.subgroupOf K).Normal) : K ≤ normalizer (Z : Set G) :=
  Subgroup.le_normalizer_iff.2 fun k hk z hz =>
    (Subgroup.normal_subgroupOf_iff hZK).1 hn z k hz hk

theorem map_subtype_normalizer_subgroupOf_eq_inf {P Q : Subgroup G} (hQP : Q ≤ P) :
    (normalizer ((Q.subgroupOf P : Subgroup P) : Set P)).map P.subtype =
      normalizer (Q : Set G) ⊓ P := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine Subgroup.mem_inf.2 ⟨?_, x.2⟩
    rw [mem_normalizer_iff]
    intro q
    by_cases hq : q ∈ P
    · exact (mem_normalizer_iff.1 hx ⟨q, hq⟩)
    · have h1 : q ∉ Q := fun h => hq (hQP h)
      have h2 : (x : G) * q * (x : G)⁻¹ ∉ Q := fun h => hq (by
        have := P.mul_mem (P.mul_mem (P.inv_mem x.2) (hQP h)) x.2
        simpa [mul_assoc] using this)
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  · rintro ⟨hg, hgP⟩
    refine Subgroup.mem_map.2 ⟨⟨g, hgP⟩, ?_, rfl⟩
    rw [mem_normalizer_iff]
    intro q
    exact mem_normalizer_iff.1 hg q

theorem subgroupOf_normal_of_conj_mem (W A : Subgroup G) (hAn : ∀ w ∈ W, ∀ a ∈ A, w * a * w⁻¹ ∈ A) :
    (A.subgroupOf W).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hAn g g.2 n hn⟩

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
omit [Finite G] in
theorem inf_subgroupOf (A B Y : Subgroup G) :
    (A ⊓ B).subgroupOf Y = A.subgroupOf Y ⊓ B.subgroupOf Y := by
  ext z; simp [Subgroup.mem_subgroupOf]

end

section

open Subgroup
variable {G : Type*} [Group G] {H : Subgroup G} {A : Subgroup G}

theorem normalizer_subgroupOf (hA : A ≤ H) :
    normalizer (A.subgroupOf H : Set H) = (normalizer (A : Set G)).subgroupOf H :=
  (subgroupOf_normalizer_eq hA).symm

end

section

open Subgroup
variable {G : Type*} [Group G] {H : Subgroup G} {A : Subgroup G} {B : Subgroup G}

theorem inf_subgroupOf_eq_subgroupOf_inf : A.subgroupOf H ⊓ B.subgroupOf H = (A ⊓ B).subgroupOf H :=
  (comap_inf _ _ _).symm

end

section

open Subgroup
variable {G : Type*} [Group G] {L : Subgroup G}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem subgroupOf_le_of_le_map {X : Subgroup ↥L} {Z : Subgroup G} (hZ : Z ≤ X.map L.subtype) :
    Z.subgroupOf L ≤ X := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := hZ (Subgroup.mem_subgroupOf.1 hz)
  exact (Subtype.ext hyz : y = z) ▸ hy

end

section

open Subgroup
variable {G : Type} [Group G]

theorem conj_mem_of_normal_subgroupOf {X T : Subgroup G} (hle : X ≤ T)
    (hn : (X.subgroupOf T).Normal) {g : G} (hg : g ∈ T) {x : G} (hx : x ∈ X) :
    g * x * g⁻¹ ∈ X :=
  ((Subgroup.normal_subgroupOf_iff hle).mp hn) x g hx hg

theorem subgroupOf_closure_pair {D : Subgroup G} {t z : G} (ht : t ∈ D) (hz : z ∈ D) :
    closure {(⟨t, ht⟩ : ↥D), (⟨z, hz⟩ : ↥D)} = (closure {t, z}).subgroupOf D := by
  apply Subgroup.map_injective D.subtype_injective
  have hle : closure ({t, z} : Set G) ≤ D := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    exacts [ht, hz]
  rw [MonoidHom.map_closure, Subgroup.map_subgroupOf_eq_of_le hle, Set.image_pair]
  rfl

theorem uc22s218_le_normalizer_map_subtype (K : Subgroup G) (N : Subgroup K) [N.Normal] :
    K ≤ normalizer ((N.map K.subtype : Subgroup G) : Set G) := by
  have h := Subgroup.le_normalizer_map (H := N) K.subtype
  rw [Subgroup.normalizer_eq_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  exact h

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem normal_subgroupOf_of_conj {N X : Subgroup G} (hX : ∀ n ∈ N, ∀ j ∈ X, n * j * n⁻¹ ∈ X) :
    (X.subgroupOf N).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact hX g g.2 n hn⟩

omit [Finite G] in
theorem w183fu_normal_subgroupOf {K H M : Subgroup G} (hK : (K.subgroupOf H).Normal)
    (hKM : K ≤ M) (hMH : M ≤ H) : (K.subgroupOf M).Normal := by
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hKM]
  exact hMH.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer (hKM.trans hMH)).mp hK)

end

section

open Subgroup
variable {G : Type} [Group G] {H : Subgroup G} {L : Subgroup G}

theorem conj_mem_of_subgroupOf (hLH : L ≤ H) (hLn : (L.subgroupOf H).Normal) (h : G) (hh : h ∈ H)
    (l : G) (hl : l ∈ L) : h * l * h⁻¹ ∈ L :=
  (Subgroup.normal_subgroupOf_iff hLH).1 hLn l h hl hh

end

section

open Subgroup
variable {H : Type*} [Group H] {X : Subgroup H} {A : Subgroup H}

theorem resX_normal (hXA : X ≤ A) (hAX : A ≤ normalizer (X : Set H)) :
    (X.subgroupOf A).Normal :=
  (normal_subgroupOf_iff_le_normalizer hXA).mpr hAX

end

section

open Subgroup
variable {S : Type*} [Group S] [Finite S]

omit [Finite S] in
theorem isMulCommutative_subgroupOf_E_of_isMulCommutative {P B : Subgroup S} (hB : IsMulCommutative B) :
    IsMulCommutative (B.subgroupOf P) :=
  ⟨⟨fun x y => by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : B => (t : S))
      (hB.is_comm.comm ⟨((x : P) : S), x.2⟩ ⟨((y : P) : S), y.2⟩)⟩⟩

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem inf_subgroupOf' (P K N : Subgroup X) :
    (P ⊓ K).subgroupOf N = P.subgroupOf N ⊓ K.subgroupOf N :=
  Subgroup.comap_inf _ _ _

end

section

open Subgroup
variable {X : Type} [Group X] {K : Subgroup X} {R : Subgroup X}

theorem comap_subtype_eq {Q : Subgroup ↥K} (hQR : Q.map K.subtype = R) : R.subgroupOf K = Q := by
  rw [← hQR]
  exact Subgroup.comap_map_eq_self_of_injective K.subtype_injective Q

end

section

open Subgroup
variable {X : Type} {X' : Type} [Group X] [Group X'] (e : X ≃* X')

theorem map_inf_equiv (H K : Subgroup X) :
    (H ⊓ K).map e.toMonoidHom = H.map e.toMonoidHom ⊓ K.map e.toMonoidHom :=
  map_inf_eq H K _ e.injective

theorem map_normalizer_equiv (H : Subgroup X) :
    (normalizer (H : Set X)).map e.toMonoidHom =
      normalizer ((H.map e.toMonoidHom : Subgroup X') : Set X') :=
  map_equiv_normalizer_eq H e

end

section

open Subgroup
variable {X : Type} {Y : Type} [Group X] [Group Y]

theorem uc22pwlie_mem_map_iff (e : X ≃* Y) (U : Subgroup X) (y : Y) :
    y ∈ U.map e.toMonoidHom ↔ e.symm y ∈ U :=
  Subgroup.mem_map_equiv

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem normalizer_subgroupOf_eq {S D : Subgroup Y} (hDS : D ≤ S) :
    Subgroup.normalizer ((D.subgroupOf S : Subgroup ↥S) : Set ↥S) =
      (Subgroup.normalizer (D : Set Y)).subgroupOf S := by
  ext x
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h y
    by_cases hy : y ∈ S
    · exact h ⟨y, hy⟩
    · refine ⟨fun hyD => absurd (hDS hyD) hy, fun hxy => absurd ?_ hy⟩
      have hS := S.mul_mem (S.mul_mem (S.inv_mem x.2) (hDS hxy)) x.2
      have : (x : Y)⁻¹ * ((x : Y) * y * (x : Y)⁻¹) * (x : Y) = y := by group
      rwa [this] at hS
  · intro h y
    exact h y

end

section

open Subgroup
variable {Y : Type} {Z : Type} [Group Y] [Group Z] (f : Y ≃* Z) {KY : Subgroup Y} {KZ : Subgroup Z}

theorem fi24in_mem_iff_of_map_eq (hK : KY.map f.toMonoidHom = KZ) {y : Y} :
    f y ∈ KZ ↔ y ∈ KY := by
  rw [← hK, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G]

theorem inf_subgroupOf_self (Z U : Subgroup G) : (Z ⊓ U).subgroupOf U = Z.subgroupOf U := by
  ext x
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  exact ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G] {H : Subgroup G} {M : Type*} [Group M] (ψ : ↥H →* M)

theorem map_subgroupOf_le_normalizer {A B : Subgroup G}
    (hAB : A ≤ Subgroup.normalizer (B : Set G)) :
    (A.subgroupOf H).map ψ ≤
      Subgroup.normalizer (((B.subgroupOf H).map ψ : Subgroup M) : Set M) := by
  rintro _ ⟨a, ha, rfl⟩
  have haN := hAB (Subgroup.mem_subgroupOf.mp ha)
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨a * b * a⁻¹, Subgroup.mem_subgroupOf.mpr ?_, by rw [map_mul, map_mul, map_inv]⟩
    have := (Subgroup.mem_normalizer_iff.mp haN (b : G)).mp (Subgroup.mem_subgroupOf.mp hb)
    simpa using this
  · rintro ⟨b, hb, hbx⟩
    refine ⟨a⁻¹ * b * a, Subgroup.mem_subgroupOf.mpr ?_, ?_⟩
    · have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ haN) (b : G)).mp
        (Subgroup.mem_subgroupOf.mp hb)
      simpa using this
    · rw [map_mul, map_mul, map_inv, hbx]
      group

end

section

open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G]

theorem res822_subgroupOf_normal {L Y : Subgroup G} (_hYL : Y ≤ L) (hY : ∀ g ∈ L, ∀ y ∈ Y, g * y * g⁻¹ ∈ Y) :
    (Y.subgroupOf L).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  exact hY g g.2 n hn

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem subgroupOf_injective_of_le {A B C : Subgroup G} (hA : A ≤ C) (hB : B ≤ C)
    (h : A.subgroupOf C = B.subgroupOf C) : A = B := by
  have h1 := subgroupOf_inj.mp h
  rwa [inf_of_le_left hA, inf_of_le_left hB] at h1

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] [Fintype G] {L : Subgroup G} {H : Subgroup G} [Fintype ↥L]

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem normal_subgroupOf_of_le_normalizer' {L M : Subgroup G}
    (hM : M ≤ Subgroup.normalizer (L : Set G)) : (L.subgroupOf M).Normal :=
  ⟨fun x hx m => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact (Subgroup.mem_normalizer_iff.mp (hM m.2) x).mp hx⟩

end

section

open scoped Pointwise
variable {M : Type} {M' : Type} [Group M] [Group M']

end

section

open scoped Pointwise
variable {Y : Type} [Group Y] [Finite Y] {B : Subgroup Y} {L : Subgroup Y}

omit [Finite Y] in
theorem uc22p22r_mem_normalizer_of_subgroupOf (hBL : B ≤ L) {d : Y} (hd : d ∈ L)
    (h : (⟨d, hd⟩ : ↥L) ∈ Subgroup.normalizer ((B.subgroupOf L : Subgroup ↥L) : Set ↥L)) :
    d ∈ Subgroup.normalizer (B : Set Y) := by
  rw [← Subgroup.subgroupOf_normalizer_eq hBL] at h
  exact Subgroup.mem_subgroupOf.mp h

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem subgroupOf_le_normalizer_subgroupOf {T₁ T₂ L : Subgroup G}
    (h : T₁ ≤ normalizer (T₂ : Set G)) :
    T₁.subgroupOf L ≤ normalizer ((T₂.subgroupOf L : Subgroup L) : Set L) := by
  intro y hy
  rw [mem_normalizer_iff]
  intro z
  simp only [mem_subgroupOf, coe_mul, coe_inv]
  exact mem_normalizer_iff.mp (h (mem_subgroupOf.mp hy)) z

end

section

open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem le_normalizer_subgroupOf {H A B : Subgroup G} (hA : A ≤ Subgroup.normalizer (B : Set G)) :
    A.subgroupOf H ≤ Subgroup.normalizer ((B.subgroupOf H : Subgroup ↥H) : Set ↥H) := by
  intro a ha
  rw [Subgroup.mem_normalizer_iff]
  intro x
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  exact Subgroup.mem_normalizer_iff.1 (hA ha) x

end

section

open scoped commutatorElement
open Subgroup
variable {A : Type*} {A' : Type*} [Group A] [Group A'] (f : A ≃* A')

theorem map_equiv_inf (H K : Subgroup A) :
    (H ⊓ K).map f.toMonoidHom = H.map f.toMonoidHom ⊓ K.map f.toMonoidHom :=
  Subgroup.map_inf_eq H K _ f.injective

theorem map_top_equiv : (⊤ : Subgroup A).map f.toMonoidHom = ⊤ :=
  Subgroup.map_top_of_surjective _ f.surjective

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem normal_inf_subgroupOf {X B : Subgroup G} (hXB : X ≤ normalizer (B : Set G)) :
    ((X ⊓ B).subgroupOf X).Normal := by
  refine ⟨fun n hn x => ?_⟩
  rw [mem_subgroupOf] at hn ⊢
  obtain ⟨hnX, hnB⟩ := mem_inf.mp hn
  simp only [coe_mul, coe_inv]
  exact mem_inf.mpr ⟨mul_mem (mul_mem x.2 hnX) (inv_mem x.2),
    (mem_normalizer_iff.mp (hXB x.2) n).mp hnB⟩

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] {U : Subgroup G} {Φ : Subgroup G}

theorem normal_subgroupOf_of_le_normalizer_set (hΦU : Φ ≤ U) (hUΦ : U ≤ normalizer (Φ : Set G)) :
    (Φ.subgroupOf U).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer hΦU).mpr hUΦ

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem lit_normal_Z {I₁ I₂ : Subgroup G} (hc : ∀ a ∈ I₁, ∀ b ∈ I₂, a * b = b * a) :
    (I₂.subgroupOf I₁).Normal := by
  refine Subgroup.normal_of_le_center fun n hn => ?_
  rw [Subgroup.mem_center_iff]
  intro x
  exact Subtype.ext (hc x x.2 n hn)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem normal_of_conj {N Z : Subgroup G}
    (h : ∀ g ∈ Z, ∀ x ∈ N, g * x * g⁻¹ ∈ N) : (N.subgroupOf Z).Normal :=
  ⟨fun n hn g => h g g.2 n hn⟩

end

section

open scoped commutatorElement
open Subgroup
variable {J : Type*} [Group J] {W : Subgroup J} {A : Subgroup J} {B : Subgroup J}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem normalizer_subgroupOf_of_le (h : A ≤ normalizer (B : Set J)) :
    A.subgroupOf W ≤ normalizer ((B.subgroupOf W : Subgroup ↥W) : Set ↥W) := fun a ha => by
  rw [mem_normalizer_iff]
  intro y
  simp only [mem_subgroupOf]
  simpa using mem_normalizer_iff.1 (h (by simpa [mem_subgroupOf] using ha)) (y : J)

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X]

end

section

open scoped commutatorElement
open Subgroup
variable {Y : Type*} [Group Y] [Finite Y]

end

section

open scoped commutatorElement
variable {D : Type} {C : Type} [Group D] [Group C] (ε : D ≃* C)

theorem lmap_mem_iff {S : Subgroup D} {x : D} : ε x ∈ S.map ε.toMonoidHom ↔ x ∈ S := by
  rw [Subgroup.mem_map_equiv]
  simp

theorem mem_map_symm_iff {S : Subgroup C} {x : D} : x ∈ S.map ε.symm.toMonoidHom ↔ ε x ∈ S := by
  rw [Subgroup.mem_map_equiv]
  simp

end

section

open scoped commutatorElement
variable {E : Type} [Group E] {Gp : Subgroup E} {M : Subgroup E}

theorem burnsideF4m_inf_eq_map {D : Type} [Group D] (Ψ : D ≃* ↥Gp) {P : Subgroup D}
    (h : M.subgroupOf Gp = P.map Ψ.toMonoidHom) :
    Gp ⊓ M = P.map (Gp.subtype.comp Ψ.toMonoidHom) := by
  rw [← Subgroup.map_map, ← h, Subgroup.subgroupOf_map_subtype, inf_comm]

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem eq_top_of_map_subtype_eq {E : Subgroup G} {S : Subgroup ↥E} (h : S.map E.subtype = E) :
    S = ⊤ := by
  rw [eq_top_iff]
  intro e _
  obtain ⟨s, hs, hse⟩ := Subgroup.mem_map.1 (h.ge e.2)
  have : s = e := Subtype.ext hse
  rwa [← this]

theorem map_top_subtype (Q : Subgroup G) : Subgroup.map Q.subtype ⊤ = Q := by
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem soc_mem_normalizer_map {A : Type} [Group A] (φ : G →* A) {H : Subgroup G} {y : G}
    (hy : y ∈ Subgroup.normalizer (H : Set G)) :
    φ y ∈ Subgroup.normalizer ((H.map φ : Subgroup A) : Set A) := by
  rw [Subgroup.mem_normalizer_iff] at hy ⊢
  intro h
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨y * n * y⁻¹, (hy n).mp hn, by simp⟩
  · rintro ⟨m, hm, hmh⟩
    refine ⟨y⁻¹ * m * y, ?_, ?_⟩
    · exact (hy (y⁻¹ * m * y)).mpr (by simpa [mul_assoc] using hm)
    · rw [map_mul, map_mul, map_inv, hmh]
      group

theorem sub_normalizer_eq {N R : Subgroup G} (hRN : R ≤ N) :
    Subgroup.normalizer ((R.subgroupOf N : Subgroup ↥N) : Set ↥N) =
      (Subgroup.normalizer (R : Set G) ⊓ N).subgroupOf N := by
  rw [Subgroup.inf_subgroupOf_right, Subgroup.subgroupOf_normalizer_eq hRN]

theorem subgroupOf_inf_subgroupOf (K J Y : Subgroup G) :
    K.subgroupOf Y ⊓ J.subgroupOf Y = (K ⊓ J).subgroupOf Y := by
  ext x
  simp [Subgroup.mem_subgroupOf]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {H : Subgroup G}

theorem map_closure_pair (x y : H) :
    (Subgroup.closure ({x, y} : Set H)).map H.subtype = Subgroup.closure ({(x : G), (y : G)} : Set G) := by
  rw [MonoidHom.map_closure, Set.image_pair]
  rfl

end

section

open scoped commutatorElement
variable {G' : Type} [Group G']

end

section

open scoped commutatorElement
variable {X : Type*} {T : Type*} [Group X] [Group T]

end

section

open scoped commutatorElement
variable {Γ : Type*} {Γ' : Type*} [Group Γ] [Group Γ']

theorem mem_map_equiv_iff (σ : Γ ≃* Γ') (H : Subgroup Γ) (x : Γ) :
    σ x ∈ H.map σ.toMonoidHom ↔ x ∈ H := by
  simp

end

section

open scoped commutatorElement
variable {Γ : Type} {G : Type} [Group Γ] [Group G] {f : Γ →* G}

theorem map_mem_normalizer_map_iff (hf : Function.Injective f) (V : Subgroup Γ) (a : Γ) :
    f a ∈ Subgroup.normalizer ((V.map f : Subgroup G) : Set G) ↔
      a ∈ Subgroup.normalizer (V : Set Γ) := by
  have h := Subgroup.comap_normalizer_eq_of_le_range (Subgroup.map_le_range f V)
  rw [Subgroup.comap_map_eq_self_of_injective hf] at h
  rw [← h]
  exact Subgroup.mem_comap.symm

end

section

variable {A : Type*} {B : Type*} [Group A] [Group B]

theorem map_mem_normalizer_iff (f : A →* B) (hf : Function.Injective f) (X : Subgroup A)
    (a : A) :
    f a ∈ Subgroup.normalizer ((X.map f : Subgroup B) : Set B) ↔
      a ∈ Subgroup.normalizer (X : Set A) := by
  have h := Subgroup.comap_normalizer_eq_of_le_range (H := X.map f) (f := f)
    (Subgroup.map_le_range f X)
  rw [Subgroup.comap_map_eq_self_of_injective hf] at h
  rw [← Subgroup.mem_comap, h]

end

section

variable {A : Type} {B : Type} [Group A] [Group B]

theorem exists_eq_map_of_le {ι : A →* B} (hι : Function.Injective ι) {L : Subgroup A}
    {U' : Subgroup B} (hU' : U' ≤ L.map ι) : ∃ U : Subgroup A, U ≤ L ∧ U.map ι = U' := by
  refine ⟨U'.comap ι, fun x hx => (Subgroup.mem_map_iff_mem hι).1 (hU' hx), ?_⟩
  exact Subgroup.map_comap_eq_self (hU'.trans (Subgroup.map_le_range _ _))

end

section

variable {E : Type} [Group E] {Gp : Subgroup E}

theorem burnsideF4j_restrict_eq (Y : Subgroup ↥Gp) (Z : Subgroup E) (hZ : Z = Y.map Gp.subtype) :
    Z.subgroupOf Gp =
      (Y.map (Subgroup.topEquiv (G := ↥Gp)).symm.toMonoidHom).map (⊤ : Subgroup ↥Gp).subtype := by
  rw [hZ, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective Gp.subtype_injective,
    Subgroup.map_map]
  have : ((⊤ : Subgroup ↥Gp).subtype.comp (Subgroup.topEquiv (G := ↥Gp)).symm.toMonoidHom) =
      MonoidHom.id ↥Gp := by
    ext x
    rfl
  rw [this, Subgroup.map_id]

end

section

variable {G : Type*} [Group G]

theorem map_le_map_mulEquiv_iff (φ : G ≃* G) {A B : Subgroup G} :
    A.map φ.toMonoidHom ≤ B.map φ.toMonoidHom ↔ A ≤ B :=
  Subgroup.map_le_map_iff_of_injective φ.injective

theorem mem_image_map_subtype_iff {H L : Subgroup G} {S : Set (Subgroup H)} :
    L ∈ (fun L' : Subgroup H => L'.map H.subtype) '' S ↔ L ≤ H ∧ L.subgroupOf H ∈ S := by
  constructor
  · rintro ⟨L', hL', rfl⟩
    refine ⟨Subgroup.map_subtype_le L', ?_⟩
    rwa [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
  · rintro ⟨hLH, hL⟩
    exact ⟨_, hL, Subgroup.map_subgroupOf_eq_of_le hLH⟩

end

section

variable {G : Type*} [Group G] [Finite G]

end

section

variable {G : Type*} [Group G] [Finite G] {G' : Type*} [Group G'] (f : G →* G') {T : Subgroup G}

omit [Finite G] in
theorem map_inf_comap_of_le {E : Subgroup G'} (h : E ≤ T.map f) :
    (T ⊓ E.comap f).map f = E := by
  apply le_antisymm
  · rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    exact hx
  · intro y hy
    obtain ⟨x, hxT, rfl⟩ := h hy
    exact ⟨x, ⟨hxT, hy⟩, rfl⟩

end

section

variable {G : Type*} [Group G] {M : Subgroup G} {A : Subgroup G}

theorem subgroupOf_le_iff {B : Subgroup G} (hA : A ≤ M) :
    A.subgroupOf M ≤ B.subgroupOf M ↔ A ≤ B :=
  ⟨fun h x hx => h (show (⟨x, hA hx⟩ : M) ∈ A.subgroupOf M from hx), fun h _ hx => h hx⟩

end

section

variable {G : Type*} {X : Type*} [Group G] [Group X]

theorem map_comp_mulEquiv (θ : G →* X) (e : G ≃* G) (H : Subgroup G) :
    H.map (θ.comp e.toMonoidHom) = (H.map e.toMonoidHom).map θ :=
  (Subgroup.map_map _ _ _).symm

end

section

variable {G : Type} [Group G]

theorem conj_mem_of_normal {H A : Subgroup G} (hAH : A ≤ H) (hAn : (A.subgroupOf H).Normal)
    {g : G} (hg : g ∈ H) {a : G} (ha : a ∈ A) : g * a * g⁻¹ ∈ A :=
  hAn.conj_mem ⟨a, hAH ha⟩ ha ⟨g, hg⟩

theorem inf_normalizer_subgroupOf {X L : Subgroup G} (hXL : X ≤ L) :
    (L ⊓ Subgroup.normalizer (X : Set G)).subgroupOf L =
      Subgroup.normalizer ((X.subgroupOf L : Subgroup L) : Set L) := by
  ext y
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_normalizer_iff]
  constructor
  · rintro ⟨-, hy⟩ z
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    exact Subgroup.mem_normalizer_iff.1 hy z
  · intro hy
    refine ⟨y.2, Subgroup.mem_normalizer_iff.2 fun z => ?_⟩
    constructor
    · intro hz
      exact (hy ⟨z, hXL hz⟩).1 hz
    · intro hz
      have hzL : z ∈ L := by
        have h1 : y.1 * z * y.1⁻¹ ∈ L := hXL hz
        have h2 : y.1⁻¹ * (y.1 * z * y.1⁻¹) * y.1 ∈ L :=
          L.mul_mem (L.mul_mem (L.inv_mem y.2) h1) y.2
        simpa [mul_assoc] using h2
      exact (hy ⟨z, hzL⟩).2 hz

theorem map_codRestrict_eq {S : Type*} [Group S] (θ : S →* G) (N : Subgroup G)
    (hN : ∀ g, θ g ∈ N) (H : Subgroup S) :
    H.map (θ.codRestrict N hN) = (H.map θ).subgroupOf N := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, hgx⟩
    exact ⟨g, hg, Subtype.ext hgx⟩

theorem map_map_symm_self (σ : G ≃* G) (J : Subgroup G) :
    (J.map σ.symm.toMonoidHom).map σ.toMonoidHom = J := by
  ext y
  rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, MulEquiv.symm_symm,
    MulEquiv.apply_symm_apply]

theorem mem_normalizer_map_subtype_iff {X₀ : Subgroup G} (K : Subgroup ↥X₀) (x : ↥X₀) :
    x ∈ Subgroup.normalizer (K : Set ↥X₀) ↔
      (x : G) ∈ Subgroup.normalizer ((K.map X₀.subtype : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro hx y
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact ⟨x * y' * x⁻¹, (hx y').mp hy', by simp⟩
    · rintro ⟨z, hz, hzy⟩
      have hzy' : (z : G) = (x : G) * y * (x : G)⁻¹ := hzy
      have hz' : (x⁻¹ * z * x : ↥X₀) ∈ K := by
        refine (hx (x⁻¹ * z * x)).mpr ?_
        have e1 : x * (x⁻¹ * z * x) * x⁻¹ = z := by group
        rw [e1]
        exact hz
      refine ⟨x⁻¹ * z * x, hz', ?_⟩
      show (((x⁻¹ * z * x : ↥X₀)) : G) = y
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hzy']
      group
  · intro hx y
    constructor
    · intro hy
      have h1 := (hx (y : G)).mp ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := h1
      have : z = x * y * x⁻¹ := Subtype.ext (by simpa using hzy)
      rwa [← this]
    · intro hy
      have h1 := (hx (y : G)).mpr (by
        refine ⟨x * y * x⁻¹, hy, ?_⟩
        simp)
      obtain ⟨z, hz, hzy⟩ := h1
      have : z = y := Subtype.ext hzy
      rwa [← this]

theorem mem_normalizer_subtype_iff (L : Subgroup G) (S : Subgroup ↥L) (g : ↥L) :
    g ∈ Subgroup.normalizer (S : Set ↥L) ↔
      (g : G) ∈ Subgroup.normalizer ((S.map L.subtype : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro hg x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨g * h * g⁻¹, (hg h).mp hh, rfl⟩
    · rintro ⟨k, hk, hkx⟩
      have hkx' : (k : G) = (g : G) * x * (g : G)⁻¹ := hkx
      have hxL : x ∈ L := by
        have : x = (g : G)⁻¹ * (k : G) * g := by rw [hkx']; group
        rw [this]
        exact L.mul_mem (L.mul_mem (L.inv_mem g.2) k.2) g.2
      refine ⟨⟨x, hxL⟩, ?_, rfl⟩
      refine (hg ⟨x, hxL⟩).mpr ?_
      have : g * ⟨x, hxL⟩ * g⁻¹ = k := Subtype.ext (by simp [hkx'])
      rw [this]
      exact hk
  · intro hg h
    have h1 := hg (h : G)
    constructor
    · intro hh
      obtain ⟨k, hk, hkx⟩ := h1.mp ⟨h, hh, rfl⟩
      have : k = g * h * g⁻¹ := Subtype.ext (by simpa using hkx)
      rw [← this]
      exact hk
    · intro hh
      obtain ⟨k, hk, hkx⟩ := h1.mpr ⟨g * h * g⁻¹, hh, rfl⟩
      have : k = h := Subtype.ext hkx
      rw [← this]
      exact hk

theorem subgroupOf_inf_normal {H M Y : Subgroup G} (hH : (H.subgroupOf M).Normal) :
    ((H ⊓ Y).subgroupOf (M ⊓ Y)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hn' : (n : G) ∈ H ⊓ Y := Subgroup.mem_subgroupOf.1 hn
  have hm : (n : G) ∈ M := (inf_le_left : M ⊓ Y ≤ M) n.2
  have hgM : (g : G) ∈ M := (inf_le_left : M ⊓ Y ≤ M) g.2
  have hgY : (g : G) ∈ Y := (inf_le_right : M ⊓ Y ≤ Y) g.2
  have h1 : (g : G) * n * (g : G)⁻¹ ∈ H := by
    have := hH.conj_mem ⟨n, hm⟩ (Subgroup.mem_subgroupOf.2 hn'.1) ⟨g, hgM⟩
    simpa using Subgroup.mem_subgroupOf.1 this
  have h2 : (g : G) * n * (g : G)⁻¹ ∈ Y :=
    Y.mul_mem (Y.mul_mem hgY hn'.2) (Y.inv_mem hgY)
  refine Subgroup.mem_subgroupOf.2 ?_
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  exact ⟨h1, h2⟩

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem map_subtype_normalizer_subgroupOf {X U : Subgroup G} (hUX : U ≤ X) :
    (Subgroup.normalizer ((U.subgroupOf X : Subgroup X) : Set X)).map X.subtype =
      X ⊓ Subgroup.normalizer (U : Set G) := by
  rw [← Subgroup.subgroupOf_normalizer_eq hUX, Subgroup.subgroupOf_map_subtype, inf_comm]

omit [Finite G] in
theorem normal_subgroupOf_map_subtype {X : Subgroup G} {A B : Subgroup ↥X} (hAB : A ≤ B)
    (h : (A.subgroupOf B).Normal) :
    ((A.map X.subtype).subgroupOf (B.map X.subtype)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  obtain ⟨a, ha, hae⟩ := hn
  obtain ⟨b, hb, hbe⟩ := g.2
  have key := h.conj_mem ⟨a, hAB ha⟩ (by simpa [Subgroup.mem_subgroupOf] using ha) ⟨b, hb⟩
  rw [Subgroup.mem_subgroupOf] at key
  refine ⟨_, key, ?_⟩
  simp [← hae, ← hbe]

omit [Finite G] in
theorem normalizer_map_subtype_subgroupOf {L : Subgroup G} (T : Subgroup ↥L) :
    (Subgroup.normalizer ((T.map L.subtype : Subgroup G) : Set G)).subgroupOf L =
      Subgroup.normalizer (T : Set ↥L) := by
  apply le_antisymm
  · have h := Subgroup.le_normalizer_comap (H := T.map L.subtype) L.subtype
    rwa [Subgroup.comap_map_eq_self_of_injective L.subtype_injective] at h
  · intro g hg
    exact Subgroup.le_normalizer_map L.subtype ⟨g, hg, rfl⟩

end

section

variable {G : Type} [Group G] {U : Subgroup G} {Z : Subgroup G}

theorem normal_subgroupOf_of_le (hZU : Z ≤ U) (hUZ : U ≤ Subgroup.normalizer (Z : Set G)) :
    (Z.subgroupOf U).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer hZU).mpr hUZ

end

section

variable {G : Type} {G' : Type} [Group G] [Group G'] {f : G →* G'}

theorem mem_normalizer_map_iff_of_injective (hf : Function.Injective f) {P : Subgroup G} {g : G} :
    f g ∈ Subgroup.normalizer (P.map f : Set G') ↔ g ∈ Subgroup.normalizer (P : Set G) := by
  simp only [Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    have := h (f x)
    rw [← map_mul, ← map_inv, ← map_mul, Subgroup.mem_map_iff_mem hf,
      Subgroup.mem_map_iff_mem hf] at this
    exact this
  · intro h y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g * x * g⁻¹, (h x).mp hx, by simp⟩
    · rintro ⟨z, hz, hzy⟩
      have hy : y = f (g⁻¹ * z * g) := by
        rw [map_mul, map_mul, map_inv, hzy]
        group
      rw [hy]
      refine ⟨g⁻¹ * z * g, (h _).mpr ?_, rfl⟩
      simpa [mul_assoc] using hz

end

section

variable {P : Type} {G : Type} [Group P] [Group G]

theorem tr_map_inf {θ : P →* G} (hθ : Function.Injective θ) (A B : Subgroup P) :
    (A ⊓ B).map θ = A.map θ ⊓ B.map θ :=
  (Subgroup.map_inf_eq A B θ hθ)

end

section

variable {S : Type} {S' : Type} [Group S] [Group S']

end

section

variable {V : Type*} {X : Type*} [Group X] [MulAction X V] {Z : Type*} [Group Z] {v : V} {Xv : Subgroup X} {Xe : Subgroup X} (hXv : ∀ g, g ∈ Xv ↔ g • v = v) (p : Z →* X) {Zv : Subgroup Z} {Ze : Subgroup Z} (hinje : Set.InjOn p Ze) (hime : Ze.map p = Xe) (hve : Xv ⊓ Xe ≤ (Zv ⊓ Ze).map p)

include hXv hinje hime hve in
theorem mem_v_of_mem_w {z : Z} (hz : z ∈ Ze) (hzv : p z • v = v) : z ∈ Zv := by
  obtain ⟨c, hc, hcz⟩ := hve ⟨(hXv _).2 hzv, hime ▸ Subgroup.mem_map_of_mem p hz⟩
  rw [← hinje hc.2 hz hcz]
  exact hc.1

end

section

variable {X : Type*} [Group X]

theorem mc_normalizer_subgroupOf {B K : Subgroup X} (hBK : B ≤ K) :
    Subgroup.normalizer ((B.subgroupOf K : Subgroup ↥K) : Set ↥K) =
      (K ⊓ Subgroup.normalizer (B : Set X)).subgroupOf K := by
  ext g
  simp only [Subgroup.mem_normalizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  constructor
  · intro h
    refine ⟨g.2, fun b => ?_⟩
    constructor
    · intro hb
      have := (h ⟨b, hBK hb⟩).1 hb
      simpa using this
    · intro hb
      have hbK : b ∈ K := by
        have : (g : X)⁻¹ * ((g : X) * b * (g : X)⁻¹) * (g : X) = b := by group
        rw [← this]
        exact K.mul_mem (K.mul_mem (K.inv_mem g.2) (hBK hb)) g.2
      have := (h ⟨b, hbK⟩).2 hb
      simpa using this
  · rintro ⟨-, h⟩ b
    have := h (b : X)
    simpa using this

end

section

variable {Y : Type} [Group Y]

set_option linter.unusedSectionVars false in
theorem le_normalizer_map_subtype_of_normal {H : Subgroup Y} {P : Subgroup H} (hP : P.Normal) :
    H ≤ Subgroup.normalizer (P.map H.subtype : Set Y) := by
  refine Subgroup.le_normalizer_iff.mpr fun h hh k hk => ?_
  obtain ⟨p, hp, rfl⟩ := hk
  exact ⟨⟨h, hh⟩ * p * ⟨h, hh⟩⁻¹, hP.conj_mem p hp _, rfl⟩

end

section

variable {Γ : Type*} [Group Γ]

theorem eq_of_subgroupOf_eq {G X Y : Subgroup Γ} (hX : X ≤ G) (hY : Y ≤ G)
    (h : X.subgroupOf G = Y.subgroupOf G) : X = Y := by
  rw [← Subgroup.map_subgroupOf_eq_of_le hX, ← Subgroup.map_subgroupOf_eq_of_le hY, h]

end

section

theorem bmdual_comap_map_eq_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (K : Subgroup G) :
    Subgroup.comap f (Subgroup.map f K) = K := by
  apply le_antisymm
  · intro x hx
    obtain ⟨k, hk, hkx⟩ := Subgroup.mem_map.mp hx
    rw [← hf hkx]
    exact hk
  · intro x hx
    exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩

theorem comap_closure_eq_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (s : Set H) (hs : s ⊆ Set.range f) :
    Subgroup.comap f (Subgroup.closure s) = Subgroup.closure (f ⁻¹' s) := by
  apply Subgroup.map_injective hf
  rw [Subgroup.map_comap_eq, MonoidHom.map_closure, Set.image_preimage_eq_inter_range,
    Set.inter_eq_left.mpr hs]
  exact inf_eq_right.mpr ((Subgroup.closure_le f.range).mpr hs)

theorem comap_toMonoidHom_eq_map_symm {N G' : Type*} [Group N] [Group G'] (f : N ≃* G')
    (S : Subgroup G') : S.comap f.toMonoidHom = S.map f.symm.toMonoidHom :=
  Subgroup.comap_equiv_eq_map_symm f S

theorem cr23_map_normalizer {X : Type} [Group X] {H : Subgroup X} (K : Subgroup H) :
    (Subgroup.normalizer K).map H.subtype =
      H ⊓ Subgroup.normalizer ((K.map H.subtype : Subgroup X) : Set X) := by
  have hK : K.map H.subtype ≤ H := Subgroup.map_subtype_le K
  have hsub : (K.map H.subtype).subgroupOf H = K := by
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hxy : y = x := H.subtype_injective hyx
      rwa [hxy] at hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  calc (Subgroup.normalizer K).map H.subtype
      = ((Subgroup.normalizer (K.map H.subtype)).subgroupOf H).map H.subtype := by
        rw [Subgroup.subgroupOf_normalizer_eq hK, hsub]
    _ = Subgroup.normalizer (K.map H.subtype) ⊓ H := Subgroup.subgroupOf_map_subtype _ _
    _ = H ⊓ Subgroup.normalizer (K.map H.subtype) := inf_comm _ _

open Subgroup in
theorem eq_bot_of_subgroupOf_eq_bot' {B : Type*} [Group B] {K N : Subgroup B}
    (hKN : K ≤ N) (hK : K.subgroupOf N = ⊥) : K = ⊥ := by
  rw [← map_subgroupOf_eq_of_le hKN, hK, Subgroup.map_bot]

theorem eq_top_of_le_map {G : Type*} [Group G] {S : Subgroup G}
    {M : Subgroup S} (h : S ≤ M.map S.subtype) : M = ⊤ :=
  eq_top_iff.2 fun g _ => by
    obtain ⟨m, hm, hmg⟩ := h g.2
    have hmg' : m = g := Subtype.ext hmg
    rwa [← hmg']

theorem f13_normalizer_map {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    (U : Subgroup X) (b : X) (hb : b ∈ Subgroup.normalizer (U : Set X)) :
    f b ∈ Subgroup.normalizer ((U.map f : Subgroup Y) : Set Y) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have key : ∀ u, u ∈ U ↔ b * u * b⁻¹ ∈ U := fun u => (Subgroup.mem_normalizer_iff.1 hb u)
  constructor
  · intro hy
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hy
    exact Subgroup.mem_map.2 ⟨b * u * b⁻¹, (key u).1 hu, by simp [map_mul, map_inv]⟩
  · intro hy
    obtain ⟨v, hv, hvy⟩ := Subgroup.mem_map.1 hy
    refine Subgroup.mem_map.2 ⟨b⁻¹ * v * b, ?_, ?_⟩
    · apply (key (b⁻¹ * v * b)).2
      have e : b * (b⁻¹ * v * b) * b⁻¹ = v := by group
      rw [e]
      exact hv
    · rw [map_mul, map_mul, map_inv, hvy]
      group

theorem fePSU_isSubnormal_subgroupOf_map_normal {H G : Type} [Group H] [Group G] (f : H →* G)
    {A B : Subgroup H} (hAB : A ≤ B) (hn : (A.subgroupOf B).Normal) :
    ((A.map f).subgroupOf (B.map f)).Normal := by
  rw [Subgroup.normal_subgroupOf_iff (Subgroup.map_mono hAB)]
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  exact ⟨b * a * b⁻¹, (Subgroup.normal_subgroupOf_iff hAB).mp hn a b ha hb, by simp⟩

theorem g211s_T0_subgroupOf {G : Type} [Group G] {X R : Subgroup G} (hRX : R ≤ X) :
    (X ⊓ Subgroup.normalizer (R : Set G)).subgroupOf X =
      Subgroup.normalizer (R.subgroupOf X) := by
  ext y
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  constructor
  · rintro ⟨-, hyR⟩
    rw [Subgroup.mem_normalizer_iff]
    intro h
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    exact Subgroup.mem_normalizer_iff.mp hyR (h : G)
  · intro hy
    refine ⟨y.2, ?_⟩
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · intro hg
      have hgX : (⟨g, hRX hg⟩ : ↥X) ∈ R.subgroupOf X := Subgroup.mem_subgroupOf.mpr hg
      have h := (Subgroup.mem_normalizer_iff.mp hy (⟨g, hRX hg⟩ : ↥X)).mp hgX
      exact Subgroup.mem_subgroupOf.mp h
    · intro hg
      have hgX : g ∈ X := by
        have h : g = (y : G)⁻¹ * ((y : G) * g * (y : G)⁻¹) * (y : G) := by group
        rw [h]
        exact X.mul_mem (X.mul_mem (X.inv_mem y.2) (hRX hg)) y.2
      have hmem : y * (⟨g, hgX⟩ : ↥X) * y⁻¹ ∈ R.subgroupOf X := by
        rw [Subgroup.mem_subgroupOf]
        exact hg
      exact Subgroup.mem_subgroupOf.mp
        ((Subgroup.mem_normalizer_iff.mp hy (⟨g, hgX⟩ : ↥X)).mpr hmem)

theorem ggShAux_isCyclic_map_of_isCyclic {L' R : Type} [Group L'] [Group R] (P : Subgroup L')
    (hP : IsCyclic P) (ψ : L' →* R) : IsCyclic (P.map ψ) := by
  have : IsCyclic P := hP
  exact isCyclic_of_surjective (ψ.subgroupMap P) (MonoidHom.subgroupMap_surjective ψ P)

theorem ggStB_map_inf {K G : Type*} [Group K] [Group G] (f : K →* G)
    (hf : Function.Injective f) (A B : Subgroup K) :
    (A ⊓ B).map f = A.map f ⊓ B.map f :=
  Subgroup.map_inf A B f hf

theorem isMulCommutative_map_conjSub {Y Z : Type*} [Group Y] [Group Z] {A : Subgroup Y}
    (hA : IsMulCommutative A) (f : Y →* Z) : IsMulCommutative (A.map f) :=
  ⟨⟨by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    apply Subtype.ext
    have h := hA.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩
    have h' : a * b = b * a := congrArg Subtype.val h
    show f a * f b = f b * f a
    rw [← map_mul, ← map_mul, h']⟩⟩

theorem isMulCommutative_map_iff_of_injective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (S : Subgroup G) :
    IsMulCommutative (S.map f) ↔ IsMulCommutative S := by
  rw [isMulCommutative_iff, isMulCommutative_iff]
  constructor
  · intro h a b
    have h1 := h ⟨f a, Subgroup.mem_map_of_mem f a.2⟩ ⟨f b, Subgroup.mem_map_of_mem f b.2⟩
    have h2 : f ((a : G) * b) = f ((b : G) * a) := by
      simpa [map_mul] using congrArg Subtype.val h1
    exact Subtype.ext (hf h2)
  · intro h a b
    obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.1 a.2
    obtain ⟨y, hy, hyb⟩ := Subgroup.mem_map.1 b.2
    apply Subtype.ext
    show (a : H) * b = b * a
    rw [← hxa, ← hyb, ← map_mul, ← map_mul]
    have := congrArg (fun z : S => f z) (h ⟨x, hx⟩ ⟨y, hy⟩)
    simpa using this

theorem kdr_map_subgroupOf {S S' : Type} [Group S] [Group S'] (e : S ≃* S')
    (X K : Subgroup S) :
    (K.subgroupOf X).map (X.equivMapOfInjective e.toMonoidHom e.injective).toMonoidHom =
      (K.map e.toMonoidHom).subgroupOf (X.map e.toMonoidHom) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subgroup.mem_subgroupOf]
    exact ⟨x.1, Subgroup.mem_subgroupOf.1 hx, rfl⟩
  · intro hy
    rw [Subgroup.mem_subgroupOf] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨w, hwX, hwy⟩ := y.2
    have hzw : z = w := e.injective (hzy.trans hwy.symm)
    have hzX : z ∈ X := by
      rw [hzw]
      exact hwX
    exact ⟨⟨z, hzX⟩, Subgroup.mem_subgroupOf.2 hz, Subtype.ext hzy⟩

theorem le_map_subtype_of_subgroupOf_le {Y : Type*} [Group Y] {X K : Subgroup Y}
    {E : Subgroup ↥X} (hKX : K ≤ X) (hKE : K.subgroupOf X ≤ E) : K ≤ E.map X.subtype := by
  intro k hk
  exact Subgroup.mem_map.mpr ⟨⟨k, hKX hk⟩, hKE hk, rfl⟩

theorem map_comm_of_comm {M N : Type} [Group M] [Group N] (π : M →* N) {A : Subgroup M} {x : M}
    (h : ∀ s ∈ A, x * s = s * x) : ∀ l ∈ A.map π, π x * l = l * π x := by
  rintro _ ⟨s, hs, rfl⟩
  rw [← map_mul, ← map_mul, h s hs]

theorem map_inf_normalizer_mulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂] (f : H₁ ≃* H₂)
    (X Y : Subgroup H₁) :
    (X ⊓ Subgroup.normalizer (Y : Set H₁)).map f.toMonoidHom =
      X.map f.toMonoidHom ⊓ Subgroup.normalizer ((Y.map f.toMonoidHom : Subgroup H₂) : Set H₂) := by
  rw [Subgroup.map_inf _ _ _ f.injective, Subgroup.map_equiv_normalizer_eq]

theorem map_map_symm_conj {X Y : Type*} [Group X] [Group Y] (φ : X ≃* Y) (β : Y ≃* Y)
    (Q : Subgroup Y) :
    (Q.map β.toMonoidHom).map φ.symm.toMonoidHom =
      (Q.map φ.symm.toMonoidHom).map (φ.trans (β.trans φ.symm)).toMonoidHom := by
  ext x
  simp

theorem map_subgroupMap_subgroupOf {G H : Type*} [Group G] [Group H] (f : G →* H)
    {K E : Subgroup G} (hKE : K ≤ E) :
    (K.subgroupOf E).map (f.subgroupMap E) = (K.map f).subgroupOf (E.map f) := by
  ext ⟨y, hy⟩
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨⟨x, hxE⟩, hxK, hxy⟩
    refine ⟨x, hxK, ?_⟩
    have := congrArg Subtype.val hxy
    exact this
  · rintro ⟨x, hxK, hxy⟩
    refine ⟨⟨x, hKE hxK⟩, hxK, ?_⟩
    apply Subtype.ext
    exact hxy

theorem map_subgroupOf_equivMapOfInjective_ea7b {D E : Type*} [Group D] [Group E]
    (f : D →* E) (hf : Function.Injective f) (X Y₀ : Subgroup D) :
    (Y₀.subgroupOf X).map (X.equivMapOfInjective f hf).toMonoidHom =
      (Y₀.map f).subgroupOf (X.map f) := by
  let eX : ↥X ≃* ↥(X.map f) := X.equivMapOfInjective f hf
  ext y
  constructor
  · intro hy
    obtain ⟨y₀, hy₀, hyy⟩ := Subgroup.mem_map.mp hy
    rw [Subgroup.mem_subgroupOf] at hy₀ ⊢
    exact Subgroup.mem_map.mpr ⟨(y₀ : D), hy₀, congrArg Subtype.val hyy⟩
  · intro hy
    rw [Subgroup.mem_subgroupOf] at hy
    obtain ⟨y₀, hy₀, hyy⟩ := Subgroup.mem_map.mp hy
    obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
    have hy0x : y₀ = x := hf (by rw [hyy, hxy])
    exact Subgroup.mem_map.mpr ⟨⟨y₀, hy0x ▸ hx⟩, hy₀, Subtype.ext hyy⟩

theorem map_subgroupOf_ne_bot_Tor4 {Y : Type} [Group Y] {N D : Subgroup Y} (hDN : D ≤ N)
    (hD1 : D ≠ ⊥) : D.subgroupOf N ≠ ⊥ := by
  intro hbot
  rw [Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_eq_left.mpr hDN] at hbot
  exact hD1 hbot

open scoped Pointwise commutatorElement in
/-- Restriction commutes with double `subgroupOf`, through the canonical
equivalence between `H.subgroupOf A` and `H`. -/
theorem map_subgroupOf_subgroupOf_eq
    {G : Type u} [Group G] {E A H : Subgroup G}
    (hEH : E ≤ H) (hHA : H ≤ A) :
    ((E.subgroupOf A).subgroupOf (H.subgroupOf A)).map
      (Subgroup.subgroupOfEquivOfLe hHA).toMonoidHom = E.subgroupOf H := by
  ext x
  constructor
  · intro hx
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hyE : (y.1 : G) ∈ E := by
      have hy1 := (Subgroup.mem_subgroupOf).mp hy
      exact (Subgroup.mem_subgroupOf).mp hy1
    exact (Subgroup.mem_subgroupOf).mpr hyE
  · intro hx
    have hxE : (x : G) ∈ E := (Subgroup.mem_subgroupOf).mp hx
    refine Subgroup.mem_map.mpr ⟨?_, ?_, ?_⟩
    · exact ⟨⟨x, hHA (hEH hxE)⟩, by
        change (x : G) ∈ H
        exact hEH hxE⟩
    · rw [Subgroup.mem_subgroupOf]
      rw [Subgroup.mem_subgroupOf]
      exact hxE
    · apply Subtype.ext
      rfl

theorem map_subtype_comp {G : Type} [Group G] {K : Type} [Group K] {H : Subgroup G}
    (Ψ : K →* ↥H) (S : Subgroup K) (T : Subgroup ↥H) (h : S.map Ψ = T) :
    S.map (H.subtype.comp Ψ) = T.map H.subtype := by
  rw [← Subgroup.map_map, h]

theorem mem_iff_of_map_eq_na {M N : Type} [Group M] [Group N] {H P : Subgroup M}
    {K S : Subgroup N} (φ : ↥H ≃* ↥K)
    (hφ : (P.subgroupOf H).map φ.toMonoidHom = S.subgroupOf K) (x : M) (hx : x ∈ H) :
    x ∈ P ↔ ((φ ⟨x, hx⟩ : ↥K) : N) ∈ S := by
  constructor
  · intro hxP
    have h1 : φ ⟨x, hx⟩ ∈ (P.subgroupOf H).map φ.toMonoidHom :=
      Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr hxP)
    rw [hφ] at h1
    exact Subgroup.mem_subgroupOf.mp h1
  · intro hS
    have h1 : φ ⟨x, hx⟩ ∈ S.subgroupOf K := Subgroup.mem_subgroupOf.mpr hS
    rw [← hφ] at h1
    obtain ⟨y, hy, hyeq⟩ := Subgroup.mem_map.mp h1
    have hyx : y = ⟨x, hx⟩ := φ.injective hyeq
    have hy' : (y : M) ∈ P := Subgroup.mem_subgroupOf.mp hy
    rw [hyx] at hy'
    exact hy'

theorem normalMapSubgroupOf {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    (M N : Subgroup X) (hNM : N ≤ M) (hN : (N.subgroupOf M).Normal) :
    ((N.map f).subgroupOf (M.map f)).Normal := by
  constructor
  intro n hn g
  obtain ⟨m, hm, hmg⟩ := Subgroup.mem_map.mp g.2
  obtain ⟨k, hk, hkn⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hn)
  have hkm : m * k * m⁻¹ ∈ N := by
    have h1 := hN.conj_mem ⟨k, hNM hk⟩ (Subgroup.mem_subgroupOf.mpr hk) ⟨m, hm⟩
    exact Subgroup.mem_subgroupOf.mp h1
  have e : ((g * n * g⁻¹ : ↥(M.map f)) : Y) = f (m * k * m⁻¹) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hmg, hkn]
  rw [Subgroup.mem_subgroupOf, e]
  exact Subgroup.mem_map_of_mem f hkm

theorem normalizer_map_subtype_le {group : Type*} [Group group]
    (subgroup : Subgroup group) (internal : Subgroup subgroup) :
    (Subgroup.normalizer (internal : Set subgroup)).map subgroup.subtype ≤
      Subgroup.normalizer (internal.map subgroup.subtype : Set group) := by
  intro element element_mem
  obtain ⟨original, normalizes, equal_image⟩ := Subgroup.mem_map.mp element_mem
  rw [← equal_image]
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  have invariant : internal.map (MulAut.conj original).toMonoidHom = internal :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp normalizes
  have intertwines : (MulAut.conj original.val).toMonoidHom.comp subgroup.subtype =
      subgroup.subtype.comp (MulAut.conj original).toMonoidHom := by
    ext acting
    rfl
  change (internal.map subgroup.subtype).map (MulAut.conj original.val).toMonoidHom = _
  rw [Subgroup.map_map, intertwines, ← Subgroup.map_map, invariant]

theorem not_isCyclic_map {A B : Type*} [Group A] [Group B] {S : Subgroup A} (f : A →* B)
    (hf : Function.Injective f) (h : ¬ IsCyclic S) : ¬ IsCyclic (S.map f) :=
  fun hc => h ((MulEquiv.isCyclic (S.equivMapOfInjective f hf)).2 hc)

theorem om8_map_normalizer_le {M N : Type*} [Group M] [Group N] (f : M →* N)
    (K : Subgroup M) :
    (Subgroup.normalizer K).map f ≤ Subgroup.normalizer (K.map f) := by
  rintro _ ⟨g, hg, rfl⟩
  have hg' : ∀ x, x ∈ K ↔ g * x * g⁻¹ ∈ K := Subgroup.mem_normalizer_iff.mp hg
  refine Subgroup.mem_normalizer_iff.mpr fun y => ⟨?_, ?_⟩
  · intro hy
    obtain ⟨x, hx, hxval⟩ := Subgroup.mem_map.mp hy
    exact ⟨g * x * g⁻¹, (hg' x).mp hx, by rw [map_mul, map_mul, map_inv, hxval]⟩
  · intro hy
    obtain ⟨x, hx, hxval⟩ := Subgroup.mem_map.mp hy
    refine ⟨g⁻¹ * x * g, (hg' (g⁻¹ * x * g)).mpr ?_, ?_⟩
    · rw [show g * (g⁻¹ * x * g) * g⁻¹ = x by group]; exact hx
    · rw [map_mul, map_mul, map_inv, hxval]; group

theorem pca_comm_map {G K : Type} [Group G] [Group K] (f : G →* K) {T : Subgroup G}
    (h : IsMulCommutative T) : IsMulCommutative (T.map f) := by
  rw [isMulCommutative_iff] at h ⊢
  rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  apply Subtype.ext
  have := congrArg Subtype.val (h ⟨x, hx⟩ ⟨y, hy⟩)
  simp only [Subgroup.coe_mul] at this ⊢
  rw [← map_mul, ← map_mul, this]

theorem s16h_isCyclic_of_map_subtype {S : Type*} [Group S] {H : Subgroup S}
    {P : Subgroup H} (hc : IsCyclic ↥(P.map H.subtype)) : IsCyclic ↥P :=
  isCyclic_of_surjective
    (Subgroup.equivMapOfInjective P H.subtype H.subtype_injective).symm.toMonoidHom
    (Subgroup.equivMapOfInjective P H.subtype H.subtype_injective).symm.surjective

theorem section14_subgroupOf_eq_bot_of_eq_bot
    {G : Type u} [Group G] {C U : Subgroup G} (hC : C = ⊥) :
    C.subgroupOf U = ⊥ := by
  subst C
  ext x
  simp

theorem shapeAct_map_le_normalizer_iff {G H : Type} [Group G] [Group H]
    (e : G →* H) (he : Function.Injective e) (E C : Subgroup G) :
    E.map e ≤ Subgroup.normalizer (C.map e : Set H) ↔
      E ≤ Subgroup.normalizer (C : Set G) := by
  constructor
  · intro h
    have h' : E ≤ (Subgroup.normalizer (C.map e : Set H)).comap e :=
      Subgroup.map_le_iff_le_comap.mp h
    rwa [Subgroup.comap_normalizer_eq_of_le_range (Subgroup.map_le_range e C),
      Subgroup.comap_map_eq_self_of_injective he] at h'
  · intro h
    exact (Subgroup.map_mono h).trans (Subgroup.le_normalizer_map e)

lemma spUCited_map_inf_normalizer {L L' : Type} [Group L] [Group L'] (φ : L ≃* L')
    (H X : Subgroup L) :
    (H ⊓ Subgroup.normalizer (X : Set L)).map φ.toMonoidHom
      = H.map φ.toMonoidHom
        ⊓ Subgroup.normalizer ((X.map φ.toMonoidHom : Subgroup L') : Set L') := by
  rw [Subgroup.map_inf H (Subgroup.normalizer (X : Set L)) φ.toMonoidHom φ.injective,
    Subgroup.map_equiv_normalizer_eq]

theorem subgroupOfEquiv_map
    {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) (L : Subgroup G) :
    (L.subgroupOf H).map (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom =
      (L.subgroupOf K).subgroupOf (H.subgroupOf K) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    have hxL : (x : G) ∈ L := Subgroup.mem_subgroupOf.mp hx
    simpa using hxL
  · intro hy
    have hyL : (y : G) ∈ L := by
      exact Subgroup.mem_subgroupOf.mp (Subgroup.mem_subgroupOf.mp hy)
    have hyH : (y : G) ∈ H := by
      exact Subgroup.mem_subgroupOf.mp y.2
    refine ⟨⟨(y : G), hyH⟩, Subgroup.mem_subgroupOf.mpr hyL, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simp

lemma subgroupOf_closure_image {G : Type*} [Group G] {C : Subgroup G} (S : Set C) :
    (Subgroup.closure (C.subtype '' S)).subgroupOf C = Subgroup.closure S := by
  rw [← MonoidHom.map_closure]
  exact Subgroup.comap_map_eq_self_of_injective C.subtype_injective _

theorem subgroupOf_disjoint {G : Type*} [Group G] {H K Q : Subgroup G}
    (hKQ : K ⊓ Q = ⊥) : (K.subgroupOf H) ⊓ (Q.subgroupOf H) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  have hxK : (x : G) ∈ K := Subgroup.mem_subgroupOf.mp (Subgroup.mem_inf.mp hx).1
  have hxQ : (x : G) ∈ Q := Subgroup.mem_subgroupOf.mp (Subgroup.mem_inf.mp hx).2
  have h : (x : G) ∈ K ⊓ Q := Subgroup.mem_inf.mpr ⟨hxK, hxQ⟩
  rw [hKQ] at h
  exact Subtype.ext (Subgroup.mem_bot.mp h)

theorem subgroupOf_le_subgroupOf_iff_print {G : Type} [Group G] {X Y H : Subgroup G}
    (hX : X ≤ H) (hY : Y ≤ H) : X.subgroupOf H ≤ Y.subgroupOf H ↔ X ≤ Y := by
  constructor
  · intro h
    have h' := Subgroup.map_mono (f := H.subtype) h
    rwa [Subgroup.map_subgroupOf_eq_of_le hX, Subgroup.map_subgroupOf_eq_of_le hY] at h'
  · exact Subgroup.subgroupOf_mono H

open scoped Pointwise commutatorElement in
/-- Restriction of a normalizer-containment to `subgroupOf A`. -/
theorem subgroup_normalizer_of_le_normalizer
    {G : Type u} [Group G] {H S A : Subgroup G}
    (hH : H ≤ Subgroup.normalizer (S : Set G)) :
    H.subgroupOf A ≤ Subgroup.normalizer ((S.subgroupOf A : Subgroup (↥A)) : Set (↥A)) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have hxH : (x : G) ∈ H := (Subgroup.mem_subgroupOf).mp hx
  have hxN : (x : G) ∈ Subgroup.normalizer (S : Set G) := hH hxH
  rw [Subgroup.mem_normalizer_iff] at hxN
  constructor
  · intro hy
    simpa [Subgroup.mem_subgroupOf] using (hxN (y : G)).1 hy
  · intro hy
    simpa [Subgroup.mem_subgroupOf] using (hxN (y : G)).2 hy

theorem tnc_mem_normalizer_subgroupOf
    {M : Type} [Group M] {C0 H : Subgroup M} (hHle : H ≤ C0) {h₀ : M} (hhC : h₀ ∈ C0)
    (hh : h₀ ∈ Subgroup.normalizer (H : Set M)) :
    (⟨h₀, hhC⟩ : C0) ∈ Subgroup.normalizer (H.subgroupOf C0) := by
  rw [← Subgroup.subgroupOf_normalizer_eq hHle]
  exact hh

theorem uc22pwsu3_map_normalizer_le {X Y : Type} [Group X] [Group Y]
    (f : X →* Y) (A : Subgroup X) :
    (Subgroup.normalizer A).map f ≤ Subgroup.normalizer ((A.map f : Subgroup Y) : Set Y) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ∀ h, h ∈ A ↔ x * h * x⁻¹ ∈ A := (Subgroup.mem_normalizer_iff).mp hx
  refine (Subgroup.mem_normalizer_iff).mpr ?_
  intro y
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa only [map_mul, map_inv] using Subgroup.mem_map_of_mem f ((hx' a).mp ha)
  · rintro ⟨b, hb, hb_eq⟩
    refine ⟨x⁻¹ * b * x, ?_, ?_⟩
    · exact (hx' (x⁻¹ * b * x)).mpr (by
        have h : x * (x⁻¹ * b * x) * x⁻¹ = b := by group
        rw [h]; exact hb)
    · rw [show f (x⁻¹ * b * x) = (f x)⁻¹ * f b * f x by simp only [map_mul, map_inv],
        hb_eq]
      group

theorem uc22r3e5c_transport_le_normalizer {S M : Type*} [Group S] [Group M]
    (ε : S ≃* M) {U C : Subgroup S} {U' : Subgroup M} (hU' : U' = U.map ε.toMonoidHom)
    (hC : C ≤ Subgroup.normalizer (U : Set S)) :
    C.map ε.toMonoidHom ≤ Subgroup.normalizer (U' : Set M) := by
  have h1 : C.map ε.toMonoidHom ≤
      (Subgroup.normalizer (U : Set S)).map ε.toMonoidHom := Subgroup.map_mono hC
  rw [Subgroup.map_equiv_normalizer_eq, ← hU'] at h1
  exact h1

theorem w16gC_mem_map_subtype {W : Type*} [CommGroup W] {V₀ : Subgroup W}
    {U : Subgroup ↥V₀} {u : ↥V₀} : (u : W) ∈ U.map V₀.subtype ↔ u ∈ U :=
  Subgroup.mem_map_iff_mem V₀.subtype_injective

theorem w16l_mem_normalizer_subgroupOf {X : Type*} [Group X] {L A : Subgroup X}
    (hA : A ≤ L) {g : L} :
    g ∈ Subgroup.normalizer ((A.subgroupOf L : Subgroup L) : Set L) ↔
      (g : X) ∈ Subgroup.normalizer (A : Set X) := by
  rw [← Subgroup.subgroupOf_normalizer_eq hA, Subgroup.mem_subgroupOf]

lemma w6L_map_subtype_le_normalizer {X : Type*} [Group X] {H : Subgroup X}
    {E T : Subgroup ↥H} (h : E ≤ Subgroup.normalizer (T : Set ↥H)) :
    Subgroup.map H.subtype E ≤
      Subgroup.normalizer ((Subgroup.map H.subtype T : Subgroup X) : Set X) := by
  rw [Subgroup.le_normalizer_iff]
  intro x hx y hy
  obtain ⟨e, he, rfl⟩ := Subgroup.mem_map.mp hx
  obtain ⟨t, ht, rfl⟩ := Subgroup.mem_map.mp hy
  refine Subgroup.mem_map.mpr ⟨e * t * e⁻¹, ?_, ?_⟩
  · exact ((Subgroup.mem_normalizer_iff.mp (h he)) t).mp ht
  · simp

section

open Subgroup
variable {G : Type u} [Group G] {H : Type v} [Group H]

theorem map_map_subtype_eq (f : G →* H) (S : Subgroup G)
    (hf : Function.Injective (f.comp S.subtype)) :
    ∃ e : S ≃* S.map f, f.comp S.subtype = (S.map f).subtype.comp e.toMonoidHom :=
  ⟨MulEquiv.ofBijective (f.subgroupMap S)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.subgroupMap_surjective S⟩, by ext; rfl⟩

end

section

open Subgroup
variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem le_of_subgroupOf_le_subgroupOf_of_le {L X Y : Subgroup G} (hXL : X ≤ L)
    (h : X.subgroupOf L ≤ Y.subgroupOf L) : X ≤ Y := by
  have h2 := Subgroup.map_mono (f := L.subtype) h
  rw [Subgroup.map_subgroupOf_eq_of_le hXL, Subgroup.subgroupOf_map_subtype] at h2
  exact h2.trans inf_le_left

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem map_normalizer_subgroupOf_le {K N : Subgroup G} (hK : K ≤ N) :
    ((Subgroup.normalizer (K.subgroupOf N : Set ↥N)).map N.subtype) ≤
      Subgroup.normalizer (K : Set G) := by
  simpa only [Subgroup.map_subgroupOf_eq_of_le hK] using
    (Subgroup.le_normalizer_map (H := K.subgroupOf N) N.subtype)

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma isMulCommutative_map_of_injective {E : Subgroup G}
    (hE : IsMulCommutative ↥E) (f : G →* G) (_hf : Function.Injective f) :
    IsMulCommutative ↥(E.map f) := by
  have : IsMulCommutative ↥E := hE
  refine IsMulCommutative.of_comm fun x y => Subtype.ext ?_
  obtain ⟨a, ha, hxa⟩ := Subgroup.mem_map.mp x.2
  obtain ⟨b, hb, hxb⟩ := Subgroup.mem_map.mp y.2
  show (x : G) * (y : G) = (y : G) * (x : G)
  rw [← hxa, ← hxb, ← map_mul, ← map_mul]
  exact congrArg f (congrArg (Subtype.val : ↥E → G)
    (mul_comm' (⟨a, ha⟩ : ↥E) (⟨b, hb⟩ : ↥E)))

omit [Finite G] in
theorem le_normalizer_subgroupOf_of_le {M T K : Subgroup G} (hTM : T ≤ M)
    (hK : K ≤ normalizer (T : Set G)) :
    K.subgroupOf M ≤ normalizer ((T.subgroupOf M : Subgroup M) : Set M) := by
  rw [← subgroupOf_normalizer_eq hTM]
  exact comap_mono hK

omit [Finite G] in
lemma normal_subgroupOf_inf_of_le_normalizer {Y K : Subgroup G}
    (hKY : K ≤ normalizer (Y : Set G)) : ((Y ⊓ K).subgroupOf K).Normal := by
  refine Subgroup.normal_subgroupOf_of_le_normalizer (N := Y ⊓ K) (H := K) ?_
  intro k hk
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have hx := Subgroup.mem_normalizer_iff.mp (hKY hk) x
  constructor
  · rintro ⟨hxY, hxK⟩
    exact ⟨hx.mp hxY, K.mul_mem (K.mul_mem hk hxK) (K.inv_mem hk)⟩
  · rintro ⟨hxY, hxK⟩
    have hKx : x ∈ K := by
      have h : k⁻¹ * (k * x * k⁻¹) * k = x := by group
      rw [← h]
      exact K.mul_mem (K.mul_mem (K.inv_mem hk) hxK) hk
    exact ⟨hx.mpr hxY, hKx⟩

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {X : Subgroup G}

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem isCyclic_subgroupOf_iff {A C : Subgroup Y} (hAC : A ≤ C) :
    IsCyclic ↥(A.subgroupOf C) ↔ IsCyclic ↥A :=
  ⟨fun _h => isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hAC).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hAC).surjective,
   fun _h => isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hAC).symm.toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hAC).symm.surjective⟩

end

section

open Subgroup
variable {Γ₁ : Type} {Γ₂ : Type} [Group Γ₁] [Group Γ₂] {f : Γ₁ →* Γ₂}

end

section

open scoped Classical Pointwise
variable {B : Type u} [Group B] [Finite B]

omit [Finite B] in
theorem originalIntersectionKernel_normal (O U : Subgroup B)
    [O.Normal] : ((U ⊓ O).subgroupOf U).Normal := by
  have h : (U ⊓ O).subgroupOf U = O.subgroupOf U := by
    ext t
    exact and_iff_right t.property
  rw [h]
  infer_instance

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] {K : Subgroup G}

theorem section13_le_normalizer_of_subgroupOf_normal {H : Subgroup G} (hHK : H ≤ K) (hHn : (H.subgroupOf K).Normal) :
    K ≤ normalizer (H : Set G) :=
  (normal_subgroupOf_iff_le_normalizer hHK).mp hHn

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem s16h_map_subgroupOf_map_inclusion {A B Y : Subgroup G}
    (hYA : Y ≤ A) (hAB : A ≤ B) :
    (Y.subgroupOf A).map (Subgroup.inclusion hAB) = Y.subgroupOf B := by
  ext k
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hk
    exact ⟨⟨(k : G), hYA hk⟩, hk, Subtype.ext rfl⟩

omit [Finite G] in
theorem s16t3_subgroupOf_map_subtype {A B : Subgroup G} (hAB : A ≤ B)
    (Y : Subgroup ↥A) :
    (Y.map A.subtype).subgroupOf B = Y.map (Subgroup.inclusion hAB) := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y, hy, Subtype.ext (by simpa using hyx)⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y, hy, congrArg Subtype.val hyx⟩

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem subgroupOf_mono_of_le {A B : Subgroup G} (h : A ≤ B) (K : Subgroup G) :
    A.subgroupOf K ≤ B.subgroupOf K :=
  Subgroup.comap_mono h

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

end

section

open scoped commutatorElement
open Subgroup
variable {Γ : Type} [Group Γ] [Finite Γ]

omit [Finite Γ] in
theorem burnsideF4d_inf_subgroupOf (G H K : Subgroup Γ) :
    (H ⊓ K).subgroupOf G = H.subgroupOf G ⊓ K.subgroupOf G := by
  ext x
  simp [Subgroup.mem_subgroupOf]

end

section

open scoped commutatorElement
open Subgroup
variable {Γ₁ : Type} {Γ₂ : Type} [Group Γ₁] [Group Γ₂] [Finite Γ₁] [Finite Γ₂] {f : Γ₁ →* Γ₂}

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem l28b_conj_mem_of_normal {S X : Subgroup G} (hn : (S.subgroupOf X).Normal) {s t : G} (hs : s ∈ S)
    (hsX : s ∈ X) (htX : t ∈ X) : t * s * t⁻¹ ∈ S := by
  have := hn.conj_mem ⟨s, hsX⟩ (Subgroup.mem_subgroupOf.2 hs) ⟨t, htX⟩
  exact Subgroup.mem_subgroupOf.1 this

end

section

open scoped commutatorElement
variable {K : Type*} {Γ : Type*} [Group K] [Group Γ] {θ : K →* Γ}

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

theorem mem_normalizer_of_map_subtype {H : Subgroup X} {L : Subgroup ↥H} {x : ↥H}
    (hx : (x : X) ∈ Subgroup.normalizer ((L.map H.subtype : Subgroup X) : Set X)) :
    x ∈ Subgroup.normalizer (L : Set ↥H) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have h := Subgroup.mem_normalizer_iff.1 hx (y : X)
  have e1 : y ∈ L ↔ (y : X) ∈ L.map H.subtype :=
    (Subgroup.mem_map_iff_mem H.subtype_injective).symm
  have e2 : x * y * x⁻¹ ∈ L ↔ ((x * y * x⁻¹ : ↥H) : X) ∈ L.map H.subtype :=
    (Subgroup.mem_map_iff_mem H.subtype_injective).symm
  rw [e1, e2]
  simpa using h

end

section

open scoped commutatorElement
variable {X : Type} {X' : Type} [Group X] [Finite X] [Group X']

omit [Finite X] in
theorem ys03_I22_normalizer_map_le (φ : X →* X') {K H : Subgroup X}
    (hH : H ≤ Subgroup.normalizer (K : Set X)) :
    H.map φ ≤ Subgroup.normalizer ((K.map φ : Subgroup X') : Set X') :=
  (Subgroup.map_mono hH).trans (Subgroup.le_normalizer_map φ)

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem eq_of_map_subtype_eq {H : Subgroup G} {A B : Subgroup ↥H}
    (h : A.map H.subtype = B.map H.subtype) : A = B := by
  ext x
  constructor
  · intro hx
    have hx' : H.subtype x ∈ A.map H.subtype := ⟨x, hx, rfl⟩
    rw [h] at hx'
    obtain ⟨y, hy, hxy⟩ := hx'
    have : y = x := Subtype.ext hxy
    rwa [this] at hy
  · intro hx
    have hx' : H.subtype x ∈ B.map H.subtype := ⟨x, hx, rfl⟩
    rw [← h] at hx'
    obtain ⟨y, hy, hxy⟩ := hx'
    have : y = x := Subtype.ext hxy
    rwa [this] at hy

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem le_normalizer_of_subgroupOf_le {K A B : Subgroup G}
    (hAK : A ≤ K) (hBK : B ≤ K)
    (h : B.subgroupOf K ≤ Subgroup.normalizer ((A.subgroupOf K) : Set ↥K)) :
    B ≤ Subgroup.normalizer (A : Set G) := by
  intro b hb
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hbK : b ∈ K := hBK hb
  have hmap := h (show (⟨b, hbK⟩ : ↥K) ∈ B.subgroupOf K from hb)
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hmap
  have hcomp : (MulAut.conj b).toMonoidHom.comp K.subtype =
      K.subtype.comp (MulAut.conj (⟨b, hbK⟩ : ↥K)).toMonoidHom := by
    ext x
    rfl
  have hmap' : (A.subgroupOf K).map
      (MulAut.conj (⟨b, hbK⟩ : ↥K)).toMonoidHom = A.subgroupOf K := by
    simpa only [MulEquiv.toMonoidHom_eq_coe] using hmap
  calc A.map (MulAut.conj b).toMonoidHom
      = (A.subgroupOf K).map ((MulAut.conj b).toMonoidHom.comp K.subtype) := by
        conv_lhs => rw [← Subgroup.map_subgroupOf_eq_of_le hAK]
        rw [Subgroup.map_map]
    _ = (A.subgroupOf K).map
          (K.subtype.comp (MulAut.conj (⟨b, hbK⟩ : ↥K)).toMonoidHom) := by
        rw [hcomp]
    _ = ((A.subgroupOf K).map (MulAut.conj (⟨b, hbK⟩ : ↥K)).toMonoidHom).map K.subtype := by
        rw [Subgroup.map_map]
    _ = A := by
        rw [hmap', Subgroup.map_subgroupOf_eq_of_le hAK]

end

section

variable {G : Type*} [Group G]

theorem map_subgroupOf_subgroupOfEquivOfLe {K H : Subgroup G} (hK : K ≤ H)
    (B : Subgroup G) :
    ((B.subgroupOf H).subgroupOf (K.subgroupOf H)).map
        (Subgroup.subgroupOfEquivOfLe hK).toMonoidHom = B.subgroupOf K := by
  ext ⟨x, hx⟩
  rw [Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  exact Iff.rfl

theorem subgroupOf_ne_bot_of_le {A X : Subgroup G} (hAX : A ≤ X) (hA : A ≠ ⊥) :
    A.subgroupOf X ≠ ⊥ := fun h =>
  hA (by rw [← Subgroup.map_subgroupOf_eq_of_le hAX, h, Subgroup.map_bot])

end

section

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem cube_of_map_crit {K : Subgroup G} (φ : G ≃* G)
    (hZ3 : ∀ z : G, z ∈ K → (∀ k ∈ K, k * z = z * k) → z ^ 3 = 1) :
    ∀ z : G, z ∈ K.map φ.toMonoidHom → (∀ k ∈ K.map φ.toMonoidHom, k * z = z * k) →
      z ^ 3 = 1 := by
  intro z hz hc
  obtain ⟨y, hy, rfl⟩ := hz
  have h1 : y ^ 3 = 1 := hZ3 y hy fun k hk =>
    φ.injective (by simpa using hc (φ k) ⟨k, hk, rfl⟩)
  calc (φ.toMonoidHom y) ^ 3 = φ.toMonoidHom (y ^ 3) := (map_pow _ y 3).symm
    _ = 1 := by rw [h1, map_one]

end

section

variable {G : Type*} [Group G] {G' : Type*} [Group G']

end

section

variable {G : Type} [Group G]

theorem burnsideJ3b_map_le_normalizer (φ : G ≃* G) {B X : Subgroup G}
    (h : B ≤ Subgroup.normalizer (X : Set G)) :
    B.map φ.toMonoidHom ≤ Subgroup.normalizer ((X.map φ.toMonoidHom : Subgroup G) : Set G) :=
  (Subgroup.map_mono h).trans (Subgroup.le_normalizer_map _)

end

section

variable {G : Type} [Group G] {H : Subgroup G}

theorem e2_top_map_subtype : (⊤ : Subgroup ↥H).map H.subtype = H := by
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]

end

section

variable {H : Type} {H' : Type} [Group H] [Group H'] {f : H →* H'} {T₁ : Subgroup H}

theorem exists_le_map_eq {E' : Subgroup H'} (h : E' ≤ T₁.map f) :
    ∃ E : Subgroup H, E ≤ T₁ ∧ E.map f = E' := by
  refine ⟨E'.comap f ⊓ T₁, inf_le_right, ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, _⟩, rfl⟩
    exact hx1
  · intro hy
    obtain ⟨x, hx, rfl⟩ := h hy
    exact ⟨x, ⟨hy, hx⟩, rfl⟩

end

section

variable {T : Type} {T' : Type} [Group T] [Group T']

theorem map_comap_mulEquiv (e : T ≃* T') (K : Subgroup T') :
    (K.comap e.toMonoidHom).map e.toMonoidHom = K :=
  Subgroup.map_comap_eq_self_of_surjective e.surjective K

end

section

variable {X : Type*} {Y : Type*} [Group X] [Group Y]

theorem map_normalizer_coe (e : X ≃* Y) (Q : Subgroup X) :
    (Subgroup.normalizer (Q : Set X)).map (e : X →* Y) =
      Subgroup.normalizer ((Q.map (e : X →* Y) : Subgroup Y) : Set Y) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  constructor
  · rintro ⟨x', hx', hx'e⟩
    have : x' = x := e.injective hx'e
    subst this
    have hx'' := Subgroup.mem_normalizer_iff.1 hx'
    refine Subgroup.mem_normalizer_iff.2 fun z => ?_
    obtain ⟨w, rfl⟩ := e.surjective z
    constructor
    · rintro ⟨q, hq, hqe⟩
      have : q = w := e.injective hqe
      subst this
      exact ⟨x' * q * x'⁻¹, (hx'' q).1 hq, by simp⟩
    · rintro ⟨q, hq, hqe⟩
      have h1 : q = x' * w * x'⁻¹ := e.injective (by simpa using hqe)
      subst h1
      exact ⟨w, (hx'' w).2 hq, rfl⟩
  · intro h
    have h' := Subgroup.mem_normalizer_iff.1 h
    refine ⟨x, Subgroup.mem_normalizer_iff.2 fun w => ?_, rfl⟩
    constructor
    · intro hw
      obtain ⟨q, hq, hqe⟩ := (h' (e w)).1 ⟨w, hw, rfl⟩
      have : q = x * w * x⁻¹ := e.injective (by simpa using hqe)
      subst this
      exact hq
    · intro hw
      obtain ⟨q, hq, hqe⟩ := (h' (e w)).2 ⟨_, hw, by simp⟩
      have : q = w := e.injective hqe
      subst this
      exact hq

end

end

end CFSG

end

namespace CFSG.ASVolI
open scoped Pointwise
variable {G : Type} {X : Type} [Group G] [Group X] {α : G →* X}

public theorem burnsideA315y_map_inf_normalizer (hα : Function.Injective α) (I U : Subgroup G) :
    (I ⊓ Subgroup.normalizer (U : Set G)).map α =
      I.map α ⊓ Subgroup.normalizer ((U.map α : Subgroup X) : Set X) := by
  apply le_antisymm
  · rintro _ ⟨x, ⟨hxI, hxN⟩, rfl⟩
    exact ⟨Subgroup.mem_map_of_mem α hxI,
      Subgroup.le_normalizer_map α (Subgroup.mem_map_of_mem α hxN)⟩
  · rintro _ ⟨⟨x, hxI, rfl⟩, hxN⟩
    exact ⟨x, ⟨hxI, mem_normalizer_of_map_inj hα hxN⟩, rfl⟩

end CFSG.ASVolI
