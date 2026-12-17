module

public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Tactic.NormNum.Prime
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.AC
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.WF
public import Mathlib.GroupTheory.SchurZassenhaus
public import TauCeti.Algebra.Group.Subgroup.TwoTorsionClosure

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Subgroup.Finite`

Lemmas about notions from `Mathlib.Algebra.Group.Subgroup.Finite` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u v

namespace CFSG

theorem bt_card_map_mul_card_ker {M N : Type*} [Group M] [Group N] (f : M →* N)
    {K : Subgroup M} (hker : f.ker ≤ K) :
    Nat.card (K.map f) * Nat.card f.ker = Nat.card K := by
  have h := Subgroup.relIndex_mul_card (H := f.ker) (K := K)
  rw [Subgroup.relIndex_ker (K := K) (f := f), inf_eq_left.mpr hker] at h
  exact h

theorem card_closure_image {K K' : Type*} [Group K] [Group K'] (e : K ≃* K')
    (S : Set K) : Nat.card (Subgroup.closure (e '' S)) = Nat.card (Subgroup.closure S) := by
  have h : Subgroup.closure (e '' S) = (Subgroup.closure S).map e.toMonoidHom := by
    rw [MonoidHom.map_closure]
    rfl
  rw [h]
  exact Nat.card_congr ((Subgroup.closure S).equivMapOfInjective e.toMonoidHom
    e.injective).toEquiv.symm

theorem card_comap_eq {G G' : Type*} [Group G] [Group G'] [Finite G] (φ : G →* G')
    (A : Subgroup G') (hA : A ≤ φ.range) : Nat.card (A.comap φ) = Nat.card A * Nat.card φ.ker := by
  have h1 := Subgroup.relIndex_mul_card (H := φ.ker) (K := A.comap φ)
  rw [Subgroup.relIndex_ker, Subgroup.map_comap_eq, inf_eq_right.2 hA,
    inf_eq_left.2 (fun x hx => by
      have : φ x = 1 := hx
      simp [this, A.one_mem] : φ.ker ≤ A.comap φ)] at h1
  rw [← h1, mul_comm]

theorem card_comap_eq_card_ker_mul {X H : Type} [Group X] [Finite X] [Group H] (ρ : X →* H)
    (hρ : Function.Surjective ρ) (B : Subgroup H) :
    Nat.card (B.comap ρ) = Nat.card ρ.ker * Nat.card B := by
  have hker_le : ρ.ker ≤ B.comap ρ := fun x hx => by
    show ρ x ∈ B
    rw [MonoidHom.mem_ker.1 hx]
    exact B.one_mem
  have h1 := Subgroup.card_ker_mul_card_range (ρ.comp (B.comap ρ).subtype)
  have hrange : (ρ.comp (B.comap ρ).subtype).range = B := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact Subgroup.map_comap_eq_self_of_surjective hρ B
  have hker' : (ρ.comp (B.comap ρ).subtype).ker = ρ.ker.subgroupOf (B.comap ρ) := by
    ext x
    simp [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  rw [hrange, hker'] at h1
  rw [← h1, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hker_le).toEquiv]

theorem card_comap_eq_of_le_range {Γ Δ : Type*} [Group Γ] [Group Δ] {f : Γ →* Δ}
    (hf : Function.Injective f) {E : Subgroup Δ} (hE : E ≤ f.range) :
    Nat.card ↥(E.comap f) = Nat.card E := by
  rw [← Subgroup.card_map_of_injective hf, Subgroup.map_comap_eq, inf_eq_right.mpr hE]

theorem card_comap_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) (K : Subgroup Y) :
    Nat.card (K.comap e.toMonoidHom) = Nat.card K := by
  rw [← Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective,
    Subgroup.map_comap_eq_self_of_surjective e.surjective]

theorem card_comap_surj {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (B : Subgroup H) :
    Nat.card (B.comap f) = Nat.card B * Nat.card f.ker := by
  let g : B.comap f →* H := f.comp (B.comap f).subtype
  have hrange : g.range = B := by
    ext y
    simp only [MonoidHom.mem_range, g, MonoidHom.comp_apply, Subgroup.coe_subtype]
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hy
      obtain ⟨k, rfl⟩ := hf y
      exact ⟨⟨k, hy⟩, rfl⟩
  have hker : Nat.card g.ker = Nat.card f.ker := by
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, ?_⟩, x.2⟩, fun x => rfl,
      fun x => rfl⟩
    rw [Subgroup.mem_comap, x.2]
    exact B.one_mem
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv, hrange, hker] at h
  exact h

open Equiv in
theorem card_elemAb_perm_six_le (R : Subgroup (Perm (Fin 6))) (hR : ∀ r ∈ R, r * r = 1) :
    Nat.card R ≤ 8 := by
  have hR2 : IsPGroup 2 R := fun x => ⟨1, by
    apply Subtype.ext
    simpa [sq] using hR x x.2⟩
  obtain ⟨P, hP⟩ := IsPGroup.exists_le_sylow hR2
  have hcardG : Nat.card (Perm (Fin 6)) = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hcardP : Nat.card P = 16 := by
    rw [Sylow.card_eq_multiplicity, hcardG]
    have h : (720 : ℕ) = 2 ^ 4 * 45 := by norm_num
    rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    norm_num
  by_contra hlt
  push Not at hlt
  have hdvd : Nat.card R ∣ Nat.card P := Subgroup.card_dvd_of_le hP
  have hR16 : Nat.card R = 16 := by
    rw [hcardP] at hdvd
    have hle : Nat.card R ≤ 16 := Nat.le_of_dvd (by norm_num) hdvd
    have : Nat.card R ∣ 16 := hdvd
    interval_cases h : Nat.card R <;> simp_all
  have hRP : R = (P : Subgroup (Perm (Fin 6))) :=
    Subgroup.eq_of_le_of_card_ge hP (by rw [hcardP, hR16])
  let x : Perm (Fin 6) := swap 0 1 * swap 1 2 * swap 2 3
  have hx4 : x ^ 4 = 1 := by decide
  have hx2 : x * x ≠ 1 := by decide
  have hxo : orderOf x = 2 ^ 2 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · decide
    · exact hx4
  have hz : IsPGroup 2 (Subgroup.zpowers x) := by
    apply IsPGroup.of_card (n := 2)
    rw [Nat.card_zpowers, hxo]
  obtain ⟨Q, hQ⟩ := IsPGroup.exists_le_sylow hz
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Perm (Fin 6)) Q P
  have hxQ : x ∈ (Q : Subgroup (Perm (Fin 6))) := hQ (Subgroup.mem_zpowers x)
  have hmem : g * x * g⁻¹ ∈ (P : Subgroup (Perm (Fin 6))) := by
    have h1 : (g * x * g⁻¹ : Perm (Fin 6)) ∈
        ((g • Q : Sylow 2 (Perm (Fin 6))) : Set (Perm (Fin 6))) := by
      rw [Sylow.coe_smul]
      exact ⟨x, hxQ, by simp [MulAut.smul_def, MulAut.conj_apply]⟩
    rw [hg] at h1
    exact h1
  have h2 := hR _ (hRP ▸ hmem)
  apply hx2
  have : (g * x * g⁻¹) * (g * x * g⁻¹) = g * (x * x) * g⁻¹ := by group
  rw [this] at h2
  have := mul_inv_eq_one.1 h2
  simpa using this

theorem card_eq_card_inf_ker_mul_card_map {X Y : Type*} [Group X] [Group Y] (φ : X →* Y) (B : Subgroup X) :
    Nat.card B = Nat.card (B ⊓ φ.ker : Subgroup X) * Nat.card (B.map φ) := by
  have h := Subgroup.card_ker_mul_card_range (φ.domRestrict B)
  rw [MonoidHom.ker_domRestrict, MonoidHom.domRestrict_range] at h
  rw [← h]
  congr 1
  have e1 : (B ⊓ φ.ker).subgroupOf B = φ.ker.subgroupOf B := Subgroup.inf_subgroupOf_left φ.ker B
  rw [← e1]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : B ⊓ φ.ker ≤ B)).toEquiv

theorem card_eq_card_ker_inf_mul_card_map {G H : Type*} [Group G] [Group H] (f : G →* H) (X : Subgroup G) :
    Nat.card X = Nat.card (f.ker ⊓ X : Subgroup G) * Nat.card (X.map f) := by
  have h1 : Nat.card (f.ker.subgroupOf X) * (f.ker.subgroupOf X).index = Nat.card X :=
    Subgroup.card_mul_index _
  have h2 : (f.ker.subgroupOf X).index = Nat.card (X.map f) := Subgroup.relIndex_ker X f
  have h3 : Nat.card (f.ker.subgroupOf X) = Nat.card (f.ker ⊓ X : Subgroup G) := by
    rw [← Subgroup.inf_subgroupOf_right f.ker X]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  rw [← h1, h2, h3]

theorem card_eq_card_ker_mul_card_map {Y S : Type*} [Group Y] [Group S] (f : Y →* S)
    (H : Subgroup Y) : Nat.card H = Nat.card (f.ker.subgroupOf H) * Nat.card (H.map f) := by
  have h := (f.domRestrict H).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.domRestrict_range, MonoidHom.ker_domRestrict] at h
  exact h.symm

theorem card_eq_card_map_mul_card_inf {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H)
    (X : Subgroup G) : Nat.card X = Nat.card (X.map f) * Nat.card ↥(X ⊓ f.ker) := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (f.subgroupMap X).ker
  rw [Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective _ (f.subgroupMap_surjective X)).toEquiv] at h1
  refine h1.trans ?_
  congr 1
  rw [Subgroup.ker_subgroupMap]
  exact Nat.card_congr
    ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem card_eq_card_map_mul_card_ker {X Y : Type*} [Group X] [Group Y] [Finite X] (f : X →* Y)
    {A : Subgroup X} (hA : f.ker ≤ A) : Nat.card A = Nat.card (A.map f) * Nat.card f.ker := by
  set g := f.comp A.subtype with hg
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv, hg, MonoidHom.range_comp,
    Subgroup.range_subtype] at h1
  have h2 : (f.comp A.subtype).ker = f.ker.subgroupOf A := rfl
  rw [h2, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv] at h1
  exact h1

theorem card_eq_card_map_mul_card_ker_inf {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) :
    Nat.card K = Nat.card (K.map f) * Nat.card ↥(f.ker ⊓ K) := by
  rw [← Subgroup.relIndex_mul_card f.ker K, Subgroup.relIndex_ker]

theorem card_eq_card_map_mul_card_ker_of_ker_le {A B : Type*} [Group A] [Group B] (f : A →* B) {H : Subgroup A}
    (hH : f.ker ≤ H) : Nat.card H = Nat.card (H.map f) * Nat.card f.ker := by
  set g := f.comp H.subtype with hg
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv, hg, MonoidHom.range_comp,
    Subgroup.range_subtype] at h1
  have h2 : (f.comp H.subtype).ker = f.ker.subgroupOf H := rfl
  rw [h2, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH).toEquiv] at h1
  exact h1

theorem card_eq_four_of {K : Type*} [Group K] (S : Subgroup K) {a b c d : K}
    (hS : ∀ y ∈ S, y = a ∨ y = b ∨ y = c ∨ y = d) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : Nat.card S = 4 := by
  have hset : (S : Set K) = {a, b, c, d} := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact hS y
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have h1 : (S : Set K).ncard = 4 := by
    rw [hset, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hcd]
    · simpa using ⟨hbc, hbd⟩
    · simpa using ⟨hab, hac, had⟩
  rw [← h1, ← Nat.card_coe_set_eq]
  rfl

theorem card_eq_ker_mul_range {X Y : Type*} [Group X] [Group Y] [Finite X] (ψ : X →* Y) :
    Nat.card X = Nat.card ψ.ker * Nat.card ψ.range := by
  rw [← Subgroup.index_ker, Subgroup.card_mul_index]

theorem card_eq_length_of_list {M : Type*} [Group M] {H : Subgroup M} {L : List M}
    (hL : ∀ x, x ∈ H ↔ x ∈ L) (hnd : L.Nodup) : Nat.card ↥H = L.length := by
  classical
  have hset : (H : Set M) = ↑L.toFinset := by
    ext x
    simp [hL x]
  have : Nat.card ↥H = (H : Set M).ncard := Nat.card_coe_set_eq _
  rw [this, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

theorem card_eq_mul_card_ker {M N : Type*} [Group M] [Group N] (f : M →* N)
    (hf : Function.Surjective f) : Nat.card M = Nat.card N * Nat.card f.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]

theorem card_eq_mul_card_map {Γ Q : Type*} [Group Γ] [Group Q] [Finite Γ] (π : Γ →* Q)
    (A : Subgroup Γ) : Nat.card A = Nat.card ↥(A ⊓ π.ker) * Nat.card ↥(A.map π) := by
  let f : ↥A →* Q := π.comp A.subtype
  have hker : Nat.card f.ker = Nat.card ↥(A ⊓ π.ker) :=
    Nat.card_congr
      { toFun := fun a => ⟨a.1.1, a.1.2, a.2⟩
        invFun := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hrange : Nat.card f.range = Nat.card ↥(A.map π) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← hker, ← hrange, ← Subgroup.index_ker, Subgroup.card_mul_index]

theorem card_eq_of_map_eq {X M : Type*} [Group X] [Group M] (ψ : X ≃* M) {D : Subgroup X}
    {T : Subgroup M} (h : D.map ψ.toMonoidHom = T) : Nat.card D = Nat.card T := by
  rw [← h, Subgroup.card_map_of_injective ψ.injective]

theorem card_eq_three_of_lt {X : Type*} [Group X] {P R : Subgroup X} (hP : Nat.card P = 9)
    (hRP : R ≤ P) (hR1 : R ≠ ⊥) (hR9 : R ≠ P) : Nat.card R = 3 := by
  have : Finite P := Nat.finite_of_card_ne_zero (by rw [hP]; norm_num)
  have hdvd : Nat.card R ∣ 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num, ← hP]
    exact Subgroup.card_dvd_of_le hRP
  obtain ⟨i, hi, hRi⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hdvd
  interval_cases i
  · exact absurd (Subgroup.eq_bot_of_card_eq R (by rw [hRi]; norm_num)) hR1
  · rw [hRi]; norm_num
  · exact absurd (Subgroup.eq_of_le_of_card_ge hRP (by rw [hP, hRi]; norm_num)) hR9

theorem card_ker_mul_card_range_addMonoidHom {V : Type*} [AddCommGroup V] [Finite V] (f : V →+ V) :
    Nat.card f.ker * Nat.card f.range = Nat.card V := by
  have h := AddSubgroup.card_mul_index f.ker
  rwa [AddSubgroup.index_ker] at h

theorem card_le_card_ker_cube {E : Type*} [Group E] [Finite E] (δ : E →* E)
    (h : ∀ x, δ (δ (δ x)) = 1) : Nat.card E ≤ Nat.card δ.ker ^ 3 := by
  set δ' : δ.range →* E := δ.comp δ.range.subtype with hδ'
  have h1 := Subgroup.card_ker_mul_card_range δ
  have h2 := Subgroup.card_ker_mul_card_range δ'
  have h3 : Nat.card δ'.ker ≤ Nat.card δ.ker := by
    refine Nat.card_le_card_of_injective
      (fun x => (⟨x.1.1, MonoidHom.mem_ker.2 (MonoidHom.mem_ker.1 x.2)⟩ : δ.ker)) ?_
    intro x y hxy
    have h := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext h)
  have h4 : Nat.card δ'.range ≤ Nat.card δ.ker := by
    apply Subgroup.card_le_of_le
    rintro _ ⟨⟨_, z, rfl⟩, rfl⟩
    exact MonoidHom.mem_ker.2 (h z)
  calc Nat.card E = Nat.card δ.ker * (Nat.card δ'.ker * Nat.card δ'.range) := by
        rw [h2, h1]
    _ ≤ Nat.card δ.ker * (Nat.card δ.ker * Nat.card δ.ker) := by gcongr
    _ = Nat.card δ.ker ^ 3 := by ring

theorem card_le_card_map_mul {G Q : Type*} [Group G] [Group Q] [Finite G] (π : G →* Q)
    (H : Subgroup G) : Nat.card H ≤ Nat.card (H.map π) * Nat.card π.ker := by
  have h := Subgroup.card_ker_mul_card_range (π.comp H.subtype)
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at h
  have hk : Nat.card (π.comp H.subtype).ker ≤ Nat.card π.ker := by
    refine Nat.card_le_card_of_injective (fun x => ⟨(x.1 : G), x.2⟩) ?_
    intro x y hxy
    have h' : ((x : H) : G) = ((y : H) : G) := by simpa using congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext h')
  rw [← h, mul_comm]
  exact Nat.mul_le_mul_left _ hk

theorem card_le_card_map_prod {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (F : Subgroup (A × B)) :
    Nat.card F ≤ Nat.card (F.map (MonoidHom.fst A B)) * Nat.card (F.map (MonoidHom.snd A B)) := by
  have hinj : Function.Injective (fun x : F =>
      ((⟨x.1.1, ⟨x, x.2, rfl⟩⟩ : F.map (MonoidHom.fst A B)),
        (⟨x.1.2, ⟨x, x.2, rfl⟩⟩ : F.map (MonoidHom.snd A B)))) := by
    intro x y h
    have h1 := congrArg (fun z => (z.1 : A)) h
    have h2 := congrArg (fun z => (z.2 : B)) h
    exact Subtype.ext (Prod.ext h1 h2)
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_prod] at this

theorem card_le_card_mul_of_hom {H K : Type*} [Group H] [Group K] [Finite H] (f : H →* K) :
    Nat.card H = Nat.card f.range * Nat.card f.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]

theorem card_le_card_range_mul {G A B : Type*} [Group G] [Group A] [Group B] [Finite A]
    [Finite B] (f : G →* A) (g : G →* B) (h : ∀ x, f x = 1 → g x = 1 → x = 1) :
    Nat.card G ≤ Nat.card f.range * Nat.card g.range := by
  have hinj : Function.Injective
      (fun x : G => ((⟨f x, x, rfl⟩ : f.range), (⟨g x, x, rfl⟩ : g.range))) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have h1' : f x = f y := congrArg Subtype.val h1
    have h2' : g x = g y := congrArg Subtype.val h2
    exact mul_inv_eq_one.mp (h (x * y⁻¹) (by rw [map_mul, map_inv, h1', mul_inv_cancel])
      (by rw [map_mul, map_inv, h2', mul_inv_cancel]))
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ hinj

theorem card_le_of_forall_mem {H : Type*} [Group H] (N : Subgroup H) (S : Finset H)
    (h : ∀ m ∈ N, m ∈ S) : Nat.card N ≤ S.card := by
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun m hm => h m hm) (Finset.finite_toSet S)

theorem card_le_of_forall_mem_finset {X : Type*} [Group X] {E : Subgroup X} (F : Finset X)
    (h : ∀ x ∈ E, x ∈ F) : Nat.card E ≤ F.card := by
  have h1 := Nat.card_le_card_of_injective (fun x : E => (⟨x, h x x.2⟩ : F))
    fun a b hab => Subtype.ext (by simpa using hab)
  rwa [Nat.card_eq_finsetCard] at h1

theorem card_le_three_mul_card_inf_of_pow_mul_mem {G : Type*} [Group G] [Finite G]
    {F C : Subgroup G} {a : G} (ha : a ∈ F) (h : ∀ b ∈ F, ∃ k < 3, a ^ k * b ∈ C) :
    Nat.card ↥F ≤ 3 * Nat.card ↥(F ⊓ C : Subgroup G) := by
  choose k hk hkC using h
  let φ : F → Fin 3 × (F ⊓ C : Subgroup G) := fun b =>
    (⟨k b b.2, hk b b.2⟩, ⟨a ^ k b b.2 * b, mul_mem (pow_mem ha _) b.2, hkC b b.2⟩)
  have hinj : Function.Injective φ := by
    intro b₁ b₂ hb
    simp only [φ, Prod.mk.injEq, Fin.mk.injEq] at hb
    obtain ⟨h1, h2⟩ := hb
    have h3 := congrArg Subtype.val h2
    simp only at h3
    rw [h1] at h3
    exact Subtype.ext (mul_left_cancel h3)
  have h := Nat.card_le_card_of_injective φ hinj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at h

theorem card_le_two_mul_of_coset {H : Type*} [Group H] [Finite H] {A B : Subgroup H}
    (h : ∀ x ∈ A, ∀ y ∈ A, x ∉ B → y ∉ B → x⁻¹ * y ∈ B) : Nat.card A ≤ 2 * Nat.card B := by
  by_cases hAB : ∀ x ∈ A, x ∈ B
  · have := Subgroup.card_le_of_le (show A ≤ B from hAB)
    omega
  push Not at hAB
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hAB
  have hsub : (A : Set H) ⊆ (B : Set H) ∪ (fun b => x₀ * b) '' (B : Set H) := by
    intro a ha
    by_cases haB : a ∈ B
    · exact Or.inl haB
    · exact Or.inr ⟨x₀⁻¹ * a, h x₀ hx₀A a ha hx₀B haB, by simp⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_union_le (B : Set H) ((fun b => x₀ * b) '' (B : Set H))
  have h3 : ((fun b => x₀ * b) '' (B : Set H)).ncard = (B : Set H).ncard :=
    Set.ncard_image_of_injective _ (mul_right_injective x₀)
  have hA : Nat.card A = (A : Set H).ncard := Nat.card_coe_set_eq _
  have hB : Nat.card B = (B : Set H).ncard := Nat.card_coe_set_eq _
  omega

theorem card_le_two_of_cyclic_sq {Q : Type*} [Group Q] [IsCyclic Q] (B : Subgroup Q)
    (hB : ∀ x ∈ B, x * x = 1) : Nat.card B ≤ 2 := by
  have : IsCyclic B := inferInstance
  have hexp : Monoid.exponent B ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one fun z => by
    apply Subtype.ext
    simpa [sq] using hB z z.2
  rw [← IsCyclic.exponent_eq_card]
  exact Nat.le_of_dvd (by norm_num) hexp

theorem card_le_two_of_sq {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] (B : Subgroup Q)
    (hB : ∀ b ∈ B, b ^ 2 = 1) : Nat.card B ≤ 2 := by
  obtain ⟨b, hb⟩ := (Subgroup.isCyclic B).exists_generator
  rw [← orderOf_eq_card_of_forall_mem_zpowers hb]
  have : (b : ↥B) ^ 2 = 1 := Subtype.ext (by simpa using hB b.1 b.2)
  have h := orderOf_le_of_pow_eq_one (by norm_num) this
  exact h

theorem card_le_two_of_sq_eq_one {A : Type*} [Group A] [Finite A] [IsCyclic A] (T : Subgroup A)
    (hT : ∀ x ∈ T, x * x = 1) : Nat.card T ≤ 2 := by
  classical
  have := Fintype.ofFinite A
  have h2 := IsCyclic.card_pow_eq_one_le (α := A) (n := 2) (by norm_num)
  have hinj : Function.Injective
      (fun t : T => (⟨(t : A), by simpa [pow_two] using hT t t.2⟩ : {x : A // x ^ 2 = 1})) := by
    intro a b h
    have := congrArg Subtype.val h
    exact Subtype.ext this
  have h3 := Nat.card_le_card_of_injective _ hinj
  have h4 : Nat.card {x : A // x ^ 2 = 1} = (Finset.univ.filter (fun x : A => x ^ 2 = 1)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

theorem card_map_conj {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    Nat.card (H.map (MulAut.conj g).toMonoidHom) = Nat.card H :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

theorem card_map_eq_of_injOn' {L M : Type*} [Group L] [Group M] (f : L →* M) {X : Subgroup L}
    (h : ∀ s ∈ X, ∀ t ∈ X, f s = f t → s = t) : Nat.card (X.map f) = Nat.card X := by
  rw [← SetLike.coe_sort_coe, Subgroup.coe_map, Nat.card_image_of_injOn h]
  rfl

theorem card_map_eq_of_injective {G N : Type*} [Group G] [Group N] {f : G →* N} {H : Subgroup G}
    (h : Function.Injective (f.comp H.subtype)) : Nat.card (H.map f) = Nat.card H := by
  have : H.map f = (f.comp H.subtype).range := by rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [this]
  exact (Nat.card_congr (MonoidHom.ofInjective h).toEquiv).symm

theorem card_map_eq_of_ker_eq {X Y Z : Type*} [Group X] [Group Y] [Group Z] {f : X →* Y}
    {g : X →* Z} (hfg : f.ker = g.ker) (M : Subgroup X) :
    Nat.card (M.map f) = Nat.card (M.map g) := by
  rw [← MonoidHom.domRestrict_range, ← MonoidHom.domRestrict_range, ← Subgroup.index_ker,
    ← Subgroup.index_ker, MonoidHom.ker_domRestrict, MonoidHom.ker_domRestrict, hfg]

theorem card_map_injOn {H R : Type} [Group H] [Group R] (f : H →* R) (A : Subgroup H)
    (hA : ∀ x ∈ A, f x = 1 → x = 1) : Nat.card ↥(A.map f) = Nat.card ↥A := by
  have hinj : Function.Injective (f.domRestrict A) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    exact Subtype.ext (hA x x.2 hx)
  rw [← MonoidHom.domRestrict_range, Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm]

theorem card_map_le {Y Z : Type*} [Group Y] [Group Z] [Finite Y] (g : Y →* Z) (Q : Subgroup Y) :
    Nat.card (Q.map g) ≤ Nat.card Q :=
  Nat.card_le_card_of_surjective _ (g.subgroupMap_surjective Q)

theorem card_map_le' {G H : Type} [Group G] [Group H] [Finite G] (f : G →* H) (K : Subgroup G) :
    Nat.card (K.map f) ≤ Nat.card K :=
  Nat.card_le_card_of_surjective (f.subgroupMap K) (f.subgroupMap_surjective K)

theorem card_map_mul_card_ker {G G' : Type*} [Group G] [Group G'] [Finite G] (f : G →* G')
    {H : Subgroup G} (h : f.ker ≤ H) : Nat.card (H.map f) * Nat.card f.ker = Nat.card H := by
  have h1 := Subgroup.card_ker_mul_card_range (f.domRestrict H)
  rw [MonoidHom.domRestrict_range, MonoidHom.ker_domRestrict,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv] at h1
  rw [mul_comm]
  exact h1

theorem card_map_mul_card_ker_inf {X Y : Type*} [Group X] [Group Y] (f : X →* Y) (H : Subgroup X) :
    Nat.card ↥(H.map f) * Nat.card ↥(f.ker ⊓ H) = Nat.card ↥H := by
  rw [← Subgroup.relIndex_ker, Subgroup.relIndex_mul_card]

theorem card_map_of_forall_eq_one {H K : Type*} [Group H] [Group K] (f : H →* K) (P : Subgroup H)
    (h : ∀ x ∈ P, f x = 1 → x = 1) : Nat.card (P.map f) = Nat.card P := by
  have hinj : Function.Injective (f.comp P.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    exact Subtype.ext (h x x.2 hx)
  rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, MonoidHom.range_comp,
    Subgroup.range_subtype]

theorem card_map_of_injective_comp {A B : Type*} [Group A] [Group B] (f : A →* B)
    {E : Subgroup A} (hf : Function.Injective (f.comp E.subtype)) :
    Nat.card (E.map f) = Nat.card E := by
  have h := Subgroup.card_map_of_injective (K := (⊤ : Subgroup E)) hf
  rwa [← MonoidHom.range_eq_map, MonoidHom.range_comp, Subgroup.range_subtype,
    Subgroup.card_top] at h

theorem card_map_of_ker {Γ Δ : Type*} [Group Γ] [Group Δ] (f : Γ →* Δ) {K : Subgroup Γ}
    (hK : ∀ k ∈ K, f k = 1 → k = 1) : Nat.card (K.map f) = Nat.card K := by
  have hinj : Function.Injective (f.subgroupMap K) := by
    rw [injective_iff_map_eq_one]
    intro k hk
    exact Subtype.ext (hK k k.2 (congrArg Subtype.val hk))
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, f.subgroupMap_surjective K⟩)).symm

theorem card_map_subgroupOf {G Q : Type*} [Group G] [Group Q] {H T : Subgroup G}
    (hTH : T ≤ H) (e : H ≃* Q) :
    Nat.card ((T.subgroupOf H).map e.toMonoidHom) = Nat.card T := by
  rw [Subgroup.card_map_of_injective e.injective]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hTH).toEquiv

open Subgroup Equiv in
theorem card_mod_three_of_fpf {U : Type} [Group U] [Finite U] (f : MulAut U) (hf : f ^ 3 = 1)
    (hfix : ∀ u, f u = u → u = 1) (X : Subgroup U) (hX : ∀ x ∈ X, f x ∈ X) :
    Nat.card X % 3 = 1 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := Fintype.ofFinite X
  have hf3 : ∀ u, f (f (f u)) = u := fun u => by
    have := congrArg (fun φ : MulAut U => φ u) hf
    simpa [pow_succ, MulAut.mul_apply] using this
  let σ : Perm X := Equiv.subtypeEquiv f.toEquiv (fun u => ⟨fun h => hX u h, fun h => by
      have := hX _ (hX _ h)
      rwa [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, hf3] at this⟩)
  have hσ : σ ^ 3 ^ 1 = 1 := by
    ext x
    simp [σ, pow_succ, hf3]
  have hmod := Equiv.Perm.card_compl_supportFinset_modEq hσ
  have hsupp : σ.supportFinsetᶜ = {1} := by
    ext x
    simp only [Finset.mem_compl, Perm.mem_supportFinset_iff, not_not, Finset.mem_singleton]
    constructor
    · intro h
      apply Subtype.ext
      exact hfix _ (congrArg Subtype.val h)
    · rintro rfl
      apply Subtype.ext
      simp [σ]
  rw [hsupp, Finset.card_singleton] at hmod
  rw [Nat.card_eq_fintype_card]
  exact hmod.symm

theorem card_mul_card_le_card_mul_card_inf {G : Type*} [Group G] [Finite G] {T E A : Subgroup G}
    (hE : E ≤ T) (hA : A ≤ T) :
    Nat.card E * Nat.card A ≤ Nat.card T * Nat.card ↥(E ⊓ A) := by
  have hi : ((E.subgroupOf T) ⊓ (A.subgroupOf T)).index ≤
      (E.subgroupOf T).index * (A.subgroupOf T).index := Subgroup.index_inf_le
  have hinf : (E ⊓ A).subgroupOf T = E.subgroupOf T ⊓ A.subgroupOf T :=
    Subgroup.ext fun _ => Iff.rfl
  rw [← hinf] at hi
  have e1 : Nat.card (E.subgroupOf T) = Nat.card E :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hE).toEquiv
  have e2 : Nat.card (A.subgroupOf T) = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv
  have e3 : Nat.card ((E ⊓ A).subgroupOf T) = Nat.card ↥(E ⊓ A) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left.trans hE)).toEquiv
  have h1 := Subgroup.card_mul_index (E.subgroupOf T)
  have h2 := Subgroup.card_mul_index (A.subgroupOf T)
  have h3 := Subgroup.card_mul_index ((E ⊓ A).subgroupOf T)
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  set ie := (E.subgroupOf T).index
  set ia := (A.subgroupOf T).index
  set ii := ((E ⊓ A).subgroupOf T).index
  have hie : 0 < ie := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hia : 0 < ia := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have key : Nat.card E * Nat.card A * (ie * ia) ≤ Nat.card T * Nat.card ↥(E ⊓ A) * (ie * ia) := by
    calc Nat.card E * Nat.card A * (ie * ia) = (Nat.card E * ie) * (Nat.card A * ia) := by ring
      _ = Nat.card T * Nat.card T := by rw [h1, h2]
      _ = Nat.card T * (Nat.card ↥(E ⊓ A) * ii) := by rw [h3]
      _ = Nat.card T * Nat.card ↥(E ⊓ A) * ii := by ring
      _ ≤ Nat.card T * Nat.card ↥(E ⊓ A) * (ie * ia) := Nat.mul_le_mul_left _ hi
  exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos hie hia)

theorem card_mul_card_le_card_sup {X : Type*} [Group X] [Finite X] {A B : Subgroup X}
    (h : A ⊓ B = ⊥) : Nat.card ↥A * Nat.card ↥B ≤ Nat.card ↥(A ⊔ B) := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun p => ⟨(p.1 : X) * p.2, Subgroup.mul_mem_sup p.1.2 p.2.2⟩) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩ hab
  have e : (a : X) * b = a' * b' := congrArg Subtype.val hab
  have h1 : (a' : X)⁻¹ * a = b' * (b : X)⁻¹ := by
    calc (a' : X)⁻¹ * a = (a' : X)⁻¹ * (a * b) * (b : X)⁻¹ := by group
      _ = (a' : X)⁻¹ * (a' * b') * (b : X)⁻¹ := by rw [e]
      _ = b' * (b : X)⁻¹ := by group
  have hmem : (a' : X)⁻¹ * a ∈ A ⊓ B :=
    ⟨A.mul_mem (A.inv_mem a'.2) a.2, h1 ▸ B.mul_mem b'.2 (B.inv_mem b.2)⟩
  rw [h, Subgroup.mem_bot] at hmem
  have ha : (a : X) = a' := by
    calc (a : X) = a' * ((a' : X)⁻¹ * a) := by group
      _ = a' := by rw [hmem, mul_one]
  have hb : (b : X) = b' := by
    have := e
    rw [ha] at this
    exact mul_left_cancel this
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

theorem card_mul_card_le_sup {G : Type*} [Group G] [Finite G] (A B : Subgroup G) :
    Nat.card A * Nat.card B ≤ Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) := by
  have e1 : A.relIndex B * Nat.card ↥(A ⊓ B) = Nat.card B := by
    rw [Subgroup.relIndex_mul_card]
  have e2 : A.relIndex (A ⊔ B) * Nat.card A = Nat.card ↥(A ⊔ B) := by
    have := Subgroup.relIndex_mul_card A (A ⊔ B)
    rwa [inf_eq_left.mpr le_sup_left] at this
  have hne0 : A.relIndex (A ⊔ B) ≠ 0 := by
    intro h
    rw [h] at e2
    have : 0 < Nat.card ↥(A ⊔ B) := Nat.card_pos
    omega
  have hle : A.relIndex B ≤ A.relIndex (A ⊔ B) := Subgroup.relIndex_le_of_le_right le_sup_right hne0
  calc Nat.card A * Nat.card B = Nat.card A * (A.relIndex B * Nat.card ↥(A ⊓ B)) := by rw [e1]
    _ ≤ Nat.card A * (A.relIndex (A ⊔ B) * Nat.card ↥(A ⊓ B)) := by gcongr
    _ = Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) := by rw [← e2]; ring

theorem card_mul_le_card_of_inf_eq_bot {G : Type*} [Group G] [Finite G] {C X Y : Subgroup G}
    (hX : X ≤ C) (hY : Y ≤ C) (hXY : X ⊓ Y = ⊥) : Nat.card X * Nat.card Y ≤ Nat.card C := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun p => (⟨p.1.1 * p.2.1, C.mul_mem (hX p.1.2) (hY p.2.2)⟩ : C)) ?_
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h
  simp only [Subtype.mk.injEq] at h
  have hm : a'⁻¹ * a ∈ X ⊓ Y := by
    refine Subgroup.mem_inf.mpr ⟨X.mul_mem (X.inv_mem ha') ha, ?_⟩
    have e : a'⁻¹ * a = b' * b⁻¹ := by
      calc a'⁻¹ * a = a'⁻¹ * (a * b) * b⁻¹ := by group
        _ = a'⁻¹ * (a' * b') * b⁻¹ := by rw [h]
        _ = b' * b⁻¹ := by group
    rw [e]
    exact Y.mul_mem hb' (Y.inv_mem hb)
  rw [hXY, Subgroup.mem_bot] at hm
  have e1 : a = a' := by
    have := congrArg (a' * ·) hm
    simpa using this
  subst e1
  have e2 : b = b' := mul_left_cancel h
  subst e2
  rfl

theorem card_mul_le_of_inf_eq_bot {G : Type*} [Group G] [Finite G] {I J V : Subgroup G}
    (hI : I ≤ V) (hJ : J ≤ V) (h : I ⊓ J = ⊥) : Nat.card I * Nat.card J ≤ Nat.card V := by
  let ψ : I × J → V := fun p => ⟨(p.1 : G) * p.2, V.mul_mem (hI p.1.2) (hJ p.2.2)⟩
  have hinj : Function.Injective ψ := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    have h1 : (a : G) * b = a' * b' := congrArg Subtype.val hab
    have h2 : (a' : G)⁻¹ * a = b' * (b : G)⁻¹ := by
      calc (a' : G)⁻¹ * a = (a' : G)⁻¹ * (a * b) * (b : G)⁻¹ := by group
        _ = (a' : G)⁻¹ * (a' * b') * (b : G)⁻¹ := by rw [h1]
        _ = b' * (b : G)⁻¹ := by group
    have h3 : (a' : G)⁻¹ * a ∈ I ⊓ J :=
      ⟨I.mul_mem (I.inv_mem a'.2) a.2, by rw [h2]; exact J.mul_mem b'.2 (J.inv_mem b.2)⟩
    rw [h, Subgroup.mem_bot, inv_mul_eq_one] at h3
    have h4 : a = a' := Subtype.ext h3.symm
    subst h4
    have h5 : (b : G) = b' := mul_left_cancel h1
    exact Prod.ext rfl (Subtype.ext h5)
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective ψ hinj

open Subgroup in
theorem card_normalizer_map {K K' : Type} [Group K] [Group K'] (e : K ≃* K') (E : Subgroup K) :
    Nat.card (normalizer ((E.map e.toMonoidHom : Subgroup K') : Set K')) =
      Nat.card (normalizer (E : Set K)) := by
  rw [← Subgroup.map_equiv_normalizer_eq E e, Subgroup.card_map_of_injective e.injective]

theorem card_normalizer_map_equiv {C A : Type*} [Group C] [Group A] (e : C ≃* A)
    (S : Subgroup C) :
    Nat.card ↥(Subgroup.normalizer ((S.map e.toMonoidHom : Subgroup A) : Set A)) =
      Nat.card ↥(Subgroup.normalizer (S : Set C)) := by
  rw [← Subgroup.map_equiv_normalizer_eq S e]
  exact Subgroup.card_map_of_injective e.injective

theorem card_of_list {G : Type*} [Group G] {T : Subgroup G} {l : List G}
    (hl : l.Nodup) (h : ∀ x, x ∈ T ↔ x ∈ l) : Nat.card T = l.length := by
  rw [← Nat.card_fin l.length]
  symm
  refine Nat.card_eq_of_bijective (fun i : Fin l.length => (⟨l.get i, (h _).2 (List.get_mem ..)⟩ :
    T)) ⟨fun i j hij => (hl.get_inj_iff).1 (congrArg Subtype.val hij), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨i, hi⟩ := List.get_of_mem ((h x).1 hx)
  exact ⟨i, Subtype.ext hi⟩

theorem card_range_eq_of_ker_eq {E M N : Type*} [Group E] [Group M] [Group N] (ψ : E →* M)
    (χ : E →* N) (h : ψ.ker = χ.ker) : Nat.card ψ.range = Nat.card χ.range :=
  Nat.card_congr ((QuotientGroup.quotientKerEquivRange ψ).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientKerEquivRange χ))).toEquiv

theorem card_range_le_of_ker_le {B X Y : Type*} [Group B] [Finite B] [Group X] [Group Y]
    (φ : B →* X) (θ : B →* Y) (h : φ.ker ≤ θ.ker) : Nat.card θ.range ≤ Nat.card φ.range := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup θ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at h1
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange θ).toEquiv] at h2
  have hk : Nat.card φ.ker ≤ Nat.card θ.ker := Subgroup.card_le_of_le h
  have hpos : 0 < Nat.card θ.ker := Nat.card_pos
  by_contra hlt
  push Not at hlt
  have := Nat.mul_lt_mul_of_lt_of_le hlt hk hpos
  omega

theorem card_range_of_injective' {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) : Nat.card f.range = Nat.card G :=
  Nat.card_congr (MonoidHom.ofInjective hf).toEquiv.symm

theorem card_subgroupOf_comm {Γ : Type*} [Group Γ] (H K : Subgroup Γ) :
    Nat.card (H.subgroupOf K) = Nat.card (K.subgroupOf H) :=
  Nat.card_congr
    { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      invFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_subgroupOf_eq_inf {G : Type*} [Group G] (H K : Subgroup G) :
    Nat.card ↥(K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
  rw [← Subgroup.card_map_of_injective H.subtype_injective (K := K.subgroupOf H),
    Subgroup.subgroupOf_map_subtype, inf_comm]

theorem card_subgroupOf_inf {G : Type} [Group G] (X K : Subgroup G) :
    Nat.card ↥((X ⊓ K).subgroupOf K) = Nat.card ↥(X ⊓ K) :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : X ⊓ K ≤ K)).toEquiv

theorem card_subgroup_eq_ncard {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card H = (H : Set G).ncard :=
  Nat.card_coe_set_eq _

theorem card_subgroup_le_finset {H : Type*} [Group H] [Finite H] (B : Subgroup H) (S : Finset H)
    (h : ∀ x ∈ B, x ∈ S) : Nat.card B ≤ S.card := by
  classical
  calc Nat.card B ≤ Nat.card (S : Set H) := Nat.card_mono (Set.toFinite _) (fun x hx => h x hx)
    _ = S.card := by simp

theorem card_subgroup_prod {G N : Type*} [Group G] [Group N] (K : Subgroup G) (L : Subgroup N) :
    Nat.card (K.prod L) = Nat.card K * Nat.card L := by
  rw [Nat.card_congr (Subgroup.prodEquiv K L).toEquiv, Nat.card_prod]

open scoped commutatorElement Pointwise in
open Subgroup in
theorem card_sup_le_mul {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hB : B ≤ normalizer (A : Set G)) : Nat.card ↥(A ⊔ B) ≤ Nat.card A * Nat.card B := by
  have hcoe : ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * (B : Set G) :=
    coe_mul_of_right_le_normalizer_left A B hB
  calc Nat.card ↥(A ⊔ B) = Nat.card ↑((A : Set G) * (B : Set G)) := by rw [← hcoe]; rfl
    _ ≤ Nat.card (A : Set G) * Nat.card (B : Set G) := Set.natCard_mul_le
    _ = Nat.card A * Nat.card B := rfl

theorem card_sup_mul_card_inf1422 {K : Type*} [Group K] [Finite K] (H N : Subgroup K) [N.Normal] :
    Nat.card ↥(H ⊔ N) * Nat.card ↥(H ⊓ N) = Nat.card H * Nat.card N := by
  have h1 := Subgroup.relIndex_sup_right H N
  have h2 := Subgroup.relIndex_mul_card N (H ⊔ N)
  have h3 := Subgroup.relIndex_mul_card N H
  rw [inf_eq_left.2 (le_sup_right : N ≤ H ⊔ N), h1] at h2
  rw [← h2, inf_comm H N, ← h3]
  ring

theorem card_sup_mul_card_inf_of_normalizing {X : Type*} [Group X] [Finite X] (A B : Subgroup X)
    (hA : A ≤ Subgroup.normalizer (B : Set X)) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
  have hE := QuotientGroup.quotientInfEquivProdNormalizerQuotient A B hA
  let := Subgroup.normal_subgroupOf_of_le_normalizer hA
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer hA
  let := Subgroup.normal_subgroupOf_of_le_normalizer hA
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer hA
  have hE' := Nat.card_congr hE.toEquiv
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (B.subgroupOf A)
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (B.subgroupOf (A ⊔ B))
  have h3 := Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : B ≤ A ⊔ B)).toEquiv
  have h4 : Nat.card ↥(B.subgroupOf A) = Nat.card ↥(A ⊓ B) := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨(x : ↥A), Subgroup.mem_inf.mpr ⟨(x : ↥A).2, Subgroup.mem_subgroupOf.mp x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, (Subgroup.mem_inf.mp y.2).1⟩, Subgroup.mem_subgroupOf.mpr (Subgroup.mem_inf.mp y.2).2⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun y => Subtype.ext rfl }
  rw [hE'] at h1
  rw [h3] at h2
  rw [h4] at h1
  rw [h1, h2]
  ring

theorem card_sup_of_inf_eq_bot_E6 {G : Type*} [CommGroup G] {A B : Subgroup G} [Finite A] [Finite B]
    (h : A ⊓ B = ⊥) : Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  let φ : A × B →* G := MonoidHom.noncommCoprod A.subtype B.subtype fun _ _ => Commute.all _ _
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x, y⟩ hxy
    have hxy' : (x : G) * y = 1 := by simpa [φ] using hxy
    have hx : (x : G) = (y : G)⁻¹ := eq_inv_of_mul_eq_one_left hxy'
    have hmem : (x : G) ∈ A ⊓ B :=
      ⟨x.2, by rw [hx]; exact B.inv_mem y.2⟩
    rw [h, Subgroup.mem_bot] at hmem
    have hy : (y : G) = 1 := inv_eq_one.1 (hx.symm.trans hmem)
    exact Prod.ext (Subtype.ext hmem) (Subtype.ext hy)
  have hrange : φ.range = A ⊔ B := by
    rw [MonoidHom.noncommCoprod_range, Subgroup.range_subtype, Subgroup.range_subtype]
  rw [← hrange, ← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofInjective φ hinj)).symm

theorem card_three_pow {G : Type} [Group G] [Finite G] {H : Subgroup G} (hH : ∀ g ∈ H, g ^ 3 = 1) :
    ∃ m : ℕ, Nat.card H = 3 ^ m := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 H := fun g => ⟨1, by
    apply Subtype.ext
    simpa using hH g.1 g.2⟩
  exact IsPGroup.iff_card.1 hp

theorem card_toAdd {A : Type*} [AddCommGroup A] (S : Subgroup (Multiplicative A)) :
    Nat.card S.toAddSubgroup' = Nat.card S :=
  Nat.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd (fun _ => Iff.rfl))

theorem card_toSubgroup {A : Type*} [AddGroup A] (S : AddSubgroup A) :
    Nat.card ↥(AddSubgroup.toSubgroup S) = Nat.card S :=
  Nat.card_congr
    { toFun := fun x => ⟨Multiplicative.toAdd x.1, x.2⟩
      invFun := fun x => ⟨Multiplicative.ofAdd x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_two_cases {Hs : Type} [Group Hs] {W : Subgroup Hs} (h : Nat.card ↥W = 2)
    {u : Hs} (hu : u ∈ W) (hu1 : u ≠ 1) : ∀ v ∈ W, v = 1 ∨ v = u := by
  obtain ⟨⟨u', hu'⟩, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : ↥W)).1 h
  intro v hv
  by_cases hv1 : v = 1
  · exact Or.inl hv1
  · refine Or.inr ?_
    have h1 := huniq ⟨v, hv⟩ (fun h' => hv1 (congrArg Subtype.val h'))
    have h2 := huniq ⟨u, hu⟩ (fun h' => hu1 (congrArg Subtype.val h'))
    exact (congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm

theorem commute_of_card_nine {X : Type} [Group X] {E : Subgroup X} (hE : Nat.card E = 9) {x y : X}
    (hx : x ∈ E) (hy : y ∈ E) : x * y = y * x := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (G := ↥E)
    (by rw [hE]; norm_num)).is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩
  exact congrArg Subtype.val h

theorem coprime_ker_mulEquiv {p : ℕ} {S T : Type} [Group S] [Group T] (e : S ≃* T)
    (A : Subgroup S) : Nat.Coprime p (Nat.card ↥(A ⊓ e.toMonoidHom.ker)) := by
  have hk : e.toMonoidHom.ker = ⊥ := (MonoidHom.ker_eq_bot_iff e.toMonoidHom).2 e.injective
  rw [hk, inf_bot_eq, Subgroup.card_bot]
  exact Nat.coprime_one_right p

theorem elation_count_card {G N : Type} [Group G] [Group N] (φ : G →* N) :
    Nat.card G = Nat.card φ.ker * Nat.card φ.range := by
  rw [← Subgroup.index_ker, Subgroup.card_mul_index]

open Equiv Subgroup in
theorem eq_bot_of_normal_odd_perm_five (W : Subgroup (Perm (Fin 5))) [W.Normal]
    (hW : Odd (Nat.card W)) : W = ⊥ := by
  have hle : W ≤ alternatingGroup (Fin 5) := by
    intro w hw
    rw [Equiv.Perm.mem_alternatingGroup]
    have h1 : orderOf w ∣ Nat.card W := Subgroup.orderOf_dvd_natCard W hw
    have hodd : Odd (orderOf w) := Odd.of_dvd_nat hW h1
    have h2 : orderOf (Equiv.Perm.sign w) ∣ orderOf w := orderOf_map_dvd Equiv.Perm.sign w
    have h3 : orderOf (Equiv.Perm.sign w) ∣ 2 := orderOf_dvd_of_pow_eq_one (Int.units_pow_two _)
    have h4 : orderOf (Equiv.Perm.sign w) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 h3 with h | h
      · exact h
      · rw [h] at h2
        exact absurd (Odd.of_dvd_nat hodd h2) (by decide)
    exact orderOf_eq_one_iff.1 h4
  have hn : (W.subgroupOf (alternatingGroup (Fin 5))).Normal := Subgroup.Normal.subgroupOf inferInstance _
  have hs : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  rcases hs.eq_bot_or_eq_top_of_normal (W.subgroupOf (alternatingGroup (Fin 5))) with h | h
  · rw [Subgroup.eq_bot_iff_forall]
    intro w hw
    have : (⟨w, hle hw⟩ : alternatingGroup (Fin 5)) ∈ W.subgroupOf (alternatingGroup (Fin 5)) := hw
    rw [h, Subgroup.mem_bot] at this
    exact congrArg Subtype.val this
  · exfalso
    have hA : alternatingGroup (Fin 5) ≤ W := by
      intro a ha
      have : (⟨a, ha⟩ : alternatingGroup (Fin 5)) ∈ W.subgroupOf (alternatingGroup (Fin 5)) := by
        rw [h]
        exact Subgroup.mem_top _
      exact this
    have hdvd : Nat.card (alternatingGroup (Fin 5)) ∣ Nat.card W := Subgroup.card_dvd_of_le hA
    have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      decide
    rw [h60] at hdvd
    obtain ⟨k, hk⟩ := hW
    omega

theorem eq_bot_or_eq_of_card_two {H : Type*} [Group H] [Finite H] {B B' : Subgroup H}
    (hB : Nat.card B = 2) (hle : B' ≤ B) : B' = ⊥ ∨ B' = B := by
  have hd : Nat.card B' ∣ 2 := hB ▸ Subgroup.card_dvd_of_le hle
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
  · exact Or.inl (Subgroup.eq_bot_of_card_eq B' h1)
  · exact Or.inr (Subgroup.eq_of_le_of_card_ge hle (by rw [h2, hB]))

theorem eq_of_card_four {G : Type*} [Group G] {U : Subgroup G} (hU : Nat.card ↥U = 4)
    {a b c d : G} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {t : G} (ht : t ∈ U) :
    t = a ∨ t = b ∨ t = c ∨ t = d := by
  classical
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hta, htb, htc, htd⟩ := hcon
  have hta' : a ≠ t := fun h => hta h.symm
  have htb' : b ≠ t := fun h => htb h.symm
  have htc' : c ≠ t := fun h => htc h.symm
  have htd' : d ≠ t := fun h => htd h.symm
  have hfin : Finite ↥U := Nat.finite_of_card_ne_zero (by rw [hU]; norm_num)
  have : Fintype ↥U := Fintype.ofFinite ↥U
  have h4 : ((U : Set G).toFinset).card = 4 := by
    rw [← hU, Nat.card_eq_fintype_card]
    exact Set.toFinset_card (U : Set G)
  have hsub : ({a, b, c, d, t} : Finset G) ⊆ (U : Set G).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simpa
  have h5 : ({a, b, c, d, t} : Finset G).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [htd']
    · simp [hcd, htc']
    · simp [hbc, hbd, htb']
    · simp [hab, hac, had, hta']
  have := Finset.card_le_card hsub
  omega

theorem eq_of_card_le_two' {G : Type*} [Group G] {H : Subgroup G} [Finite H]
    (h : Nat.card H ≤ 2) {a b : G} (ha : a ∈ H) (hb : b ∈ H) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    a = b := by
  by_contra hne
  have hinj : Function.Injective
      (![(⟨1, H.one_mem⟩ : H), ⟨a, ha⟩, ⟨b, hb⟩] : Fin 3 → H) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff, eq_comm]
  have := Nat.card_le_card_of_injective _ hinj
  simp at this
  omega

theorem eq_of_le_of_card_two {G : Type*} [Group G] {H F : Subgroup G}
    (hHF : H ≤ F) (hF : Nat.card F = 2) (hH : H ≠ ⊥) : H = F := by
  have hfin : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have hdvd : Nat.card H ∣ Nat.card F := Subgroup.card_dvd_of_le hHF
  have h1 : Nat.card H ≠ 1 := fun h => hH (Subgroup.card_eq_one.mp h)
  rw [hF] at hdvd
  have h2 : Nat.card H = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left h1
  exact Subgroup.eq_of_le_of_card_ge hHF (by omega)

theorem eq_of_le_of_isCyclic {X : Type*} [Group X] [Finite X] {C A B : Subgroup X}
    (hC : IsCyclic C) (hA : A ≤ C) (hB : B ≤ C) (hcard : Nat.card A = Nat.card B) : A = B := by
  have : IsCyclic C := hC
  have h : A.subgroupOf C = B.subgroupOf C := IsCyclic.subgroup_eq_iff_card_eq.mpr (by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB).toEquiv, hcard])
  rw [← Subgroup.map_subgroupOf_eq_of_le hA, ← Subgroup.map_subgroupOf_eq_of_le hB, h]

theorem eq_of_mem_card_four {M : Type*} [Group M] {T : Subgroup M} (hT4 : Nat.card T = 4)
    {u v : M} (hu : u ∈ T) (hv : v ∈ T) (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huv : u ≠ v)
    (huv1 : u * v ≠ 1) (huvu : u * v ≠ u) (huvv : u * v ≠ v) {w : M} (hw : w ∈ T) :
    w = 1 ∨ w = u ∨ w = v ∨ w = u * v := by
  by_contra hne
  push Not at hne
  obtain ⟨hw1, hwu, hwv, hwuv⟩ := hne
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hT4]; norm_num)
  let f : Fin 5 → T := ![⟨1, T.one_mem⟩, ⟨u, hu⟩, ⟨v, hv⟩, ⟨u * v, T.mul_mem hu hv⟩, ⟨w, hw⟩]
  have hf : Function.Injective f := by
    intro i j hij
    have hij' := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij' <;>
      first
        | rfl
        | exact absurd hij' (Ne.symm hu1) | exact absurd hij' hu1
        | exact absurd hij' (Ne.symm hv1) | exact absurd hij' hv1
        | exact absurd hij' (Ne.symm huv) | exact absurd hij' huv
        | exact absurd hij' (Ne.symm huv1) | exact absurd hij' huv1
        | exact absurd hij' (Ne.symm huvu) | exact absurd hij' huvu
        | exact absurd hij' (Ne.symm huvv) | exact absurd hij' huvv
        | exact absurd hij' (Ne.symm hw1) | exact absurd hij' hw1
        | exact absurd hij' (Ne.symm hwu) | exact absurd hij' hwu
        | exact absurd hij' (Ne.symm hwv) | exact absurd hij' hwv
        | exact absurd hij' (Ne.symm hwuv) | exact absurd hij' hwuv
  have h5 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, hT4] at h5
  omega

theorem eq_of_mem_card_three {H : Type*} [Group H] {A : Subgroup H} (hA : Nat.card A = 3) {u x : H}
    (hu : u ∈ A) (hu1 : u ≠ 1) (hx : x ∈ A) : x = 1 ∨ x = u ∨ x = u⁻¹ := by
  have hord : orderOf u = 3 := by
    have h3 : orderOf u ∣ 3 := by
      have h1 : orderOf (⟨u, hu⟩ : A) ∣ Nat.card A := orderOf_dvd_natCard _
      rwa [Subgroup.orderOf_mk, hA] at h1
    rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hu1
    · exact h
  have hfin : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  have hzp : Subgroup.zpowers u = A :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu) (by rw [Nat.card_zpowers, hord, hA])
  rw [← hzp] at hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hu3 : u ^ (3 : ℤ) = 1 := by
    have h := pow_orderOf_eq_one u
    rw [hord] at h
    simpa using h
  have hmod : u ^ k = u ^ (k % 3) := by
    have h1 := zpow_mod_orderOf u k
    rw [hord, Nat.cast_ofNat] at h1
    exact h1.symm
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with h | h | h
  · left; rw [hmod, h, zpow_zero]
  · right; left; rw [hmod, h, zpow_one]
  · right; right
    rw [hmod, h]
    have : u ^ (2 : ℤ) * u = 1 := by
      rw [← zpow_add_one]
      simpa using hu3
    exact eq_inv_of_mul_eq_one_left this

theorem eq_one_of_mem_of_pow {G : Type} [Group G] {N : Subgroup G}
    (hN : ¬ 3 ∣ Nat.card N) {g : G} (hg : g ∈ N) {k : ℕ} (hk : g ^ 3 ^ k = 1) : g = 1 := by
  have h1 : orderOf g ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h2 : orderOf g ∣ Nat.card N := Subgroup.orderOf_dvd_natCard N hg
  have hcop : Nat.Coprime (3 ^ k) (Nat.card N) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hN)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)

theorem eq_one_of_mul_self {C : Type*} [Group C] [Finite C] {R : Subgroup C}
    (hR : Odd (Nat.card R)) {v : C} (hv : v ∈ R) (hvv : v * v = 1) : v = 1 := by
  by_contra hne
  have horder : orderOf v = 2 := orderOf_eq_prime (by rw [sq]; exact hvv) hne
  have hdvd := orderOf_dvd_natCard (⟨v, hv⟩ : R)
  rw [Subgroup.orderOf_mk, horder] at hdvd
  exact (Nat.not_even_iff_odd.mpr hR) (even_iff_two_dvd.mpr hdvd)

theorem eq_one_of_pow_of_coprime {G : Type*} [Group G] {p : ℕ} {D : Subgroup G}
    (hD : Nat.Coprime p (Nat.card D)) {g : G} (hg : g ∈ D) {a : ℕ} (h : g ^ p ^ a = 1) :
    g = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hD.pow_left a)
    (orderOf_dvd_of_pow_eq_one h) (D.orderOf_dvd_natCard hg))

theorem eq_one_of_pow_three_eq_one_of_mem {G : Type*} [Group G] {H : Subgroup G}
    (hH : ¬ 3 ∣ Nat.card H) {g : G} (hg : g ∈ H) (h3 : g ^ 3 = 1) : g = 1 := by
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h3) with h | h
  · exact orderOf_eq_one_iff.mp h
  · exact absurd (h ▸ H.orderOf_dvd_natCard hg) hH

theorem eq_one_of_pow_three_of_not_dvd {G : Type*} [Group G] [Finite G] {Q : Subgroup G}
    (h3 : ¬ 3 ∣ Nat.card Q) {y : G} (hy : y ∈ Q) (h : y ^ 3 = 1) : y = 1 := by
  have h1 : orderOf y ∣ 3 := orderOf_dvd_of_pow_eq_one h
  rcases (Nat.dvd_prime Nat.prime_three).1 h1 with h1 | h1
  · exact orderOf_eq_one_iff.1 h1
  · exact absurd (h1 ▸ Subgroup.orderOf_dvd_natCard Q hy) h3

theorem eq_one_of_pow_two_pow_eq_one_of_odd {N : Type*} [Group N] (R : Subgroup N) (hR : Odd (Nat.card R)) {g : N}
    (hg : g ∈ R) (hg2 : ∃ k : ℕ, g ^ 2 ^ k = 1) : g = 1 := by
  obtain ⟨k, hk⟩ := hg2
  have hcop : Nat.Coprime (2 ^ k) (Nat.card R) :=
    Nat.Coprime.pow_left k ((Nat.prime_two.coprime_iff_not_dvd).mpr hR.not_two_dvd_nat)
  have hdvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk) (Subgroup.orderOf_dvd_natCard R hg)
  rw [Nat.Coprime.gcd_eq_one hcop] at hdvd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)

theorem eq_one_of_sq_eq_one_of_mem_odd {G : Type} [Group G] [Finite G] {O : Subgroup G}
    (hO : Odd (Nat.card O)) {w : G} (hw : w ∈ O) (hw2 : w * w = 1) : w = 1 := by
  have hdvd : orderOf w ∣ Nat.card O := Subgroup.orderOf_dvd_natCard O hw
  have h2 : orderOf w ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact hw2)
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
  · exact orderOf_eq_one_iff.mp h
  · exfalso
    rw [h] at hdvd
    exact (Nat.not_even_iff_odd.mpr hO) (even_iff_two_dvd.mpr hdvd)

theorem eq_one_of_sq_of_mem {X : Type*} [Group X] {Z : Subgroup X} (hZ : Nat.card Z = 3)
    {z : X} (hz : z ∈ Z) (hz2 : z ^ 2 = 1) : z = 1 := by
  have h3 : z ^ 3 = 1 := by
    have h := pow_card_eq_one' (G := Z) (x := ⟨z, hz⟩)
    rw [hZ] at h
    simpa using congrArg Subtype.val h
  calc z = z ^ 3 * (z ^ 2)⁻¹ := by group
    _ = 1 := by rw [h3, hz2, inv_one, one_mul]

theorem eq_one_of_sq_of_mem_odd {X : Type} [Group X] (N : Subgroup X) (hN : Odd (Nat.card N))
    {x : X} (hx : x ∈ N) (hx2 : x * x = 1) : x = 1 := by
  have h1 : orderOf (⟨x, hx⟩ : ↥N) ∣ Nat.card ↥N := orderOf_dvd_natCard _
  have h2 : orderOf (⟨x, hx⟩ : ↥N) ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    simpa [pow_two] using hx2
  have h3 := Nat.dvd_gcd h1 h2
  rw [Nat.Coprime.gcd_eq_one hN.coprime_two_right] at h3
  have := orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)
  exact congrArg Subtype.val this

theorem eq_one_of_two_pow_of_odd_card {X : Type*} [Group X] {Z : Subgroup X} (hZ : Odd (Nat.card Z)) {x : X}
    (hx : x ∈ Z) (hx2 : ∃ k : ℕ, x ^ 2 ^ k = 1) : x = 1 := by
  obtain ⟨k, hk⟩ := hx2
  have h1 : orderOf x ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h2 : orderOf x ∣ Nat.card Z := Subgroup.orderOf_dvd_natCard Z hx
  have hcop : Nat.Coprime (2 ^ k) (Nat.card Z) := (Nat.coprime_two_left.mpr hZ).pow_left k
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)

theorem eq_one_or_eq_of_card_le_two {X : Type*} [Group X] [Finite X] {H : Subgroup X}
    (hH : Nat.card H ≤ 2) {n x : X} (hn : n ∈ H) (hn1 : n ≠ 1) (hx : x ∈ H) :
    x = 1 ∨ x = n := by
  classical
  by_contra hne
  push Not at hne
  have : Fintype H := Fintype.ofFinite H
  have h3 : ({⟨1, one_mem H⟩, ⟨n, hn⟩, ⟨x, hx⟩} : Finset H).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h1 => hne.2 (congrArg Subtype.val h1).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h1 => hn1 (congrArg Subtype.val h1).symm,
        fun h1 => hne.1 (congrArg Subtype.val h1).symm⟩
  have h4 := Finset.card_le_univ ({⟨1, one_mem H⟩, ⟨n, hn⟩, ⟨x, hx⟩} : Finset H)
  rw [h3, ← Nat.card_eq_fintype_card] at h4
  omega

theorem eq_one_or_eq_of_card_subgroup_two {G : Type*} [Group G] (K : Subgroup G) (hK : Nat.card K = 2)
    {t : G} (ht : t ∈ K) (ht1 : t ≠ 1) {x : G} (hx : x ∈ K) : x = 1 ∨ x = t := by
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : K)).1 hK
  by_cases hx1 : (⟨x, hx⟩ : K) = 1
  · exact Or.inl (congrArg Subtype.val hx1)
  · right
    have hT : (⟨t, ht⟩ : K) ≠ 1 := fun h => ht1 (congrArg Subtype.val h)
    exact congrArg Subtype.val ((huniq _ hx1).trans (huniq _ hT).symm)

theorem eq_one_or_eq_of_card_two {G : Type*} [Group G] {H : Subgroup G}
    (hH : Nat.card H = 2) {a : G} (ha : a ∈ H) (ha1 : a ≠ 1) {x : G} (hx : x ∈ H) :
    x = 1 ∨ x = a := by
  rw [Nat.card_eq_two_iff' (1 : H)] at hH
  obtain ⟨y, -, huniq⟩ := hH
  by_cases hx1 : x = 1
  · exact Or.inl hx1
  · right
    have h1 : (⟨x, hx⟩ : H) = y := huniq _ fun h => hx1 (congrArg Subtype.val h)
    have h2 : (⟨a, ha⟩ : H) = y := huniq _ fun h => ha1 (congrArg Subtype.val h)
    exact congrArg Subtype.val (h1.trans h2.symm)

theorem eq_one_or_eq_of_mem_of_card_eq_two {W : Type*} [Group W] {A : Subgroup W} (hA : Nat.card A = 2)
    {t x : W} (ht : t ∈ A) (ht1 : t ≠ 1) (hx : x ∈ A) : x = 1 ∨ x = t := by
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (⟨1, A.one_mem⟩ : A)).mp hA
  by_cases hx1 : x = 1
  · exact Or.inl hx1
  · right
    have h1 := hy ⟨x, hx⟩ (fun h => hx1 (congrArg Subtype.val h))
    have h2 := hy ⟨t, ht⟩ (fun h => ht1 (congrArg Subtype.val h))
    exact congrArg Subtype.val (h1.trans h2.symm)

theorem eq_or_eq_of_between {G : Type*} [Group G] [Finite G] {U V W : Subgroup G}
    (hUV : U ≤ V) (hVW : V ≤ W) (hc : Nat.card W = 2 * Nat.card U) : V = U ∨ V = W := by
  obtain ⟨a, ha⟩ := Subgroup.card_dvd_of_le hUV
  obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le hVW
  have hU0 : 0 < Nat.card U := Nat.card_pos
  have hab : a * b = 2 := by
    rw [hb, ha, mul_assoc] at hc
    have := Nat.eq_of_mul_eq_mul_left hU0 (hc.trans (mul_comm 2 _))
    linarith
  have ha2 : a ∣ 2 := ⟨b, hab.symm⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp ha2 with rfl | rfl
  · left
    exact (Subgroup.eq_of_le_of_card_ge hUV (by rw [ha, mul_one])).symm
  · right
    have hb1 : b = 1 := by omega
    exact Subgroup.eq_of_le_of_card_ge hVW (by rw [hb, hb1, mul_one])

theorem exists_card_eq_two_pow_of_sq_eq_one {X : Type*} [Group X] [Finite X] (E : Subgroup X)
    (hE : ∀ e ∈ E, e * e = 1) : ∃ d : ℕ, Nat.card E = 2 ^ d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 E := fun g => ⟨1, by
    rw [pow_one, pow_two]
    exact Subtype.ext (hE g g.2)⟩
  exact (IsPGroup.iff_card).1 hp

theorem exists_mem_ne_one_ne {Y : Type*} [Group Y] [Finite Y] {K : Subgroup Y}
    (hK : 2 < Nat.card K) (v : Y) : ∃ w ∈ K, w ≠ 1 ∧ w ≠ v := by
  by_contra hne
  push Not at hne
  have hsub : (K : Set Y) ⊆ {1, v} := by
    intro w hw
    by_cases h1 : w = 1
    · exact Or.inl h1
    · exact Or.inr (hne w hw h1)
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({1, v} : Set Y).ncard ≤ 2 :=
    (Set.ncard_insert_le 1 {v}).trans (by rw [Set.ncard_singleton])
  have h3 : Nat.card K = (K : Set Y).ncard := Nat.card_coe_set_eq (K : Set Y)
  omega

theorem exists_mem_ne_two {X : Type*} [Group X] {A : Subgroup X} (hA : 2 < Nat.card A)
    (b : X) : ∃ b' ∈ A, b' ≠ 1 ∧ b' ≠ b := by
  classical
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective fun x : ↥A => decide ((x : X) = 1) := by
    intro x y hxy
    simp only [decide_eq_decide] at hxy
    apply Subtype.ext
    by_cases hx : (x : X) = 1
    · rw [hx, hxy.mp hx]
    · rw [hcon _ x.2 hx, hcon _ y.2 fun hy => hx (hxy.mpr hy)]
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  omega

theorem exists_mem_notMem_of_card_lt {H : Type*} [Group H] [Finite H] (R : Subgroup H)
    (s : Finset H) (hs : s.card < Nat.card R) : ∃ b ∈ R, b ∉ s := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (R : Set H) ⊆ (s : Set H) := fun a ha => hcon a ha
  have h1 : Nat.card R ≤ Nat.card (s : Set H) := Nat.card_mono s.finite_toSet hsub
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
  omega

theorem exists_ne_one_ne {X : Type*} [Group X] [Finite X] {E : Subgroup X}
    (h3 : 3 ≤ Nat.card E) (e₁ : X) : ∃ e₂ ∈ E, e₂ ≠ 1 ∧ e₂ ≠ e₁ := by
  by_contra h
  push Not at h
  have hsub : (E : Set X) ⊆ {1, e₁} := by
    intro e he
    by_cases he1 : e = 1
    · exact Or.inl he1
    · exact Or.inr (h e he he1)
  have h1 : (E : Set X).ncard ≤ ({1, e₁} : Set X).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({1, e₁} : Set X).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  have h3' : Nat.card E = (E : Set X).ncard := Nat.card_coe_set_eq _
  omega

theorem exists_ne_one_ne_of_four_le {X : Type} [Group X] [Finite X] {A : Subgroup X}
    (h4 : 4 ≤ Nat.card A) : ∃ a ∈ A, ∃ b ∈ A, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
  have hA : (A : Set X).ncard = Nat.card A := (Nat.card_coe_set_eq (A : Set X)).symm
  have h1 : ((A : Set X) \ {1}).ncard = (A : Set X).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem (one_mem A)
  have hlt : 1 < ((A : Set X) \ {1}).ncard := by omega
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff).mp hlt
  exact ⟨a, ha.1, b, hb.1, ha.2, hb.2, hab⟩

theorem exists_ne_one_of_card_five {V : Type} [Group V] {W : Subgroup V} (hW : Nat.card W = 5) :
    ∃ w ∈ W, w ≠ 1 := by
  have hbot : W ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hW
    omega
  obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
  exact ⟨a, a.2, fun h => ha (Subtype.ext h)⟩

theorem exists_ne_one_of_card_three {X : Type*} [Group X] {Z : Subgroup X}
    (hZ3 : Nat.card Z = 3) : ∃ w ∈ Z, w ≠ 1 := by
  by_contra h
  push Not at h
  have : Z = ⊥ := (Subgroup.eq_bot_iff_forall Z).mpr h
  rw [this, Subgroup.card_bot] at hZ3
  omega

theorem exists_ne_one_of_one_lt {A : Type} [Group A] [Finite A] (H : Subgroup A) (h : 1 < Nat.card H) :
    ∃ a : A, a ∈ H ∧ a ≠ 1 := by
  have h1 : H ≠ ⊥ := fun hb => by
    rw [hb] at h
    simp at h
  obtain ⟨a, ha⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 h1
  exact ⟨a, a.2, fun h => ha (Subtype.ext h)⟩

theorem exists_normal_card_seven {Q : Type*} [Group Q] [Finite Q] {m : ℕ}
    (hQ : Nat.card Q = 7 * m) (hm : m ∣ 12) :
    ∃ P : Subgroup Q, P.Normal ∧ Nat.card P = 7 := by
  classical
  have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hdvd : 7 ∣ Nat.card Q := ⟨m, hQ⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := Q) 7 hdvd
  set P : Subgroup Q := Subgroup.zpowers g with hP
  have hPcard : Nat.card P = 7 := by rw [hP, Nat.card_zpowers, hg]
  have hP7 : IsPGroup 7 P := IsPGroup.of_card (n := 1) (by rw [hPcard, pow_one])
  have hidx : P.index = m := by
    have := P.card_mul_index
    rw [hPcard, hQ] at this
    omega
  have hm12 : m ≤ 12 := Nat.le_of_dvd (by norm_num) hm
  have hnd : ¬ 7 ∣ P.index := by
    rw [hidx]
    intro h
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
    interval_cases m <;> omega
  let S : Sylow 7 Q := hP7.toSylow hnd
  have hSP : (S : Subgroup Q) = P := IsPGroup.toSylow_coe hP7 hnd
  have hmod := card_sylow_modEq_one 7 Q
  have hdv : Nat.card (Sylow 7 Q) ∣ m := by
    have := S.card_dvd_index
    rwa [hSP, hidx] at this
  have hone : Nat.card (Sylow 7 Q) = 1 := by
    have hle : Nat.card (Sylow 7 Q) ≤ 12 :=
      (Nat.le_of_dvd (by omega) hdv).trans hm12
    have hmod' : Nat.card (Sylow 7 Q) % 7 = 1 := hmod
    have hdv' : Nat.card (Sylow 7 Q) ∣ 12 := hdv.trans hm
    interval_cases h : Nat.card (Sylow 7 Q) <;> omega
  have hsub : Subsingleton (Sylow 7 Q) := by
    have : Nonempty (Sylow 7 Q) := ⟨S⟩
    exact (Nat.card_eq_one_iff_unique.mp hone).1
  have hn : (S : Subgroup Q).Normal := Sylow.normal_of_subsingleton S
  exact ⟨P, hSP ▸ hn, hPcard⟩

theorem exists_normal_five {X : Type} [Group X] [Finite X] (hcard : Nat.card X = 20) :
    ∃ N : Subgroup X, N.Normal ∧ Nat.card N = 5 := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨P⟩ : Nonempty (Sylow 5 X) := inferInstance
  have hPcard : Nat.card (P : Subgroup X) = 5 := by
    rw [P.card_eq_multiplicity, hcard]
    have : (20 : ℕ).factorization 5 = 1 := by
      have h20 : (20 : ℕ) = 5 * 4 := by norm_num
      rw [h20, Nat.factorization_mul (by norm_num) (by norm_num)]
      have h4 : (4 : ℕ).factorization 5 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)
      simp [h4, Nat.Prime.factorization_self Nat.prime_five]
    rw [this]
    norm_num
  have hidx : (P : Subgroup X).index = 4 := by
    have := (P : Subgroup X).card_mul_index
    rw [hPcard, hcard] at this
    omega
  have hn5 : Nat.card (Sylow 5 X) = 1 := by
    have h1 := card_sylow_modEq_one 5 X
    have h2 := P.card_dvd_index
    rw [hidx] at h2
    have hle : Nat.card (Sylow 5 X) ≤ 4 := Nat.le_of_dvd (by norm_num) h2
    have hpos : 0 < Nat.card (Sylow 5 X) := Nat.card_pos
    unfold Nat.ModEq at h1
    interval_cases h : Nat.card (Sylow 5 X) <;> simp_all
  have hsub : Subsingleton (Sylow 5 X) := by
    have : Nat.card (Sylow 5 X) ≤ 1 := hn5.le
    exact (Finite.card_le_one_iff_subsingleton).mp (by simpa [Nat.card_eq_fintype_card] using this)
  exact ⟨P, Sylow.normal_of_subsingleton P, hPcard⟩

theorem exists_not_mem_of_length_lt {G : Type*} [Group G] (A : Subgroup G) (F : List G)
    (h : F.length < Nat.card A) : ∃ x ∈ A, x ∉ F := by
  classical
  by_contra hcon
  have hsub : (A : Set G) ⊆ ↑F.toFinset := fun x hx => by
    simpa using by_contra fun hxF => hcon ⟨x, hx, hxF⟩
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at this
  exact absurd (this.trans (List.toFinset_card_le F)) (not_le.2 h)

theorem exists_of_card_eq_two {G : Type*} [Group G] {Z : Subgroup G} (hZ : Nat.card ↥Z = 2) :
    ∃ z ∈ Z, z ≠ 1 ∧ z * z = 1 ∧ ∀ x ∈ Z, x = 1 ∨ x = z := by
  obtain ⟨y, hy, huniq⟩ := (Nat.card_eq_two_iff' (1 : ↥Z)).1 hZ
  have : Finite ↥Z := Nat.finite_of_card_ne_zero (by rw [hZ]; norm_num)
  refine ⟨y, y.2, fun h => hy (Subtype.ext h), ?_, fun x hx => ?_⟩
  · have h1 : y ^ Nat.card ↥Z = 1 := pow_card_eq_one'
    rw [hZ, sq] at h1
    exact congrArg Subtype.val h1
  · by_cases h1 : x = 1
    · exact Or.inl h1
    · right
      have := huniq ⟨x, hx⟩ (fun h => h1 (congrArg Subtype.val h))
      exact congrArg Subtype.val this

theorem exists_of_card_two {S : Type*} [Group S] {H : Subgroup S}
    (h : Nat.card H = 2) : ∃ z ∈ H, z ≠ 1 ∧ ∀ f ∈ H, f = 1 ∨ f = z := by
  obtain ⟨z, hz1, hzu⟩ := (Nat.card_eq_two_iff' (1 : H)).mp h
  refine ⟨z, z.2, fun h1 => hz1 (Subtype.ext h1), fun f hf => ?_⟩
  by_cases h1 : f = 1
  · exact Or.inl h1
  · exact Or.inr (congrArg Subtype.val (hzu ⟨f, hf⟩ fun h2 => h1 (congrArg Subtype.val h2)))

theorem exists_pair_of_card_two {G : Type*} [Group G] (Z : Subgroup G)
    (h : Nat.card Z = 2) : ∃ z0 ∈ Z, z0 ≠ 1 ∧ ∀ z ∈ Z, z = 1 ∨ z = z0 := by
  obtain ⟨x, y, hxy, hs⟩ := Nat.card_eq_two_iff.1 h
  have h1 : (1 : Z) ∈ ({x, y} : Set Z) := by rw [hs]; trivial
  have hall : ∀ w : Z, w = x ∨ w = y := fun w => by
    have : w ∈ ({x, y} : Set Z) := by rw [hs]; trivial
    simpa using this
  rcases h1 with h1 | h1
  · refine ⟨(y : G), y.2, fun h => hxy ?_, fun z hz => ?_⟩
    · apply Subtype.ext
      rw [← h1, h]
      rfl
    · rcases hall ⟨z, hz⟩ with h | h
      · left; rw [← h1] at h; simpa using congrArg Subtype.val h
      · right; exact congrArg Subtype.val h
  · simp only [Set.mem_singleton_iff] at h1
    refine ⟨(x : G), x.2, fun h => hxy ?_, fun z hz => ?_⟩
    · apply Subtype.ext
      rw [← h1, h]
      rfl
    · rcases hall ⟨z, hz⟩ with h | h
      · right; exact congrArg Subtype.val h
      · left; rw [← h1] at h; simpa using congrArg Subtype.val h

theorem exists_two_ne_of_card_four {G : Type*} [Group G] (W : Subgroup G) (hW4 : Nat.card W = 4) :
    ∃ x ∈ W, ∃ y ∈ W, x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y := by
  classical
  have : Finite W := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype W := Fintype.ofFinite W
  have : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx1⟩ := exists_ne (1 : W)
  obtain ⟨y, hy1, hyx⟩ : ∃ y : W, y ≠ 1 ∧ y ≠ x := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset W) ⊆ {1, x} := by
      intro w _
      by_cases hw : w = 1
      · simp [hw]
      · simp [h w hw]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hW4] at this
    have h2 : ({1, x} : Finset W).card ≤ 2 := Finset.card_le_two
    omega
  exact ⟨x, x.2, y, y.2, fun h => hx1 (Subtype.ext h), fun h => hy1 (Subtype.ext h),
    fun h => hyx (Subtype.ext h).symm⟩

theorem exists_two_ne_one_of_four_le {P : Type*} [Group P] {V : Subgroup P}
    (h4 : 4 ≤ Nat.card V) : ∃ x ∈ V, ∃ y ∈ V, x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y := by
  classical
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype V := Fintype.ofFinite V
  have h3 : 2 < (Finset.univ.erase (1 : V)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.1 (by omega : 1 < (Finset.univ.erase (1 : V)).card)
  rw [Finset.mem_erase] at ha hb
  exact ⟨a, a.2, b, b.2, fun h => ha.1 (Subtype.ext h), fun h => hb.1 (Subtype.ext h),
    fun h => hab (Subtype.ext h)⟩

theorem exists_two_ne_one_of_two_lt {X : Type*} [Group X] {U : Subgroup X} [Finite U]
    (hU : 2 < Nat.card U) : ∃ a ∈ U, ∃ c ∈ U, a ≠ 1 ∧ c ≠ 1 ∧ a ≠ c := by
  classical
  have : Fintype U := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hU
  obtain ⟨x, y, w, hxy, hxw, hyw⟩ := Fintype.two_lt_card_iff.1 hU
  by_cases hx : (x : X) = 1
  · exact ⟨y, y.2, w, w.2, fun h => hxy (Subtype.ext (hx.trans h.symm)),
      fun h => hxw (Subtype.ext (hx.trans h.symm)), fun h => hyw (Subtype.ext h)⟩
  · by_cases hy : (y : X) = 1
    · exact ⟨x, x.2, w, w.2, hx, fun h => hyw (Subtype.ext (hy.trans h.symm)),
        fun h => hxw (Subtype.ext h)⟩
    · exact ⟨x, x.2, y, y.2, hx, hy, fun h => hxy (Subtype.ext h)⟩

theorem exists_two_of_card_four {M : Type} [Group M] {V : Subgroup M} (hV : Nat.card V = 4) :
    ∃ a ∈ V, ∃ b ∈ V, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
  classical
  have h1 : 1 < Nat.card V := by omega
  obtain ⟨a, haV, ha1⟩ : ∃ a ∈ V, a ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have : V = ⊥ := (Subgroup.eq_bot_iff_forall V).2 hcon
    rw [this, Subgroup.card_bot] at hV
    omega
  obtain ⟨b, hbV, hb1, hba⟩ : ∃ b ∈ V, b ≠ 1 ∧ b ≠ a := by
    by_contra hcon
    push Not at hcon
    have hsub : (V : Set M) ⊆ {1, a} := by
      intro x hx
      by_cases hx1 : x = 1
      · simp [hx1]
      · simp [hcon x hx hx1]
    have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h3 : ({1, a} : Set M).ncard ≤ 2 := by
      calc ({1, a} : Set M).ncard ≤ ({a} : Set M).ncard + 1 := Set.ncard_insert_le 1 {a}
        _ = 2 := by rw [Set.ncard_singleton]
    have h4 : Nat.card V = (V : Set M).ncard := (Nat.card_coe_set_eq (V : Set M)).symm ▸ rfl
    omega
  exact ⟨a, haV, b, hbV, ha1, hb1, hba.symm⟩

theorem forall_mem_of_nodup {K : Type*} [Group K] [Finite K] {S : Subgroup K} {Le : List K}
    (hn : Le.Nodup) (hmem : ∀ x ∈ Le, x ∈ S) (hc : Nat.card S ≤ Le.length) :
    ∀ z ∈ S, z ∈ Le := by
  classical
  have hsub : (Le.toFinset : Set K) ⊆ (S : Set K) := fun x hx => hmem x (by simpa using hx)
  have h1 : (Le.toFinset : Set K).ncard = Le.length := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hn]
  have h2 : (S : Set K).ncard = Nat.card S := by rw [← Nat.card_coe_set_eq]; rfl
  have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  intro z hz
  have : z ∈ (Le.toFinset : Set K) := by rw [heq]; exact hz
  simpa using this

theorem ggEq_one_of_mem_odd {H : Type} [Group H] [Finite H] {O : Subgroup H}
    (hO : Odd (Nat.card O)) {y : H} (hy : y ∈ O) {k : ℕ} (hk : y ^ 2 ^ k = 1) : y = 1 := by
  have h1 : orderOf y ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h2 : orderOf y ∣ Nat.card O := by
    have := orderOf_dvd_natCard (⟨y, hy⟩ : O)
    rwa [Subgroup.orderOf_mk] at this
  have hcop : Nat.Coprime (2 ^ k) (Nat.card O) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hO)
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hcop h1 h2)

theorem ggRCSS_card_comap_of_surjective {A B : Type*} [Group A] [Group B] [Finite A]
    (f : A →* B) (hf : Function.Surjective f) (U : Subgroup B) :
    Nat.card (U.comap f) = Nat.card U * Nat.card f.ker := by
  have : Finite B := Finite.of_surjective f hf
  have h1 := (U.comap f).card_mul_index
  have h3 : (U.comap f).index = U.index := U.index_comap_of_surjective hf
  have h4 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have h5 : Nat.card (A ⧸ f.ker) = Nat.card B :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv
  have hpos : 0 < (U.comap f).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc Nat.card (U.comap f) * (U.comap f).index = Nat.card A := h1
    _ = Nat.card B * Nat.card f.ker := by rw [h4, h5]
    _ = Nat.card U * U.index * Nat.card f.ker := by rw [U.card_mul_index]
    _ = Nat.card U * Nat.card f.ker * (U.comap f).index := by rw [h3]; ring

theorem gzNo_card_mul_le {G : Type*} [Group G] [Finite G] {A B Z : Subgroup G}
    (hA : A ≤ Z) (hB : B ≤ Z) :
    Nat.card ↥A * Nat.card ↥B ≤ Nat.card ↥Z * Nat.card ↥(A ⊓ B) := by
  have h1 := Subgroup.relIndex_mul_card (H := B) (K := A)
  have h2 := Subgroup.relIndex_mul_card (H := B) (K := Z)
  rw [inf_eq_left.mpr hB] at h2
  rw [inf_comm] at h1
  have hpos : 0 < Nat.card ↥Z := Nat.card_pos
  have hne : B.relIndex Z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    omega
  have h3 : B.relIndex A ≤ B.relIndex Z := Subgroup.relIndex_le_of_le_right hA hne
  calc Nat.card ↥A * Nat.card ↥B = B.relIndex A * Nat.card ↥(A ⊓ B) * Nat.card ↥B := by rw [h1]
    _ ≤ B.relIndex Z * Nat.card ↥(A ⊓ B) * Nat.card ↥B := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h3
    _ = Nat.card ↥Z * Nat.card ↥(A ⊓ B) := by rw [← h2]; ring

theorem inf_eq_bot_of_card_three {K : Type*} [Group K] {A B : Subgroup K} (hA : Nat.card A = 3)
    (hB : Nat.card B = 3) (hne : A ≠ B) : A ⊓ B = ⊥ := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  by_contra hbot
  have hd : Nat.card ↥(A ⊓ B) ∣ 3 := hA ▸ Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h3
  · exact hbot (Subgroup.card_eq_one.mp h1)
  · have e1 : A ⊓ B = A := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h3, hA])
    have e2 : A ⊓ B = B := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h3, hB])
    exact hne (e1.symm.trans e2)

lemma inf_eq_bot_of_card_three_ne {G : Type} [Group G] [Finite G] {H K : Subgroup G}
    (hH : Nat.card H = 3) (hK : Nat.card K = 3) (hne : H ≠ K) : H ⊓ K = ⊥ := by
  classical
  by_contra hbot
  obtain ⟨y, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
  have hyH : (y : G) ∈ H := (Subgroup.mem_inf.mp y.2).1
  have hyK : (y : G) ∈ K := (Subgroup.mem_inf.mp y.2).2
  have hyne : (y : G) ≠ 1 := by
    intro h
    exact hy1 (Subtype.ext h)
  have hdvdH : orderOf (y : G) ∣ 3 := by
    have h := Subgroup.orderOf_dvd_natCard H hyH
    rwa [hH] at h
  have ho3 : orderOf (y : G) = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvdH with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hyne
    · exact h3
  have hzH : Subgroup.zpowers (y : G) = H := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyH) ?_
    rw [hH, Nat.card_zpowers, ho3]
  have hzK : Subgroup.zpowers (y : G) = K := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyK) ?_
    rw [hK, Nat.card_zpowers, ho3]
  exact hne (hzH.symm.trans hzK)

theorem inf_eq_bot_of_pow_three_eq_one_of_not_dvd_card {G : Type} [Group G] {E R : Subgroup G}
    (hE : ∀ x ∈ E, x ^ 3 = 1) (hR : ¬ 3 ∣ Nat.card R) : E ⊓ R = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h3 : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one (hE x hx.1)
  have hR' : orderOf x ∣ Nat.card R := Subgroup.orderOf_dvd_natCard R hx.2
  rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h | h
  · exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp h)
  · exact absurd (h ▸ hR') hR

theorem injOn_of_natCard_map {M X : Type} [Group M] [Group X] [Finite M] (ψ : M →* X)
    {R : Subgroup M} (h : Nat.card R = Nat.card (R.map ψ)) :
    ∀ r ∈ R, ∀ s ∈ R, ψ r = ψ s → r = s := by
  have hbij : Function.Bijective (ψ.subgroupMap R) :=
    (ψ.subgroupMap_surjective R).bijective_of_nat_card_le h.le
  intro r hr s hs hrs
  have := hbij.1 (a₁ := ⟨r, hr⟩) (a₂ := ⟨s, hs⟩) (Subtype.ext hrs)
  exact congrArg Subtype.val this

theorem injective_of_card_le {G K : Type*} [Group G] [Group K] [Finite G] (f : G →* K)
    (h : Nat.card G ≤ Nat.card f.range) : Function.Injective f := by
  have hb := f.rangeRestrict_surjective.bijective_of_nat_card_le h
  intro a b hab
  exact hb.1 (Subtype.ext hab)

theorem injective_of_card_range {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H)
    (h : Nat.card f.range = Nat.card G) : Function.Injective f := by
  rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.card_eq_one]
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, h] at h1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans (one_mul _).symm)

theorem inv_card_map_mul_card_inf_ker {A B : Type} [Group A] [Group B] [Finite A] (f : A →* B)
    (S : Subgroup A) : Nat.card (S.map f) * Nat.card (S ⊓ f.ker : Subgroup A) = Nat.card S := by
  have h1 : (f.comp S.subtype).range = S.map f := by
    ext y; simp [Subgroup.mem_map]
  have h2 : Nat.card ((f.comp S.subtype).ker) = Nat.card (S ⊓ f.ker : Subgroup A) := by
    have : (f.comp S.subtype).ker.map S.subtype = (S ⊓ f.ker : Subgroup A) := by
      ext y
      simp only [Subgroup.mem_map, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Subgroup.mem_inf]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
      · rintro ⟨hy, hf⟩; exact ⟨⟨y, hy⟩, hf, rfl⟩
    rw [← this, Subgroup.card_map_of_injective S.subtype_injective]
  have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (f.comp S.subtype).ker
  have h4 := Nat.card_congr (QuotientGroup.quotientKerEquivRange (f.comp S.subtype)).toEquiv
  rw [h1] at h4
  rw [← h2, ← h4]
  exact h3.symm

theorem jm_card_sup_mul_card_inf {Q : Type*} [Group Q] (A B : Subgroup Q)
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
  have hcm : ∀ (a : ↥A) (b : ↥B), Commute (A.subtype a) (B.subtype b) :=
    fun a b => hc a a.2 b b.2
  obtain ⟨φ, hφ⟩ : ∃ φ : ↥A × ↥B →* Q, φ = A.subtype.noncommCoprod B.subtype hcm := ⟨_, rfl⟩
  have happ : ∀ p : ↥A × ↥B, φ p = (p.1 : Q) * (p.2 : Q) := fun p => by rw [hφ]; rfl
  have hrange : φ.range = A ⊔ B := by
    rw [hφ, MonoidHom.noncommCoprod_range, Subgroup.range_subtype, Subgroup.range_subtype]
  have hker : Nat.card ↥φ.ker = Nat.card ↥(A ⊓ B) := by
    have key : ∀ u : ↥φ.ker, (u.1.1 : Q) * (u.1.2 : Q) = 1 := fun u => by
      have := u.2
      rw [MonoidHom.mem_ker, happ] at this
      exact this
    refine Nat.card_congr
      { toFun := fun u => ⟨(u.1.1 : Q), u.1.1.2, by
          rw [eq_inv_of_mul_eq_one_left (key u)]; exact B.inv_mem u.1.2.2⟩
        invFun := fun x => ⟨(⟨(x : Q), x.2.1⟩, ⟨(x : Q)⁻¹, B.inv_mem x.2.2⟩), by
          rw [MonoidHom.mem_ker, happ]
          exact mul_inv_cancel _⟩
        left_inv := fun u => ?_
        right_inv := fun x => rfl }
    exact Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext (inv_eq_of_mul_eq_one_right (key u))))
  have h1 := Subgroup.card_ker_mul_card_range φ
  rw [Nat.card_prod, hker] at h1
  have h2 : Nat.card ↥φ.range = Nat.card ↥(A ⊔ B) := by rw [hrange]
  rw [h2] at h1
  rw [mul_comm]
  exact h1

theorem k3_card_sup_mul_card_inf {H : Type*} [Group H] [Finite H] (L R : Subgroup H)
    (hc : ∀ x ∈ L, ∀ y ∈ R, x * y = y * x) :
    Nat.card (L ⊔ R : Subgroup H) * Nat.card (L ⊓ R : Subgroup H) = Nat.card L * Nat.card R := by
  let μ : L × R →* H := MonoidHom.noncommCoprod L.subtype R.subtype fun x y => hc x x.2 y y.2
  have hμ : ∀ x : L × R, μ x = (x.1 : H) * x.2 := fun _ => rfl
  have hrange : μ.range = L ⊔ R := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hμ]
      exact mul_mem (Subgroup.mem_sup_left x.1.2) (Subgroup.mem_sup_right x.2.2)
    · refine sup_le (fun l hl => ⟨(⟨l, hl⟩, 1), by rw [hμ]; simp⟩)
        (fun r hr => ⟨(1, ⟨r, hr⟩), by rw [hμ]; simp⟩)
  have hker : Nat.card μ.ker = Nat.card (L ⊓ R : Subgroup H) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨(x.1.1 : H), x.1.1.2, ?_⟩
        invFun := fun z => ⟨(⟨z, z.2.1⟩, ⟨(z : H)⁻¹, inv_mem z.2.2⟩), ?_⟩
        left_inv := fun x => ?_
        right_inv := fun z => rfl }
    · have h := x.2
      rw [MonoidHom.mem_ker, hμ, mul_eq_one_iff_eq_inv] at h
      rw [h]
      exact R.inv_mem x.1.2.2
    · rw [MonoidHom.mem_ker, hμ]
      exact mul_inv_cancel _
    · apply Subtype.ext
      have h := x.2
      rw [MonoidHom.mem_ker, hμ, mul_eq_one_iff_inv_eq] at h
      exact Prod.ext rfl (Subtype.ext h)
  have := Subgroup.card_ker_mul_card_range μ
  rw [hrange, hker, Nat.card_prod] at this
  rw [mul_comm]
  exact this

open scoped commutatorElement in
open Subgroup in
theorem le_normalizer_of_card_le_two_mul {G : Type} [Group G] [Finite G] {K C : Subgroup G}
    (hle : K ≤ C) (hcard : Nat.card C ≤ 2 * Nat.card K) : C ≤ normalizer (K : Set G) := by
  have hc : Nat.card ↥(K.subgroupOf C) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have hmul := (K.subgroupOf C).card_mul_index
  have hpos : 0 < Nat.card K := Nat.card_pos
  have h0 : (K.subgroupOf C).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx : (K.subgroupOf C).index ≤ 2 := by
    rw [hc] at hmul
    nlinarith
  have hn : (K.subgroupOf C).Normal := by
    rcases (by omega : (K.subgroupOf C).index = 1 ∨ (K.subgroupOf C).index = 2) with h1 | h1
    · rw [Subgroup.index_eq_one] at h1
      rw [h1]
      infer_instance
    · exact Subgroup.normal_of_index_eq_two h1
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hle).1 hn

theorem map_card_mul_kernel_card {G N : Type*} [Group G] [Group N] (f : G →* N)
    (H : Subgroup G) : Nat.card (H.map f) * Nat.card (f.ker.subgroupOf H) = Nat.card H := by
  have h := Subgroup.card_ker_mul_card_range (f.domRestrict H)
  rwa [MonoidHom.ker_domRestrict, MonoidHom.domRestrict_range, mul_comm] at h

theorem map_subgroup_natCard {G H : Type*} [Group G] [Group H] (Φ : G ≃* H) (F : Subgroup G) :
    Nat.card (F.map (Φ : G →* H)) = Nat.card F :=
  Subgroup.card_map_of_injective Φ.injective

theorem mem_four_of_card {G : Type} [Group G] [Finite G] {E : Subgroup G}
    (hE4 : Nat.card ↥E = 4) {a₀ y : G}
    (haE : a₀ ∈ E) (hyE : y ∈ E) (ha1 : a₀ ≠ 1) (hy1 : y ≠ 1) (hay : a₀ ≠ y)
    (hsq : ∀ e ∈ E, e * e = 1) {e : G} (he : e ∈ E) :
    e = 1 ∨ e = a₀ ∨ e = y ∨ e = a₀ * y := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨he1, hea, hey, heay⟩ := hne
  have hay1 : a₀ * y ≠ 1 := by
    intro h
    have h1 : y = a₀⁻¹ := eq_inv_of_mul_eq_one_right h
    have h2 : a₀⁻¹ = a₀ := inv_eq_of_mul_eq_one_right (hsq a₀ haE)
    exact hay (h1.trans h2).symm
  have hay2 : a₀ * y ≠ a₀ := fun h => hy1 (mul_eq_left.1 h)
  have hay3 : a₀ * y ≠ y := fun h => ha1 (mul_eq_right.1 h)
  have hmul : a₀ * y ∈ E := E.mul_mem haE hyE
  let f : Fin 5 → ↥E := ![1, ⟨a₀, haE⟩, ⟨y, hyE⟩, ⟨a₀ * y, hmul⟩, ⟨e, he⟩]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, Subtype.ext_iff, eq_comm]
  have h5 : 5 ≤ Nat.card ↥E := by
    simpa using Nat.card_le_card_of_injective f hinj
  omega

theorem mem_klein_four {G : Type*} [Group G] {F : Subgroup G}
    (hF4 : Nat.card F = 4) (hF2 : ∀ f ∈ F, f * f = 1) {f₁ f₂ : G} (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F)
    (h1 : f₁ ≠ 1) (h2 : f₂ ≠ 1) (h12 : f₁ ≠ f₂) :
    ∀ f ∈ F, f = 1 ∨ f = f₁ ∨ f = f₂ ∨ f = f₁ * f₂ := by
  classical
  intro f hf
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcon
  have hfin : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite F
  have hinv2 : f₂⁻¹ = f₂ := inv_eq_of_mul_eq_one_right (hF2 f₂ hf₂)
  have e1 : f₁ * f₂ ≠ 1 := fun h => h12 (by
    have := mul_eq_one_iff_eq_inv.mp h
    rw [hinv2] at this
    exact this)
  have e2 : f₁ * f₂ ≠ f₁ := fun h => h2 (by simpa using h)
  have e3 : f₁ * f₂ ≠ f₂ := fun h => h1 (by simpa using h)
  let a : F := ⟨f₁, hf₁⟩
  let b : F := ⟨f₂, hf₂⟩
  let c : F := ⟨f₁ * f₂, F.mul_mem hf₁ hf₂⟩
  let d : F := ⟨f, hf⟩
  have hS : ({1, a, b, c, d} : Finset F).card = 5 := by
    have n1 : (1 : F) ∉ ({a, b, c, d} : Finset F) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> [exact h1 (congrArg Subtype.val h).symm;
        exact h2 (congrArg Subtype.val h).symm; exact e1 (congrArg Subtype.val h).symm;
        exact hc1 (congrArg Subtype.val h).symm]
    have n2 : a ∉ ({b, c, d} : Finset F) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> [exact h12 (congrArg Subtype.val h);
        exact e2 (congrArg Subtype.val h).symm; exact hc2 (congrArg Subtype.val h).symm]
    have n3 : b ∉ ({c, d} : Finset F) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩ <;> intro h <;> [exact e3 (congrArg Subtype.val h).symm;
        exact hc3 (congrArg Subtype.val h).symm]
    have n4 : c ∉ ({d} : Finset F) := by
      simp only [Finset.mem_singleton]
      intro h
      exact hc4 (congrArg Subtype.val h).symm
    rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
      Finset.card_insert_of_notMem n3, Finset.card_insert_of_notMem n4, Finset.card_singleton]
  have := Finset.card_le_univ ({1, a, b, c, d} : Finset F)
  rw [hS, ← Nat.card_eq_fintype_card, hF4] at this
  omega

theorem mem_of_nodup_card {Γ : Type*} [Group Γ] (Q : Subgroup Γ) [Finite Q] (l : List Γ)
    (hnd : l.Nodup) (hl : ∀ x ∈ l, x ∈ Q) (hc : Nat.card Q ≤ l.length) : ∀ q ∈ Q, q ∈ l := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  intro q hq
  let t : Finset Γ := (Finset.univ : Finset Q).map (Function.Embedding.subtype (· ∈ Q))
  have htcard : t.card = Nat.card Q := by
    rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hsub : l.toFinset ⊆ t := by
    intro x hx
    rw [List.mem_toFinset] at hx
    show x ∈ (Finset.univ : Finset Q).map (Function.Embedding.subtype (· ∈ Q))
    rw [Finset.mem_map]
    exact ⟨⟨x, hl x hx⟩, Finset.mem_univ _, rfl⟩
  have hcardle : t.card ≤ l.toFinset.card := by
    rw [htcard, List.toFinset_card_of_nodup hnd]; exact hc
  have heq : l.toFinset = t := Finset.eq_of_subset_of_card_le hsub hcardle
  have hqt : q ∈ t := by
    show q ∈ (Finset.univ : Finset Q).map (Function.Embedding.subtype (· ∈ Q))
    rw [Finset.mem_map]
    exact ⟨⟨q, hq⟩, Finset.mem_univ _, rfl⟩
  rw [← heq] at hqt
  exact List.mem_toFinset.mp hqt

theorem mem_of_pow_card_eq_one {C : Type*} [Group C] [Finite C] [IsCyclic C]
    (H : Subgroup C) {x : C} (hx : x ^ Nat.card H = 1) : x ∈ H := by
  classical
  have := Fintype.ofFinite C
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hle := IsCyclic.card_pow_eq_one_le (α := C) hpos
  have hsub : (H : Set C).toFinset ⊆ Finset.univ.filter (fun a : C => a ^ Nat.card H = 1) := by
    intro y hy
    rw [Set.mem_toFinset] at hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : (⟨y, hy⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    exact congrArg Subtype.val h1
  have hcard : (H : Set C).toFinset.card = Nat.card H := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    rfl
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hle)
  have hxS : x ∈ Finset.univ.filter (fun a : C => a ^ Nat.card H = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  rw [← heq, Set.mem_toFinset] at hxS
  exact hxS

open Subgroup in
theorem movesLines_map {H G' : Type*} [Group H] [Group G'] {p : ℕ} (f : H →* G')
    (hf : Function.Injective f) {V : Subgroup H} {σ : H} (hσ : σ ∈ normalizer (V : Set H))
    (hmove : ∀ D : Subgroup H, D ≤ V → Nat.card D = p → ∃ d ∈ D, σ * d * σ⁻¹ ∉ D) :
    f σ ∈ normalizer ((V.map f : Subgroup G') : Set G') ∧
      ∀ D : Subgroup G', D ≤ V.map f → Nat.card D = p → ∃ d ∈ D, f σ * d * (f σ)⁻¹ ∉ D := by
  refine ⟨le_normalizer_map f ⟨σ, hσ, rfl⟩, fun D hD hDc => ?_⟩
  have hDr : D ≤ f.range := hD.trans (map_le_range f V)
  obtain ⟨d, hd, hdσ⟩ := hmove (D.comap f)
    (fun v hv => by
      obtain ⟨w, hw, hwv⟩ := hD hv
      exact hf hwv ▸ hw)
    (by rw [← card_map_of_injective hf, map_comap_eq_self hDr, hDc])
  refine ⟨f d, hd, fun h => hdσ ?_⟩
  rw [mem_comap, map_mul, map_mul, map_inv]
  exact h

theorem mul_card_le_of_cosets {G : Type*} [Group G] {D M : Subgroup G} [Finite M] (hDM : D ≤ M)
    {k : ℕ} (g : Fin k → G) (hg : ∀ j, g j ∈ M)
    (hd : ∀ i j, (g i)⁻¹ * g j ∈ D → i = j) : k * Nat.card D ≤ Nat.card M := by
  have hinj : Function.Injective fun p : Fin k × D => (⟨g p.1 * p.2, M.mul_mem (hg p.1)
      (hDM p.2.2)⟩ : M) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e
    simp only [Subtype.mk.injEq] at e
    have hij : (g i)⁻¹ * g j = (a : G) * (b : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_assoc, mul_inv_cancel, mul_one]
    have hi : i = j := hd i j (hij ▸ D.mul_mem a.2 (D.inv_mem b.2))
    subst hi
    have hab : (a : G) = b := mul_left_cancel e
    rw [Subtype.ext hab]
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin] at this

theorem mul_mem_of_card_le {G : Type*} [Group G] [Finite G] {Xb Q : Subgroup G}
    (hXQ : Xb ≤ Q) (hcard : Nat.card Q ≤ 2 * Nat.card Xb) {a b : G} (ha : a ∈ Q) (hb : b ∈ Q)
    (ha' : a ∉ Xb) (hb' : b ∉ Xb) : a * b ∈ Xb := by
  set H : Subgroup Q := Xb.subgroupOf Q with hH
  have hHcard : Nat.card H = Nat.card Xb :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hXQ).toEquiv
  have h1 := Subgroup.card_mul_index H
  rw [hHcard] at h1
  have hpos : 0 < Nat.card Xb := Nat.card_pos
  have hidx : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hle : H.index ≤ 2 := by
    by_contra hcon
    push Not at hcon
    have : 2 * Nat.card Xb < Nat.card Xb * H.index := by nlinarith
    omega
  have hne1 : H.index ≠ 1 := by
    intro h
    have htop : H = ⊤ := Subgroup.index_eq_one.1 h
    have : (⟨a, ha⟩ : Q) ∈ H := htop ▸ Subgroup.mem_top _
    exact ha' (Subgroup.mem_subgroupOf.1 this)
  have h2 : H.index = 2 := by omega
  have hmul := Subgroup.mul_mem_iff_of_index_two (a := (⟨a, ha⟩ : Q)) (b := (⟨b, hb⟩ : Q)) h2
  have haH : (⟨a, ha⟩ : Q) ∉ H := fun h => ha' (Subgroup.mem_subgroupOf.1 h)
  have hbH : (⟨b, hb⟩ : Q) ∉ H := fun h => hb' (Subgroup.mem_subgroupOf.1 h)
  have : (⟨a, ha⟩ * ⟨b, hb⟩ : Q) ∈ H := hmul.2 ⟨fun h => absurd h haH, fun h => absurd h hbH⟩
  exact Subgroup.mem_subgroupOf.1 this

theorem mul_self_eq_one_of_card_two {X : Type*} [Group X] {D : Subgroup X} (hD : Nat.card ↥D = 2) {d : X}
    (hd : d ∈ D) : d * d = 1 := by
  have h := pow_card_eq_one' (G := ↥D) (x := ⟨d, hd⟩)
  rw [hD] at h
  have := congrArg Subtype.val h
  simpa [pow_two] using this

theorem natCard_comap_eq {G' G : Type} [Group G'] [Group G] {f : G' →* G}
    (hf : Function.Injective f) {H : Subgroup G} (hH : H ≤ f.range) :
    Nat.card ↥(H.comap f) = Nat.card ↥H := by
  rw [← Subgroup.card_map_of_injective (K := H.comap f) hf, Subgroup.map_comap_eq_self hH]

theorem natCard_comap_eq_card_ker_mul {E G : Type*} [Group E] [Group G] (f : E →* G)
    (hf : Function.Surjective f) (P : Subgroup G) [Finite E] :
    Nat.card (P.comap f) = Nat.card f.ker * Nat.card P := by
  let g : P.comap f →* P := (f.comp (P.comap f).subtype).codRestrict P (fun x => x.2)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hf y
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change f x ∈ P
    rw [hx]
    exact y.2
  have hker : g.ker = f.ker.subgroupOf (P.comap f) := by
    ext x
    change ((g x : P) = 1) ↔ f x = 1
    exact Subtype.ext_iff
  have h1 := Subgroup.card_ker_mul_card_of_surjective hg
  rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (P.ker_le_comap f)).toEquiv] at h1
  exact h1.symm

theorem natCard_comap_of_surjective {G H : Type*} [Group G] [Group H] [Finite G] {f : G →* H}
    (hf : Function.Surjective f) (K : Subgroup H) :
    Nat.card (K.comap f) = Nat.card f.ker * Nat.card K := by
  have : Finite H := Finite.of_surjective f hf
  have h1 := Subgroup.card_mul_index (K.comap f)
  have h2 := Subgroup.card_mul_index K
  have h3 := Subgroup.card_ker_mul_card_of_surjective hf
  rw [Subgroup.index_comap_of_surjective K hf] at h1
  have hpos : 0 < K.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  rw [← h3, ← h2] at h1
  rw [← mul_assoc] at h1
  exact Nat.eq_of_mul_eq_mul_right hpos h1

theorem natCard_eq_filter {X : Type*} [Group X] [Fintype X] (F : Subgroup X)
    [DecidablePred (· ∈ F)] : Nat.card F = (Finset.univ.filter (· ∈ F)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem natCard_lt_natCard_of_ne_top {G : Type*} [Group G] [Finite G] {K : Subgroup G} (hK : K ≠ ⊤) :
    Nat.card K < Nat.card G := by
  rw [← Subgroup.card_top (G := G)]
  exact Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hK)

theorem natCard_map_le {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G)
    [Finite K] : Nat.card (K.map f) ≤ Nat.card K :=
  Nat.card_le_card_of_surjective (fun x : K => (⟨f x, x, x.2, rfl⟩ : K.map f))
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

theorem natCard_subgroupOf {G : Type*} [Group G] {X Y : Subgroup G} (h : X ≤ Y) :
    Nat.card (X.subgroupOf Y) = Nat.card X :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv

lemma natCard_sup_dvd {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] :
    Nat.card ↥(H ⊔ K) ∣ Nat.card ↥H * Nat.card ↥K := by
  let M : Subgroup ↥(H ⊔ K) := H.subgroupOf (H ⊔ K)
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
  have hcard : Nat.card ↥(H.subgroupOf (H ⊔ K)) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : H ≤ H ⊔ K)).toEquiv
  have hq : Nat.card (↥(H ⊔ K) ⧸ M) ∣ Nat.card K :=
    Subgroup.card_dvd_of_surjective hφ
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup M, hcard]
  have h := mul_dvd_mul_right hq (Nat.card H)
  rw [mul_comm (Nat.card K) (Nat.card H)] at h
  exact h

theorem natCard_sup_dvd_of_commute_pair {G : Type} [Group G] {A B : Subgroup G}
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    Nat.card ↥(A ⊔ B) ∣ Nat.card ↥A * Nat.card ↥B := by
  let f : (↥A × ↥B) →* G :=
    { toFun := fun p => (p.1 : G) * (p.2 : G)
      map_one' := by simp
      map_mul' := fun p q => by
        have h : (q.1 : G) * (p.2 : G) = (p.2 : G) * (q.1 : G) := hc _ q.1.2 _ p.2.2
        show (p.1 : G) * (q.1 : G) * ((p.2 : G) * (q.2 : G)) =
          (p.1 : G) * (p.2 : G) * ((q.1 : G) * (q.2 : G))
        calc (p.1 : G) * (q.1 : G) * ((p.2 : G) * (q.2 : G))
            = (p.1 : G) * ((q.1 : G) * (p.2 : G)) * (q.2 : G) := by simp only [mul_assoc]
          _ = (p.1 : G) * ((p.2 : G) * (q.1 : G)) * (q.2 : G) := by rw [h]
          _ = (p.1 : G) * (p.2 : G) * ((q.1 : G) * (q.2 : G)) := by simp only [mul_assoc] }
  have hrange : f.range = A ⊔ B := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact mul_mem ((le_sup_left : A ≤ A ⊔ B) p.1.2) ((le_sup_right : B ≤ A ⊔ B) p.2.2)
    · refine sup_le ?_ ?_
      · intro a ha
        exact MonoidHom.mem_range.mpr ⟨(⟨a, ha⟩, 1), by simp [f]⟩
      · intro b hb
        exact MonoidHom.mem_range.mpr ⟨(1, ⟨b, hb⟩), by simp [f]⟩
  have hdvd := Subgroup.card_range_dvd f
  rw [hrange, Nat.card_prod] at hdvd
  exact hdvd

theorem nb_card_sup_dvd {H : Type*} [Group H] {A B : Subgroup H} (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    Nat.card ↥(A ⊔ B) ∣ Nat.card ↥A * Nat.card ↥B := by
  have hr := MonoidHom.noncommCoprod_range A.subtype B.subtype (fun a b => hAB a a.2 b b.2)
  rw [Subgroup.range_subtype, Subgroup.range_subtype] at hr
  rw [← hr, ← Nat.card_prod]
  exact Subgroup.card_range_dvd _

theorem not_dvd_card_comap {X Y : Type*} [Group X] [Group Y] [Finite X] (f : X →* Y)
    {U : Subgroup Y} (hU : ¬ 3 ∣ Nat.card U) (hk : ¬ 3 ∣ Nat.card f.ker) :
    ¬ 3 ∣ Nat.card (U.comap f) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro h3
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 h3
  have hg' : orderOf (g : X) = 3 := by rw [Subgroup.orderOf_coe]; exact hg
  have h1 : orderOf (f g) ∣ 3 := hg' ▸ orderOf_map_dvd f g
  have h2 : orderOf (f g) ∣ Nat.card U := Subgroup.orderOf_dvd_natCard U g.2
  have h3' : orderOf (f g) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp h1 with h | h
    · exact h
    · exact absurd (h ▸ h2) hU
  have hker : (g : X) ∈ f.ker := orderOf_eq_one_iff.mp h3'
  apply hk
  have := Subgroup.orderOf_dvd_natCard f.ker hker
  rwa [hg'] at this

theorem odd_card_restricted_kernel {H : Type*} [Group H] [Finite H] (K Hh : Subgroup H)
    (hodd : Odd (Nat.card K)) : Odd (Nat.card (K.subgroupOf Hh)) := by
  let f : K.subgroupOf Hh →* K :=
    (Hh.subtype.comp (K.subgroupOf Hh).subtype).codRestrict K (fun x => x.2)
  have hf : Function.Injective f := fun x y h => by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : K => (z : H)) h
  exact Odd.of_dvd_nat hodd (Subgroup.card_dvd_of_injective f hf)

open scoped Pointwise commutatorElement in
theorem odd_card_sup_of_odd {G : Type*} [Group G] [Finite G] {N I : Subgroup G}
    (hI : I ≤ Subgroup.normalizer (N : Set G)) (hN : Odd (Nat.card N)) (hIo : Odd (Nat.card I)) :
    Odd (Nat.card ↥(N ⊔ I)) := by
  classical
  set W : Subgroup G := N ⊔ I with hW
  have hNW : N ≤ W := le_sup_left
  have hIW : I ≤ W := le_sup_right
  have hWnorm : W ≤ Subgroup.normalizer (N : Set G) :=
    sup_le Subgroup.le_normalizer hI
  have hnormal : (N.subgroupOf W).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hNW).2
    hWnorm
  let f : I →* W ⧸ N.subgroupOf W :=
    (QuotientGroup.mk' (N.subgroupOf W)).comp (Subgroup.inclusion hIW)
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective y
    have hw : (w : G) ∈ ((N : Set G) * (I : Set G)) := by
      rw [← Subgroup.coe_mul_of_right_le_normalizer_left N I hI]
      exact w.2
    obtain ⟨n, hn, i, hi, hni⟩ := hw
    have hni' : n * i = (w : G) := hni
    refine ⟨⟨i, hi⟩, ?_⟩
    change (QuotientGroup.mk (Subgroup.inclusion hIW ⟨i, hi⟩) : W ⧸ N.subgroupOf W) =
      QuotientGroup.mk w
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have h1 : i⁻¹ * (n * i) ∈ N := by
      have := (Subgroup.mem_normalizer_iff.1 (hI (inv_mem hi)) n).1 hn
      simpa [mul_assoc] using this
    have h2 : (((Subgroup.inclusion hIW ⟨i, hi⟩)⁻¹ * w : W) : G) = i⁻¹ * (n * i) := by
      rw [Subgroup.coe_mul, hni']
      rfl
    rw [h2]
    exact h1
  have hq : Nat.card (W ⧸ N.subgroupOf W) ∣ Nat.card I := Subgroup.card_dvd_of_surjective hfsurj
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf W)
  have hN' : Nat.card (N.subgroupOf W) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNW).toEquiv
  rw [hcard, hN']
  exact (Odd.of_dvd_nat hIo hq).mul hN

theorem odd_preimage {G H : Type*} [Group G] [Finite G] [Group H]
    (quotient : G →* H) (hsurjective : Function.Surjective quotient)
    (hoddKernel : Odd (Nat.card quotient.ker)) (subgroup : Subgroup H)
    (hoddSubgroup : Odd (Nat.card subgroup)) : Odd (Nat.card (subgroup.comap quotient)) := by
  let preimage := subgroup.comap quotient
  let restriction : preimage →* subgroup :=
    (quotient.domRestrict preimage).codRestrict subgroup fun element => element.property
  have hrestriction : Function.Surjective restriction := by
    intro element
    obtain ⟨lift, hlift⟩ := hsurjective element.val
    have hmem : lift ∈ preimage := by
      change quotient lift ∈ subgroup
      rw [hlift]
      exact element.property
    exact ⟨⟨lift, hmem⟩, Subtype.ext hlift⟩
  have hkernel : restriction.ker = quotient.ker.subgroupOf preimage := by
    ext element
    change restriction element = 1 ↔ quotient element.val = 1
    exact ⟨fun hone => congrArg Subtype.val hone, fun hone => Subtype.ext hone⟩
  have hkernelCard : Nat.card restriction.ker = Nat.card quotient.ker := by
    rw [hkernel]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.ker_le_comap quotient subgroup)).toEquiv
  have hcard : Nat.card preimage = Nat.card subgroup * Nat.card quotient.ker := by
    have hcard := restriction.ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr (QuotientGroup.liftEquiv restriction.ker hrestriction rfl).toEquiv,
      hkernelCard] at hcard
    exact hcard
  rw [hcard]
  exact hoddSubgroup.mul hoddKernel

theorem orth_card_eq_ker_mul_range {G G' : Type*} [Group G] [Group G'] (f : G →* G') :
    Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [← Subgroup.card_mul_index f.ker, Subgroup.index_ker]

theorem p0_conj_mem_of_three_index {G : Type*} [Group G] [Finite G] {C P : Subgroup G}
    (hPC : P ≤ C) {e : ℕ} (hPcard : Nat.card P = 3 ^ e)
    (hidx : ¬ 3 ∣ Nat.card C / Nat.card P) {x : G} (hx : x ∈ C)
    (hx3 : ∃ k : ℕ, x ^ 3 ^ k = 1) : ∃ c ∈ C, c * x * c⁻¹ ∈ P := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set P' : Subgroup C := P.subgroupOf C with hP'
  have hP'card : Nat.card P' = Nat.card P :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv
  have hP'p : IsPGroup 3 P' := IsPGroup.of_card (by rw [hP'card, hPcard])
  have hindex : P'.index = Nat.card C / Nat.card P := by
    have h := P'.card_mul_index
    rw [hP'card] at h
    have hpos : 0 < Nat.card P := Nat.card_pos
    rw [← h, Nat.mul_div_cancel_left _ hpos]
  have hnd : ¬ 3 ∣ P'.index := hindex ▸ hidx
  let x' : C := ⟨x, hx⟩
  have hX : IsPGroup 3 (Subgroup.zpowers x') := by
    obtain ⟨k, hk⟩ := hx3
    have hk' : x' ^ 3 ^ k = 1 := Subtype.ext (by simpa [x'] using hk)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hk')
    exact IsPGroup.of_card (by rw [Nat.card_zpowers, hj])
  obtain ⟨Q, hQ⟩ := hX.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq C (hP'p.toSylow hnd) Q
  have h1 : x' ∈ (Q : Subgroup C) := hQ (Subgroup.mem_zpowers x')
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    MulAut.smul_def, MulAut.inv_def, MulAut.conj_symm_apply, IsPGroup.toSylow_coe, hP',
    Subgroup.mem_subgroupOf] at h1
  refine ⟨((g⁻¹ : C) : G), (g⁻¹ : C).2, ?_⟩
  simpa [x'] using h1

theorem pow_two_eq_one_of_card_eq_two {G : Type} [Group G] {W : Subgroup G}
    (h : Nat.card W = 2) {w : G} (hw : w ∈ W) : w ^ 2 = 1 := by
  have h1 := pow_card_eq_one' (G := ↥W) (x := ⟨w, hw⟩)
  rw [h] at h1
  simpa using congrArg (fun z : ↥W => (z : G)) h1

theorem pu_card_sup_mul_card_inf {K : Type} [Group K] (A B : Subgroup K) [A.Normal] :
    Nat.card (A ⊔ B : Subgroup K) * Nat.card (A ⊓ B : Subgroup K) = Nat.card A * Nat.card B := by
  have h1 := Subgroup.relIndex_mul_card (H := A) (K := A ⊔ B)
  rw [Subgroup.relIndex_sup_left, inf_eq_left.mpr le_sup_left] at h1
  have h2 := Subgroup.relIndex_mul_card (H := A) (K := B)
  rw [← h1, ← h2]
  ring

theorem r5d_card_comap {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H)
    (F : Subgroup H) (hF : F ≤ f.range) :
    Nat.card (F.comap f) = Nat.card f.ker * Nat.card F := by
  have h1 := Subgroup.card_mul_index (F.comap f)
  rw [Subgroup.index_comap] at h1
  have h2 := Subgroup.card_ker_mul_card_range f
  have h3 := Subgroup.relIndex_mul_card F f.range
  rw [inf_eq_left.mpr hF] at h3
  have hr : 0 < F.relIndex f.range := by
    rcases Nat.eq_zero_or_pos (F.relIndex f.range) with h | h
    · rw [h, mul_zero] at h1
      exact absurd h1.symm (Nat.card_pos (α := G)).ne'
    · exact h
  apply Nat.eq_of_mul_eq_mul_right hr
  rw [h1, ← h2, ← h3]
  ring

theorem reduce_card_sup {Y : Type*} [Group Y] [Finite Y] {A B : Subgroup Y}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hdisj : A ⊓ B = ⊥) :
    Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  have hcomm' : ∀ (a : A) (b : B), Commute (A.subtype a) (B.subtype b) :=
    fun a b => hcomm a a.2 b b.2
  let φ : A × B →* Y := MonoidHom.noncommCoprod A.subtype B.subtype hcomm'
  have hrange : φ.range = A ⊔ B := by
    change (MonoidHom.noncommCoprod A.subtype B.subtype hcomm').range = A ⊔ B
    rw [MonoidHom.noncommCoprod_range A.subtype B.subtype hcomm', Subgroup.range_subtype,
      Subgroup.range_subtype]
  have hinj : Function.Injective φ := by
    change Function.Injective (MonoidHom.noncommCoprod A.subtype B.subtype hcomm')
    rw [MonoidHom.noncommCoprod_injective A.subtype B.subtype hcomm', Subgroup.range_subtype,
      Subgroup.range_subtype]
    exact ⟨A.subtype_injective, B.subtype_injective, disjoint_iff_inf_le.mpr (le_of_eq hdisj)⟩
  calc Nat.card ↥(A ⊔ B) = Nat.card ↥φ.range := by rw [hrange]
    _ = Nat.card (A × B) := (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
    _ = Nat.card A * Nat.card B := Nat.card_prod _ _

theorem sdwU_card_comap {H H' : Type} [Group H] [Group H'] [Finite H]
    (f : H →* H') (hf : Function.Surjective f) (T : Subgroup H') :
    Nat.card (T.comap f) = Nat.card T * Nat.card f.ker := by
  have h1 : Nat.card (T.comap f) * T.index = Nat.card H := by
    rw [← Subgroup.index_comap_of_surjective (H := T) hf]
    exact Subgroup.card_mul_index _
  have h2 : Nat.card T * T.index = Nat.card H' := Subgroup.card_mul_index T
  have h3 : Nat.card f.ker * Nat.card H' = Nat.card H :=
    Subgroup.card_ker_mul_card_of_surjective (f := f) hf
  have hi : T.index ≠ 0 := by
    intro h0
    have hpos : 0 < Nat.card H := Nat.card_pos
    rw [h0, mul_zero] at h1
    omega
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi)
  rw [h1, ← h3, ← h2]
  ring

theorem sec5c_card_le_two {Y : Type} [Group Y] (K : Subgroup Y) (y : Y)
    (h : ∀ k ∈ K, k = 1 ∨ k = y) : Nat.card ↥K ≤ 2 := by
  have hsub : (K : Set Y) ⊆ {1, y} := fun k hk => by
    rcases h k hk with rfl | rfl <;> simp
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({1, y} : Set Y).ncard ≤ 2 := by
    have := Set.ncard_insert_le (1 : Y) ({y} : Set Y)
    rwa [Set.ncard_singleton] at this
  have h3 : Nat.card ↥K = (K : Set Y).ncard := Nat.card_coe_set_eq (K : Set Y)
  omega

theorem soc_natCard_map {A B : Type} [Group A] [Group B] (f : A →* B) {H : Subgroup A}
    (h : ∀ x ∈ H, f x = 1 → x = 1) : Nat.card ↥(H.map f) = Nat.card ↥H := by
  have hinj : Function.Injective (f.comp H.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    exact Subtype.ext (h x x.2 hx)
  rw [show H.map f = (f.comp H.subtype).range by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]]
  exact Nat.card_congr (MonoidHom.ofInjective hinj).symm.toEquiv

open scoped Pointwise in
theorem stepA_card_sup {G : Type} [Group G] (H K : Subgroup G)
    (hK : K ≤ Subgroup.normalizer (H : Set G)) (hHK : H ⊓ K = ⊥) :
    Nat.card ↥(H ⊔ K) = Nat.card ↥H * Nat.card ↥K := by
  have hset := Subgroup.coe_mul_of_right_le_normalizer_left H K hK
  let f : ↥H × ↥K → ↥(H ⊔ K) := fun p =>
    ⟨(p.1 : G) * (p.2 : G), Subgroup.mul_mem_sup p.1.2 p.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨h1, hh1⟩, ⟨k1, hk1⟩⟩ ⟨⟨h2, hh2⟩, ⟨k2, hk2⟩⟩ hfe
      have e1 : h1 * k1 = h2 * k2 := congrArg Subtype.val hfe
      have e2 : h2⁻¹ * h1 = k2 * k1⁻¹ := by
        calc h2⁻¹ * h1 = h2⁻¹ * (h1 * k1) * k1⁻¹ := by group
          _ = h2⁻¹ * (h2 * k2) * k1⁻¹ := by rw [e1]
          _ = k2 * k1⁻¹ := by group
      have h3 : h2⁻¹ * h1 ∈ H ⊓ K :=
        ⟨H.mul_mem (H.inv_mem hh2) hh1, e2 ▸ K.mul_mem hk2 (K.inv_mem hk1)⟩
      rw [hHK, Subgroup.mem_bot] at h3
      have hh : h2 = h1 := inv_mul_eq_one.mp h3
      subst hh
      have hk : k1 = k2 := mul_left_cancel e1
      subst hk
      rfl
    · rintro ⟨x, hx⟩
      have hx' : x ∈ (H : Set G) * (K : Set G) := by
        rw [← hset]
        exact hx
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx'
      exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

theorem three_le_card_of_ne {G : Type*} [Group G] [Finite G] {H : Subgroup G} {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) : 3 ≤ Nat.card H := by
  classical
  have := Fintype.ofFinite H
  have hcard : ({⟨1, one_mem H⟩, ⟨a, ha⟩, ⟨b, hb⟩} : Finset H).card = 3 := by
    refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · exact fun h => ha1 (congrArg Subtype.val h).symm
    · exact fun h => hb1 (congrArg Subtype.val h).symm
    · exact fun h => hab (congrArg Subtype.val h)
  rw [Nat.card_eq_fintype_card, ← hcard]
  exact Finset.card_le_univ _

theorem two_lt_card_of_three {G : Type*} [Group G] {H : Subgroup G} [Finite ↥H] {a b c : G}
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 < Nat.card ↥H := by
  have hinj : Function.Injective
      (![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] : Fin 3 → ↥H) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff]
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

theorem two_mul_card_le_of_le_of_ne {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (hHK : H ≤ K)
    (hne : H ≠ K) : 2 * Nat.card H ≤ Nat.card K := by
  have h := Subgroup.relIndex_mul_card H K
  rw [inf_eq_left.2 hHK] at h
  have h1 : H.relIndex K ≠ 1 := fun h' => hne (le_antisymm hHK (Subgroup.relIndex_eq_one.1 h'))
  have h0 : H.relIndex K ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact (Nat.card_pos (α := ↥K)).ne' h.symm
  have h2 : 2 ≤ H.relIndex K := by omega
  calc 2 * Nat.card H ≤ H.relIndex K * Nat.card H := Nat.mul_le_mul_right _ h2
    _ = Nat.card K := h

theorem two_mul_card_le_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) :
    2 * Nat.card ↥H ≤ Nat.card ↥K := by
  have h1 := Subgroup.card_lt_of_lt h
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le h.le
  have hk2 : 2 ≤ k := by
    by_contra hk2
    push Not at hk2
    interval_cases k <;> simp at hk <;> omega
  calc 2 * Nat.card ↥H ≤ k * Nat.card ↥H := Nat.mul_le_mul_right _ hk2
    _ = Nat.card ↥K := by rw [hk, mul_comm]

theorem two_mul_card_le_of_not_mem {X : Type*} [Group X] [Finite X] {K N : Subgroup X} (hKN : K ≤ N) {x : X}
    (hx : x ∈ N) (hxK : x ∉ K) : 2 * Nat.card K ≤ Nat.card N := by
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hKN
  have hpos : 0 < Nat.card N := Nat.card_pos
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact hxK ((Subgroup.eq_of_le_of_card_ge hKN (by omega)) ▸ hx)
  calc 2 * Nat.card K ≤ m * Nat.card K := Nat.mul_le_mul_right _ (by omega)
    _ = Nat.card N := by rw [hm, mul_comm]

theorem u42_card_eq_ker_mul_range {G H : Type} [Group G] [Group H] [Finite G] (φ : G →* H) :
    Nat.card G = Nat.card φ.ker * Nat.card φ.range := by
  rw [← φ.ker.card_mul_index, Subgroup.index_ker]

theorem uc22p22j_card_sup_dvd {G : Type*} [Group G] {A B : Subgroup G}
    (hB : B ≤ Subgroup.normalizer (A : Set G)) :
    Nat.card ↥(A ⊔ B) ∣ Nat.card A * Nat.card B := by
  have hA : A ≤ A ⊔ B := le_sup_left
  have hn : (A.subgroupOf (A ⊔ B)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hA).mpr (sup_le Subgroup.le_normalizer hB)
  let ψ : ↥B →* ↥(A ⊔ B) ⧸ A.subgroupOf (A ⊔ B) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
  have hψ : Function.Surjective ψ := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    have hx : (x : G) ∈ ((B ⊔ A : Subgroup G) : Set G) := by
      rw [sup_comm]
      exact x.2
    rw [Subgroup.coe_mul_of_left_le_normalizer_right B A hB] at hx
    obtain ⟨b, hb, a, ha, hba⟩ := hx
    refine ⟨⟨b, hb⟩, ?_⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have h : (((Subgroup.inclusion le_sup_right ⟨b, hb⟩)⁻¹ * x : ↥(A ⊔ B)) : G) = a := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← hba]
      simp
    rw [h]
    exact ha
  have h1 : Nat.card ↥(A.subgroupOf (A ⊔ B)) = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf (A ⊔ B)), h1,
    mul_comm (Nat.card A)]
  exact mul_dvd_mul_right (Subgroup.card_dvd_of_surjective hψ) _

theorem y6_card_map_mul_card_ker {Γ : Type} [Group Γ] {V C K : Subgroup Γ} {Q : Type*}
    [Group Q] (hCV : C ≤ V) (hKC : K ≤ C) (ψ : ↥V →* Q) (hker : ψ.ker = K.subgroupOf V) :
    Nat.card ↥((C.subgroupOf V).map ψ) * Nat.card ↥K = Nat.card ↥C := by
  have hrange : (ψ.domRestrict (C.subgroupOf V)).range = (C.subgroupOf V).map ψ :=
    MonoidHom.domRestrict_range (C.subgroupOf V) ψ
  have hkerf : (ψ.domRestrict (C.subgroupOf V)).ker = ψ.ker.subgroupOf (C.subgroupOf V) := rfl
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (ψ.domRestrict (C.subgroupOf V)).ker
  have h2 : Nat.card (↥(C.subgroupOf V) ⧸ (ψ.domRestrict (C.subgroupOf V)).ker) =
      Nat.card ↥(ψ.domRestrict (C.subgroupOf V)).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (ψ.domRestrict (C.subgroupOf V))).toEquiv
  have h3 : Nat.card ↥(ψ.domRestrict (C.subgroupOf V)).ker = Nat.card ↥K := by
    have hle : K.subgroupOf V ≤ C.subgroupOf V := fun x hx => hKC hx
    rw [hkerf, hker]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hKC.trans hCV)).toEquiv)
  have h4 : Nat.card ↥(C.subgroupOf V) = Nat.card ↥C :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCV).toEquiv
  rw [← hrange, ← h3, ← h2, ← h4]
  exact h1.symm

section

open Equiv
variable {W : Type} [CommGroup W]

theorem s16h_e3_card_sup_of_inf_eq_bot [Finite W] {A B : Subgroup W} (h : A ⊓ B = ⊥) :
    Nat.card ↥(A ⊔ B) = Nat.card ↥A * Nat.card ↥B := by
  let φ : ↥A × ↥B →* W :=
    (A.subtype.comp (MonoidHom.fst _ _)) * (B.subtype.comp (MonoidHom.snd _ _))
  have hφ : ∀ x : ↥A × ↥B, φ x = (x.1 : W) * (x.2 : W) := fun x => rfl
  have hker : φ.ker = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hx' : (x.1 : W) * (x.2 : W) = 1 := by rw [← hφ]; exact hx
    have hb : (x.1 : W) ∈ B := by
      have : (x.1 : W) = (x.2 : W)⁻¹ := eq_inv_of_mul_eq_one_left hx'
      rw [this]; exact B.inv_mem x.2.2
    have h1 : (x.1 : W) = 1 := by
      have : (x.1 : W) ∈ A ⊓ B := ⟨x.1.2, hb⟩
      rw [h] at this
      exact this
    have h2 : (x.2 : W) = 1 := by
      rw [h1, one_mul] at hx'
      exact hx'
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hrange : φ.range = A ⊔ B := by
    ext x
    rw [Subgroup.mem_sup]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨a, a.2, b, b.2, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have hc := Subgroup.card_ker_mul_card_range φ
  rw [hker, hrange, Subgroup.card_bot, one_mul, Nat.card_prod] at hc
  exact hc

end

section

open Equiv Equiv.Perm
variable {V : Type*} [CommGroup V] [Finite V]

omit [Finite V] in
theorem exists_eq_of_card_two {H : Subgroup V} (h : Nat.card H = 2) :
    ∃ e ∈ H, e ≠ 1 ∧ ∀ x ∈ H, x = 1 ∨ x = e := by
  obtain ⟨y, hy, huniq⟩ := (Nat.card_eq_two_iff' (1 : H)).mp h
  refine ⟨y, y.2, fun h1 => hy (Subtype.ext h1), fun x hx => ?_⟩
  by_cases hx1 : (⟨x, hx⟩ : H) = 1
  · exact Or.inl (congrArg Subtype.val hx1)
  · exact Or.inr (congrArg Subtype.val (huniq _ hx1))

end

section

open Equiv Subgroup
variable {K : Type} [Group K] [Finite K]

end

section

open Matrix
variable {G : Type*} [Group G]

end

section

open Subgroup
variable {A : Type} [Group A]

theorem eq_of_mem_card_le_two {E : Subgroup A} [Finite E] (hE : Nat.card E ≤ 2) {a b : A}
    (ha : a ∈ E) (hb : b ∈ E) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  have hne : E ≠ ⊥ := fun h => ha1 (by rw [h] at ha; exact (mem_bot.mp ha))
  have h2 : Nat.card E = 2 := by
    have := (Subgroup.one_lt_card_iff_ne_bot E).mpr hne
    omega
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : E)).mp h2
  have h1 := hy ⟨a, ha⟩ (fun h => ha1 (congrArg Subtype.val h))
  have h1' := hy ⟨b, hb⟩ (fun h => hb1 (congrArg Subtype.val h))
  exact congrArg Subtype.val (h1.trans h1'.symm)

end

section

open Subgroup
variable {D : Type*} {E : Type*} [Group D] [Group E] (e : D ≃* E)

theorem card_map_mulEquiv (H : Subgroup D) : Nat.card (H.map e.toMonoidHom) = Nat.card H :=
  card_map_of_injective e.injective

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem card_le_two_mul_inf [Finite G] {K H₀ : Subgroup G}
    (hprod : ∀ a ∈ K, ∀ b ∈ K, a ∉ H₀ → b ∉ H₀ → a * b ∈ H₀) :
    Nat.card K ≤ 2 * Nat.card ↥(K ⊓ H₀) := by
  have hdvd : (K ⊓ H₀).relIndex K ∣ 2 := by
    rw [relIndex_dvd_two_iff]
    by_cases hK : K ≤ H₀
    · refine ⟨1, K.one_mem, fun b hb => Or.inr ⟨hb, hK hb⟩⟩
    · rw [IsMemLE.le_iff_mem_imp_mem] at hK
      push Not at hK
      obtain ⟨a, haK, haH⟩ := hK
      refine ⟨a, haK, fun b hb => ?_⟩
      by_cases hbH : b ∈ H₀
      · exact Or.inr ⟨hb, hbH⟩
      · exact Or.inl ⟨K.mul_mem hb haK, hprod b hb a haK hbH haH⟩
  have h2 : (K ⊓ H₀).relIndex K ≤ 2 := Nat.le_of_dvd Nat.two_pos hdvd
  have := relIndex_mul_card (K ⊓ H₀) K
  rw [inf_eq_left.2 (inf_le_left : K ⊓ H₀ ≤ K)] at this
  calc Nat.card K = (K ⊓ H₀).relIndex K * Nat.card ↥(K ⊓ H₀) := this.symm
    _ ≤ 2 * Nat.card ↥(K ⊓ H₀) := Nat.mul_le_mul_right _ h2

theorem exists_max_card [Finite G] (P : Subgroup G → Prop) (hP : P ⊥) :
    ∃ A : Subgroup G, P A ∧ ∀ B : Subgroup G, P B → Nat.card B ≤ Nat.card A := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Fintype (Subgroup G) := Fintype.ofFinite _
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P)
    (fun A : Subgroup G => Nat.card A) ⟨⊥, by simp [hP]⟩
  exact ⟨A, (Finset.mem_filter.mp hA).2, fun B hB => hmax B (by simp [hB])⟩

theorem mul_inv_mem_of_card_eq_two_mul [Finite G] {U W : Subgroup G} (hUW : U ≤ W)
    (hcard : Nat.card W = 2 * Nat.card U) {a b : G} (ha : a ∈ W) (hb : b ∈ W) (haU : a ∉ U)
    (hbU : b ∉ U) : a * b⁻¹ ∈ U := by
  have hidx : (U.subgroupOf W).index = 2 := by
    have h := (U.subgroupOf W).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe hUW).toEquiv, hcard] at h
    have hpos : 0 < Nat.card U := Nat.card_pos
    nlinarith
  have ha' : (⟨a, ha⟩ : W) ∉ U.subgroupOf W := fun h => haU (mem_subgroupOf.1 h)
  have hb' : (⟨b, hb⟩ : W) ∉ U.subgroupOf W := fun h => hbU (mem_subgroupOf.1 h)
  have h := (Subgroup.mul_mem_iff_of_index_two hidx (a := ⟨a, ha⟩) (b := (⟨b, hb⟩ : W)⁻¹)).2
    (by simp [ha', hb'])
  exact mem_subgroupOf.1 h

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem card_finset_le_card {K : Subgroup G} {s : Finset G} (h : ∀ p ∈ s, p ∈ K) :
    s.card ≤ Nat.card K := by
  have hinj : Function.Injective (fun p : ↥s => (⟨p.1, h p.1 p.2⟩ : K)) := fun a b hab =>
    Subtype.ext (Subtype.mk.inj hab)
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at this

end

section

open Subgroup
variable {G : Type*} [Group G] {H : Subgroup G} {A : Subgroup G}

end

section

open Subgroup
variable {G : Type} [Group G]

theorem exists_two_ne {V : Subgroup G} (hV4 : Nat.card V = 4) :
    ∃ a ∈ V, a ≠ 1 ∧ ∃ b ∈ V, b ≠ 1 ∧ b ≠ a := by
  have key : ∀ (c : G), ∃ x ∈ V, x ≠ 1 ∧ x ≠ c := by
    intro c
    by_contra hcon
    push Not at hcon
    have hsub : (V : Set G) ⊆ {1, c} := fun x hx => by
      by_cases h1 : x = 1
      · exact Or.inl h1
      · exact Or.inr (hcon x hx h1)
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : ({1, c} : Set G).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by simp [Set.ncard_singleton])
    have h3 : Nat.card V = (V : Set G).ncard := (Nat.card_coe_set_eq _)
    omega
  obtain ⟨a, ha, ha1, -⟩ := key 1
  obtain ⟨b, hb, hb1, hba⟩ := key a
  exact ⟨a, ha, ha1, b, hb, hb1, hba⟩

theorem odd_card_sup_of_le_normalizer [Finite G] {H N : Subgroup G}
    (hHN : H ≤ normalizer (N : Set G)) (hH : Odd (Nat.card H)) (hN : Odd (Nat.card N)) :
    Odd (Nat.card (H ⊔ N : Subgroup G)) := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hHN
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hHN
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient H N hHN
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (H ⊔ N)),
    ← Nat.card_congr e.toEquiv,
    Nat.card_congr (subgroupOfEquivOfLe (le_sup_right : N ≤ H ⊔ N)).toEquiv]
  exact (Odd.of_dvd_nat hH (Subgroup.card_quotient_dvd_card _)).mul hN

theorem skel_exists_sq_ne {T : Subgroup G} (hT : IsCyclic ↥T) (hcard : 3 ≤ Nat.card ↥T) :
    ∃ y ∈ T, y * y ≠ 1 := by
  obtain ⟨g, hg⟩ := hT.exists_generator
  refine ⟨g, g.2, fun h => ?_⟩
  have hcardeq : orderOf g = Nat.card ↥T := orderOf_eq_card_of_forall_mem_zpowers hg
  have hg2 : g ^ 2 = 1 := by
    rw [pow_two]
    exact Subtype.ext h
  have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hg2)
  omega

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_map_conj_inv (A : Subgroup G) (g : G) :
    Nat.card ↥(A.map (MulAut.conj g⁻¹).toMonoidHom) = Nat.card A :=
  Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective

omit [Finite G] in
theorem card_sup_dvd_mul_of_le_normalizer (N I : Subgroup G)
    (hI : I ≤ normalizer (N : Set G)) :
    Nat.card ↥(N ⊔ I) ∣ Nat.card ↥N * Nat.card ↥I := by
  set M := N ⊔ I with hM
  have hNM : N ≤ M := le_sup_left
  have hIM : I ≤ M := le_sup_right
  have hMn : M ≤ normalizer (N : Set G) := sup_le Subgroup.le_normalizer hI
  have hnorm : (N.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNM).mpr hMn
  have htop : N.subgroupOf M ⊔ I.subgroupOf M = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hNM hIM, hM, Subgroup.subgroupOf_self]
  have h1 : (N.subgroupOf M).index = (N.subgroupOf M).relIndex (I.subgroupOf M) := by
    have := Subgroup.relIndex_sup_right (H := I.subgroupOf M) (K := N.subgroupOf M)
    rw [sup_comm, htop, Subgroup.relIndex_top_right] at this
    exact this
  have h2 : (N.subgroupOf M).relIndex (I.subgroupOf M) ∣ Nat.card ↥(I.subgroupOf M) :=
    Subgroup.index_dvd_card _
  have h3 : Nat.card ↥(N.subgroupOf M) * (N.subgroupOf M).index = Nat.card ↥M :=
    Subgroup.card_mul_index _
  have hcN : Nat.card ↥(N.subgroupOf M) = Nat.card ↥N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNM).toEquiv
  have hcI : Nat.card ↥(I.subgroupOf M) = Nat.card ↥I :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hIM).toEquiv
  rw [← h3, hcN, h1]
  rw [hcI] at h2
  exact Nat.mul_dvd_mul_left _ h2

omit [Finite G] in
theorem ch214_eq_one_of_sq {B : Subgroup G} (hB : Odd (Nat.card B)) {b : G} (hb : b ∈ B)
    (h : b ^ 2 = 1) : b = 1 := by
  have h2 : b ^ Nat.card B = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨b, hb⟩ : B)))
  have h3 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one h2)
  rw [(Nat.coprime_two_left.2 hB).gcd_eq_one] at h3
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)

theorem exists_mem_ne_one_ne_of_four_le_card {T' : Subgroup G} (hT : 4 ≤ Nat.card T') (y : G) :
    ∃ s ∈ T', s ≠ 1 ∧ s ≠ y := by
  by_contra h
  push Not at h
  have hsub : (T' : Set G) ⊆ {1, y} := by
    intro s hs
    by_cases h1 : s = 1
    · exact Or.inl h1
    · exact Or.inr (h s hs h1)
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({1, y} : Set G).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  have h3 : Nat.card T' = (T' : Set G).ncard := Nat.card_coe_set_eq _
  omega

theorem exists_mem_of_inj_mod {B D I : Subgroup G} (hIB : I ≤ B) (hID : I ≤ D) (f : G → G)
    (hf : ∀ d ∈ D, f d ∈ B) (hmul : ∀ d ∈ D, ∀ e ∈ D, (f d)⁻¹ * f (d * e) * (f e)⁻¹ ∈ I)
    (hfI : ∀ i ∈ I, f i ∈ I) (hker : ∀ d ∈ D, f d ∈ I → d ∈ I)
    (hcard : Nat.card B ≤ Nat.card D) : ∀ b ∈ B, ∃ d ∈ D, (f d)⁻¹ * b ∈ I := by
  have hrel : ∀ d ∈ D, ∀ e ∈ D, (f d)⁻¹ * f (d * e) ∈ I ↔ e ∈ I := by
    intro d hd e he
    have h1 := hmul d hd e he
    constructor
    · intro h2
      apply hker e he
      have : f e = ((f d)⁻¹ * f (d * e) * (f e)⁻¹)⁻¹ * ((f d)⁻¹ * f (d * e)) := by group
      rw [this]
      exact mul_mem (inv_mem h1) h2
    · intro h2
      have : (f d)⁻¹ * f (d * e) = ((f d)⁻¹ * f (d * e) * (f e)⁻¹) * f e := by group
      rw [this]
      exact mul_mem h1 (hfI e h2)
  have hrel' : ∀ d d' : ↥D, (f d)⁻¹ * f d' ∈ I ↔ (d : G)⁻¹ * d' ∈ I := by
    intro d d'
    have := hrel d d.2 ((d : G)⁻¹ * d') (mul_mem (inv_mem d.2) d'.2)
    rwa [mul_inv_cancel_left] at this
  let Φ : ↥D ⧸ I.subgroupOf D → ↥B ⧸ I.subgroupOf B :=
    Quotient.map' (fun d : ↥D => (⟨f d, hf d d.2⟩ : ↥B)) (fun d d' hdd' => by
      rw [QuotientGroup.leftRel_apply, mem_subgroupOf] at hdd' ⊢
      simpa using (hrel' d d').2 (by simpa using hdd'))
  have hΦ : ∀ d : ↥D, Φ (d : ↥D ⧸ I.subgroupOf D) = ((⟨f d, hf d d.2⟩ : ↥B) : _) := fun _ => rfl
  have hinj : Function.Injective Φ := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with | H d => ?_
    induction y using QuotientGroup.induction_on with | H d' => ?_
    rw [hΦ, hΦ, QuotientGroup.eq, mem_subgroupOf] at hxy
    rw [QuotientGroup.eq, mem_subgroupOf]
    simpa using (hrel' d d').1 (by simpa using hxy)
  have hcD : Nat.card D = Nat.card (↥D ⧸ I.subgroupOf D) * Nat.card I := by
    rw [card_eq_card_quotient_mul_card_subgroup (I.subgroupOf D),
      Nat.card_congr (subgroupOfEquivOfLe hID).toEquiv]
  have hcB : Nat.card B = Nat.card (↥B ⧸ I.subgroupOf B) * Nat.card I := by
    rw [card_eq_card_quotient_mul_card_subgroup (I.subgroupOf B),
      Nat.card_congr (subgroupOfEquivOfLe hIB).toEquiv]
  have hI0 : 0 < Nat.card I := Nat.card_pos
  have hge : Nat.card (↥B ⧸ I.subgroupOf B) ≤ Nat.card (↥D ⧸ I.subgroupOf D) := by
    rw [hcB, hcD] at hcard
    exact Nat.le_of_mul_le_mul_right hcard hI0
  have hbij := hinj.bijective_of_nat_card_le hge
  intro b hb
  obtain ⟨x, hx⟩ := hbij.2 ((⟨b, hb⟩ : ↥B) : ↥B ⧸ I.subgroupOf B)
  induction x using QuotientGroup.induction_on with | H d => ?_
  refine ⟨d, d.2, ?_⟩
  rw [hΦ, QuotientGroup.eq, mem_subgroupOf] at hx
  simpa using hx

omit [Finite G] in
theorem odd_card_sup {A B : Subgroup G} (hBA : B ≤ normalizer (A : Set G))
    (hA : Odd (Nat.card A)) (hB : Odd (Nat.card B)) : Odd (Nat.card (A ⊔ B : Subgroup G)) := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hBA
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hBA
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient B A hBA
  rw [sup_comm, Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf (B ⊔ A)),
    ← Nat.card_congr e.toEquiv,
    Nat.card_congr (subgroupOfEquivOfLe (le_sup_right : A ≤ B ⊔ A)).toEquiv]
  exact (Odd.of_dvd_nat hB (Subgroup.card_quotient_dvd_card _)).mul hA

theorem three_le_card_of_distinct {H : Subgroup G} {a b c : G} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ Nat.card H := by
  have h1 : ({a, b, c} : Set G) ⊆ H := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc] at h2
  have h3 : Nat.card H = (H : Set G).ncard := Nat.card_coe_set_eq _
  omega

omit [Finite G] in
theorem uc22p22w_card_subgroupOf (H K : Subgroup G) :
    Nat.card ↥(H.subgroupOf K) = Nat.card ↥(K ⊓ H) := by
  rw [inf_comm, ← Subgroup.subgroupOf_map_subtype H K]
  exact (Subgroup.card_subtype K _).symm

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {Q : Subgroup G} {𝒬 : Subgroup G}

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
theorem coprime_card_map_subgroupOf {Y : Type*} [Group Y] {N W : Subgroup G} (hWN : W ≤ N)
    (hW : Nat.Coprime p (Nat.card W)) (f : N →* Y) :
    Nat.Coprime p (Nat.card ((W.subgroupOf N).map f)) :=
  Nat.Coprime.coprime_dvd_right ((card_map_dvd _ f).trans
    (dvd_of_eq (Nat.card_congr (subgroupOfEquivOfLe hWN).toEquiv))) hW

omit [Finite G] in
theorem pow_eq_one_of_card {Z : Subgroup G} (hZ : Nat.card Z = p) {z : G} (hz : z ∈ Z) :
    z ^ p = 1 := by
  have h := Subgroup.orderOf_dvd_natCard Z hz
  rw [hZ] at h
  exact orderOf_dvd_iff_pow_eq_one.mp h

end

section

open Subgroup
variable {G : Type} [Group G] {R : Subgroup G}

theorem exists_ne_of_card_four [Finite G] {R : Subgroup G} (hR : Nat.card R = 4) (r : G) :
    ∃ s ∈ R, s ≠ 1 ∧ s ≠ r := by
  classical
  by_contra h
  push Not at h
  have hsub : (R : Set G) ⊆ ({1, r} : Finset G) := fun x hx => by
    by_cases hx1 : x = 1
    · simp [hx1]
    · simp [h x hx hx1]
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hR] at hle
  have := Finset.card_le_two (a := (1 : G)) (b := r)
  omega

end

section

open Subgroup
variable {H : Type*} [Group H]

end

section

open Subgroup
variable {J : Type} {J' : Type} [Group J] [Group J'] (φ : J ≃* J')

theorem card_comap_equiv (K : Subgroup J') : Nat.card (K.comap φ.toMonoidHom) = Nat.card K := by
  rw [comap_equiv_eq_map_symm', card_map_of_injective φ.symm.injective]

end

section

open Subgroup
variable {K : Type} [Group K] [Finite K]

end

section

open Subgroup
variable {M : Type*} [Group M] [Finite M]

omit [Finite M] in
theorem card_sup_of_inf_bot' {N A : Subgroup M} [N.Normal] (h : A ⊓ N = ⊥) :
    Nat.card ↥(A ⊔ N) = Nat.card A * Nat.card N := by
  have hdisj : Disjoint N A := by
    rw [disjoint_iff, inf_comm]
    exact h
  have h1 : N.relIndex (N ⊔ A) = N.relIndex A := relIndex_sup_left A N
  have h2 : N.relIndex A = Nat.card A := by
    rw [relIndex, Subgroup.subgroupOf_eq_bot.mpr hdisj, Subgroup.index_bot]
  have h3 : Nat.card N * N.relIndex (N ⊔ A) = Nat.card ↥(N ⊔ A) := by
    have := card_mul_index (N.subgroupOf (N ⊔ A))
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv] at this
    exact this
  rw [sup_comm, ← h3, h1, h2, mul_comm]

end

section

open Subgroup
variable {P : Type*} {G : Type*} [Group P] [Group G] {H : Subgroup P} {K : Subgroup G}

theorem card_map_comap (f : ↥H ≃* ↥K) {Y : Subgroup G} (hYK : Y ≤ K) :
    Nat.card (((Y.subgroupOf K).comap f.toMonoidHom).map H.subtype) = Nat.card Y := by
  rw [card_map_of_injective H.subtype_injective, comap_equiv_eq_map_symm',
    card_map_of_injective f.symm.injective]
  exact Nat.card_congr (subgroupOfEquivOfLe hYK).toEquiv

end

section

open Subgroup
variable {X : Type} [Group X]

theorem mem_of_mem_sup_odd_of_pow [Finite X] {U Y₀ : Subgroup X}
    (hYU : Y₀ ≤ normalizer (U : Set X)) (hodd : Odd (Nat.card Y₀)) {y : X} (hy : y ∈ U ⊔ Y₀)
    {k : ℕ} (hk : y ^ (2 ^ k) = 1) : y ∈ U := by
  classical
  set G : Subgroup X := U ⊔ Y₀ with hGdef
  have hGN : G ≤ normalizer (U : Set X) := sup_le le_normalizer hYU
  have : (U.subgroupOf G).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hGN
  set N := U.subgroupOf G with hNdef
  have hy' : y ∈ ((Y₀ ⊔ U : Subgroup X) : Set X) := by rw [sup_comm]; exact hy
  rw [coe_mul_of_left_le_normalizer_right Y₀ U hYU] at hy'
  obtain ⟨y₀, hy₀, u, hu, hyu⟩ := hy'
  have hy₀G : y₀ ∈ G := mem_sup_right hy₀
  have huG : u ∈ G := mem_sup_left hu
  set π : ↥G →* ↥G ⧸ N := QuotientGroup.mk' N with hπdef
  have hyG : (⟨y, hy⟩ : ↥G) = ⟨y₀, hy₀G⟩ * ⟨u, huG⟩ := Subtype.ext hyu.symm
  have hu1 : π ⟨u, huG⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr (by rw [mem_subgroupOf]; exact hu)
  have himg : π ⟨y, hy⟩ = π ⟨y₀, hy₀G⟩ := by rw [hyG, map_mul, hu1, mul_one]
  have h1 : orderOf (π ⟨y, hy⟩) ∣ 2 ^ k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow]
    have : (⟨y, hy⟩ : ↥G) ^ (2 ^ k) = 1 := Subtype.ext (by simpa using hk)
    rw [this, map_one]
  have h2 : orderOf (π ⟨y, hy⟩) ∣ Nat.card Y₀ := by
    rw [himg]
    refine (orderOf_map_dvd π _).trans ?_
    rw [Subgroup.orderOf_mk]
    have := orderOf_dvd_natCard (⟨y₀, hy₀⟩ : ↥Y₀)
    rwa [Subgroup.orderOf_mk] at this
  have h3 : orderOf (π ⟨y, hy⟩) = 1 := by
    have hcop : Nat.Coprime (2 ^ k) (Nat.card Y₀) :=
      Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)
    exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hcop) h2
  rw [orderOf_eq_one_iff, hπdef, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    mem_subgroupOf] at h3
  exact h3

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

theorem card_ge_of_lt {A B : Subgroup X} (h : A < B) : 2 * Nat.card A ≤ Nat.card B := by
  have hd : Nat.card A ∣ Nat.card B := Subgroup.card_dvd_of_le h.le
  obtain ⟨c, hc⟩ := hd
  have hlt : Nat.card A < Nat.card B := Subgroup.card_lt_of_lt h
  have hpos : 0 < Nat.card A := Nat.card_pos
  rcases c with _ | _ | c
  · simp at hc; omega
  · simp at hc; omega
  · rw [hc]; nlinarith

omit [Finite X] in
theorem uc22pws_pow_card {H : Subgroup X} {x : X} (hx : x ∈ H) : x ^ Nat.card H = 1 :=
  congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : H)))

end

section

open Subgroup
variable {Y : Type*} [Group Y] [Finite Y]

theorem eq_of_mem_of_card_le_two {U : Subgroup Y} (hU : Nat.card U ≤ 2) {a b : Y} (ha : a ∈ U)
    (hb : b ∈ U) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  have hcard : Nat.card U = 2 := by
    have h1 : 1 < Nat.card U := by
      rw [Finite.one_lt_card_iff_nontrivial]
      exact ⟨⟨⟨a, ha⟩, 1, fun h => ha1 (congrArg Subtype.val h)⟩⟩
    omega
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : U)).1 hcard
  have e1 : (⟨a, ha⟩ : U) = y := huniq _ (fun h => ha1 (congrArg Subtype.val h))
  have e2 : (⟨b, hb⟩ : U) = y := huniq _ (fun h => hb1 (congrArg Subtype.val h))
  exact congrArg Subtype.val (e1.trans e2.symm)

end

section

open Subgroup
variable {n : Nat}

theorem card_ge_of_nodup {K : Subgroup (Equiv.Perm (Fin n))} {L : List (Equiv.Perm (Fin n))}
    (hL : L.Nodup) (hK : ∀ x ∈ L, x ∈ K) : L.length ≤ Nat.card K := by
  classical
  have : L.length = (L.toFinset : Set (Equiv.Perm (Fin n))).ncard := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hL]
  rw [this, show Nat.card K = (K : Set (Equiv.Perm (Fin n))).ncard from Nat.card_coe_set_eq _]
  exact Set.ncard_le_ncard (fun x hx => hK x (List.mem_toFinset.mp hx)) (Set.toFinite _)

end

section

open Subgroup
variable {Γ : Type*} [Group Γ] [Finite Γ]

theorem gmr_card_le_two_mul_inf {D H : Subgroup Γ}
    (h : ∀ a ∈ D, ∀ b ∈ D, a ∉ H → b ∉ H → a * b⁻¹ ∈ H) :
    Nat.card D ≤ 2 * Nat.card ↥(D ⊓ H) := by
  by_cases hDH : D ≤ H
  · rw [inf_eq_left.2 hDH]
    omega
  · obtain ⟨d₀, hd₀D, hd₀H⟩ := not_le_iff_exists_mem_notMem.1 hDH
    let ψ : ↥(D ⊓ H) ⊕ ↥(D ⊓ H) → D :=
      Sum.elim (fun s => ⟨s, (mem_inf.1 s.2).1⟩)
        (fun s => ⟨(s : Γ) * d₀, mul_mem (mem_inf.1 s.2).1 hd₀D⟩)
    have hψ : Function.Surjective ψ := by
      rintro ⟨d, hd⟩
      by_cases hdH : d ∈ H
      · exact ⟨Sum.inl ⟨d, mem_inf.2 ⟨hd, hdH⟩⟩, rfl⟩
      · exact ⟨Sum.inr ⟨d * d₀⁻¹, mem_inf.2 ⟨mul_mem hd (inv_mem hd₀D), h d hd d₀ hd₀D hdH hd₀H⟩⟩,
          Subtype.ext (inv_mul_cancel_right d d₀)⟩
    calc Nat.card D ≤ Nat.card (↥(D ⊓ H) ⊕ ↥(D ⊓ H)) := Nat.card_le_card_of_surjective ψ hψ
      _ = 2 * Nat.card ↥(D ⊓ H) := by rw [Nat.card_sum]; ring

end

section

open Subgroup Equiv
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
theorem card_eq_six_of_mulEquiv {T : Subgroup Q} (e : T ≃* Perm (Fin 3)) : Nat.card T = 6 := by
  rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
  rfl

end

section

open scoped BigOperators
variable {W : Type} [CommGroup W]

theorem card_mul_le_card_mul_inf [Finite W] (X C : Subgroup W) :
    Nat.card ↥X * Nat.card ↥C ≤ Nat.card W * Nat.card ↥(C ⊓ X) := by
  have h1 := Subgroup.relIndex_mul_card C X
  have h2 := Subgroup.relIndex_dvd_index_of_normal C X
  have h3 := Subgroup.card_mul_index C
  have h4 : C.relIndex X ≤ C.index := Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) h2
  calc Nat.card ↥X * Nat.card ↥C = C.relIndex X * Nat.card ↥(C ⊓ X) * Nat.card ↥C := by rw [h1]
    _ ≤ C.index * Nat.card ↥(C ⊓ X) * Nat.card ↥C := by gcongr
    _ = Nat.card W * Nat.card ↥(C ⊓ X) := by rw [← h3]; ring

end

section

open scoped Classical
variable {G : Type*} [Group G] [Fintype G]

end

section

open scoped IsMulCommutative
open Subgroup
variable {G : Type} [Group G]

theorem card_le_four_of_lt [Finite G] {I Y : Subgroup G} (hI : Nat.card ↥I = 8) (hYI : Y ≤ I)
    (hne : Y ≠ I) : Nat.card ↥Y ≤ 4 := by
  have h1 : Nat.card ↥Y ∣ Nat.card ↥I := Subgroup.card_dvd_of_le hYI
  rw [hI] at h1
  have h2 : Nat.card ↥Y ≠ 8 := fun h => hne (Subgroup.eq_of_le_of_card_ge hYI (by rw [h, hI]))
  have h3 : Nat.card ↥Y ≤ 8 := Nat.le_of_dvd (by norm_num) h1
  interval_cases (Nat.card ↥Y) <;> simp_all

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G]

theorem card_ge_three [Finite G] {K : Subgroup G} {x y : G} (hx : x ∈ K) (hy : y ∈ K) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (hxy : x ≠ y) : 3 ≤ Nat.card K := by
  have hsub : ({1, x, y} : Set G) ⊆ (K : Set G) := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact K.one_mem
    · exact hx
    · exact hy
  have h3 : ({1, x, y} : Set G).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨1, x, y, hx1.symm, hy1.symm, hxy, rfl⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [h3] at this
  rw [← Nat.card_coe_set_eq] at this
  exact this

theorem card_inf_Zq_eq (H K : Subgroup G) : Nat.card (K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
  rw [← Subgroup.card_map_of_injective H.subtype_injective, Subgroup.subgroupOf_map_subtype,
    inf_comm]

theorem eq_of_card_le_two [Finite G] {K : Subgroup G} (hK : Nat.card K ≤ 2) {a b : G}
    (ha : a ∈ K) (hb : b ∈ K) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  by_contra hab
  let f : Fin 3 → K := ![⟨1, K.one_mem⟩, ⟨a, ha⟩, ⟨b, hb⟩]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Subtype.ext_iff, eq_comm]
  have h3 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at h3
  omega

end

section

open scoped IsMulCommutative Pointwise commutatorElement
variable {G : Type*} [Group G]

end

section

open scoped Matrix
open Subgroup
variable {G : Type*} [Group G]

theorem card_mul_set (A : Subgroup G) (t : G) :
    Nat.card {x : G | ∃ a ∈ A, x = t * a} = Nat.card A :=
  (Nat.card_congr (Equiv.ofBijective (fun a : A => (⟨t * a, a, a.2, rfl⟩ :
    {x : G | ∃ a ∈ A, x = t * a})) ⟨fun _ _ h => Subtype.ext (mul_left_cancel
      (congrArg Subtype.val h)), fun ⟨_, a, ha, hx⟩ => ⟨⟨a, ha⟩, Subtype.ext hx.symm⟩⟩)).symm

end

section

open scoped Matrix
variable {G : Type} [Group G] [Finite G]

theorem deqi_E_mem_of_card_le_two {I : Subgroup G} (hI : Nat.card I ≤ 2) {u x : G}
    (hu : u ∈ I) (hu1 : u ≠ 1) (hx : x ∈ I) : x = 1 ∨ x = u := by
  have hsub : ({1, u} : Set G) ⊆ (I : Set G) := by
    intro y hy
    rcases hy with rfl | rfl
    · exact I.one_mem
    · exact hu
  have hcard : (I : Set G).ncard ≤ ({1, u} : Set G).ncard := by
    rw [Set.ncard_pair (Ne.symm hu1), ← Nat.card_coe_set_eq]
    exact hI
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)
  have hx' : x ∈ ({1, u} : Set G) := by
    rw [heq]
    exact hx
  rcases hx' with rfl | rfl
  · left; rfl
  · right; rfl

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem card_sup_dvd_mul [Finite G] {U E : Subgroup G} (hE : E ≤ normalizer (U : Set G)) :
    Nat.card (U ⊔ E : Subgroup G) ∣ Nat.card U * Nat.card E := by
  have hsup : E ⊔ U = U ⊔ E := sup_comm _ _
  have h1 := Subgroup.normal_subgroupOf_of_le_normalizer hE
  have h2 := Subgroup.normal_subgroupOf_sup_of_le_normalizer hE
  let equivalence := QuotientGroup.quotientInfEquivProdNormalizerQuotient E U hE
  have hquotientCard : Nat.card ((E ⊔ U : Subgroup G) ⧸ U.subgroupOf (E ⊔ U)) ∣ Nat.card E := by
    rw [← Nat.card_congr equivalence.toEquiv]
    exact Subgroup.card_quotient_dvd_card _
  have hsectionCard : Nat.card (U.subgroupOf (E ⊔ U)) = Nat.card U :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show U ≤ E ⊔ U from le_sup_right)).toEquiv
  rw [← hsup, Subgroup.card_eq_card_quotient_mul_card_subgroup (U.subgroupOf (E ⊔ U)),
    hsectionCard, mul_comm]
  exact mul_dvd_mul_left _ hquotientCard

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem mul_mem_of_index_two {A S : Subgroup G} (hAS : A ≤ S)
    (hcard : Nat.card S = 2 * Nat.card A) {y g : G} (hyS : y ∈ S) (hgS : g ∈ S)
    (hyA : y ∉ A) (hgA : g ∉ A) : y * g ∈ A := by
  have h1 := relIndex_mul_card A S
  rw [inf_of_le_left hAS, hcard] at h1
  have hpos : 0 < Nat.card A := Nat.card_pos
  have h2 : A.relIndex S = 2 := by
    have h3 : A.relIndex S * Nat.card A = 2 * Nat.card A := h1
    exact Nat.eq_of_mul_eq_mul_right hpos h3
  have h4 := (mul_mem_iff_of_index_two (H := A.subgroupOf S) h2
    (a := ⟨y, hyS⟩) (b := ⟨g, hgS⟩)).mpr
    ⟨fun h5 => absurd (mem_subgroupOf.mp h5) hyA, fun h5 => absurd (mem_subgroupOf.mp h5) hgA⟩
  exact mem_subgroupOf.mp h4

end

section

open scoped Pointwise
open Subgroup
variable {X : Type*} [Group X]

theorem card_sup_mul_card_inf_of_normalizes {H N : Subgroup X} (hHN : H ≤ normalizer (N : Set X)) :
    Nat.card (H ⊔ N : Subgroup X) * Nat.card (H ⊓ N : Subgroup X) =
      Nat.card H * Nat.card N := by
  have : (N.subgroupOf H).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hHN
  have : (N.subgroupOf (H ⊔ N)).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer hHN
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient H N hHN
  have h1 : N.relIndex (H ⊔ N) = N.relIndex H := (Nat.card_congr e.toEquiv).symm
  have h2 := Subgroup.relIndex_mul_card (H := N) (K := H ⊔ N)
  have h3 := Subgroup.relIndex_mul_card (H := N) (K := H)
  rw [inf_of_le_left le_sup_right] at h2
  rw [inf_comm] at h3
  rw [← h2, ← h3, h1]
  ring

end

section

open scoped Pointwise
open Subgroup
variable {X : Type} [Group X] [Finite X]

theorem swap_card_le_two_mul_inf {F H : Subgroup X} {x : X} (hxF : x ∈ F)
    (hH : ∀ f ∈ F, f ∉ H → x⁻¹ * f ∈ H) : Nat.card F ≤ 2 * Nat.card ↥(F ⊓ H) := by
  classical
  let g : F → ↥(F ⊓ H) ⊕ ↥(F ⊓ H) := fun f =>
    if hf : (f : X) ∈ H then Sum.inl ⟨f, mem_inf.mpr ⟨f.2, hf⟩⟩
    else Sum.inr ⟨x⁻¹ * f, mem_inf.mpr ⟨mul_mem (inv_mem hxF) f.2, hH f f.2 hf⟩⟩
  have hg : Function.Injective g := by
    intro f₁ f₂ h12
    by_cases h1 : (f₁ : X) ∈ H <;> by_cases h2 : (f₂ : X) ∈ H <;>
      simp only [g, h1, h2, dite_true, dite_false, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h12
    · exact Subtype.ext (congrArg (fun w : ↥(F ⊓ H) => (w : X)) h12)
    · exact Subtype.ext (mul_left_cancel (congrArg (fun w : ↥(F ⊓ H) => (w : X)) h12))
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_sum] at this
  omega

omit [Finite X] in
theorem y7a_card_sup_mul_inf {A B : Subgroup X}
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  let f : ↥A × ↥B →* X := A.subtype.noncommCoprod B.subtype fun m n => hAB m m.2 n n.2
  have hf : ∀ k : ↥A × ↥B, f k = (k.1 : X) * k.2 := fun k => rfl
  have hrange : f.range = A ⊔ B := by
    apply le_antisymm
    · rintro _ ⟨k, rfl⟩
      rw [hf]
      exact mul_mem (mem_sup_left k.1.2) (mem_sup_right k.2.2)
    · refine sup_le (fun x hx => ⟨(⟨x, hx⟩, 1), by rw [hf]; simp⟩) fun x hx =>
        ⟨(1, ⟨x, hx⟩), by rw [hf]; simp⟩
  have hmem : ∀ k : ↥A × ↥B, k ∈ f.ker ↔ (k.1 : X) * k.2 = 1 := fun k => by
    rw [MonoidHom.mem_ker, hf]
  have hker : Nat.card f.ker = Nat.card ↥(A ⊓ B) := by
    refine Nat.card_congr
      { toFun := fun k => ⟨(k.1.1 : X), mem_inf.mpr ⟨k.1.1.2, by
          rw [eq_inv_of_mul_eq_one_left ((hmem k.1).mp k.2)]
          exact inv_mem k.1.2.2⟩⟩
        invFun := fun c => ⟨(⟨c, (mem_inf.mp c.2).1⟩, ⟨(c : X)⁻¹, inv_mem (mem_inf.mp c.2).2⟩),
          (hmem _).mpr (mul_inv_cancel _)⟩
        left_inv := fun k => Subtype.ext (Prod.ext rfl (Subtype.ext
          (eq_inv_of_mul_eq_one_right ((hmem k.1).mp k.2)).symm))
        right_inv := fun c => rfl }
  have h := card_ker_mul_card_range f
  rw [hker, hrange, Nat.card_prod] at h
  rw [mul_comm]
  exact h

end

section

open scoped Pointwise
open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem k631a_mem_of_mem_sup_odd {A N : Subgroup Y} (hN : N ≤ normalizer (A : Set Y))
    (hodd : Odd (Nat.card N)) {x : Y} (hx : x ∈ A ⊔ N) {n : ℕ} (hxn : x ^ 2 ^ n = 1) :
    x ∈ A := by
  have hxs : x ∈ ((A ⊔ N : Subgroup Y) : Set Y) := hx
  rw [coe_mul_of_right_le_normalizer_left A N hN] at hxs
  obtain ⟨a, ha, o, ho, hao⟩ := hxs
  have hx' : x = a * o := hao.symm
  subst hx'
  have hpow : ∀ j : ℕ, (a * o) ^ j * (o ^ j)⁻¹ ∈ A := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hc : o ^ j * a * (o ^ j)⁻¹ ∈ A :=
        (mem_normalizer_iff.mp (hN (pow_mem ho j)) a).mp ha
      have h3 : (a * o) ^ (j + 1) * (o ^ (j + 1))⁻¹ =
          ((a * o) ^ j * (o ^ j)⁻¹) * (o ^ j * a * (o ^ j)⁻¹) := by
        rw [pow_succ, pow_succ]
        group
      rw [h3]
      exact mul_mem ih hc
  have ho1 : o ^ Nat.card N = 1 := by
    have h1 := pow_card_eq_one' (G := ↥N) (x := ⟨o, ho⟩)
    have h2 := congrArg Subtype.val h1
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using h2
  have hxm : (a * o) ^ Nat.card N ∈ A := by
    have h1 := hpow (Nat.card N)
    rwa [ho1, inv_one, mul_one] at h1
  have hcop : Nat.Coprime (Nat.card N) (orderOf (a * o)) :=
    Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hxn)
      ((Nat.coprime_two_right.mpr hodd).pow_right n)
  obtain ⟨u, hu⟩ := exists_pow_eq_self_of_coprime hcop
  rw [← hu]
  exact pow_mem hxm u

end

section

open scoped Pointwise
open Subgroup Equiv
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_sup_mul {T O : Subgroup G} (hTO : T ≤ normalizer (O : Set G))
    (hinf : T ⊓ O = ⊥) : Nat.card (T ⊔ O : Subgroup G) = Nat.card T * Nat.card O := by
  have hm := Subgroup.coe_mul_of_left_le_normalizer_right T O hTO
  let f : T × O → (T ⊔ O : Subgroup G) := fun p =>
    ⟨(p.1 : G) * p.2, mul_mem (mem_sup_left p.1.2) (mem_sup_right p.2.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨t, o⟩ ⟨t', o'⟩ h
      have e : (t : G) * o = t' * o' := congrArg Subtype.val h
      have h1 : (t' : G)⁻¹ * t ∈ T ⊓ O := by
        refine Subgroup.mem_inf.2 ⟨mul_mem (inv_mem t'.2) t.2, ?_⟩
        have : (t' : G)⁻¹ * t = o' * (o : G)⁻¹ := by
          calc (t' : G)⁻¹ * t = (t' : G)⁻¹ * (t * o) * (o : G)⁻¹ := by group
            _ = (t' : G)⁻¹ * (t' * o') * (o : G)⁻¹ := by rw [e]
            _ = o' * (o : G)⁻¹ := by group
        rw [this]
        exact mul_mem o'.2 (inv_mem o.2)
      rw [hinf, mem_bot, inv_mul_eq_one] at h1
      have ht : t = t' := Subtype.ext h1.symm
      subst ht
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
    · rintro ⟨x, hx⟩
      have hx' : x ∈ (T : Set G) * (O : Set G) := by rw [← hm]; exact hx
      obtain ⟨t, ht, o, ho, rfl⟩ := Set.mem_mul.1 hx'
      exact ⟨(⟨t, ht⟩, ⟨o, ho⟩), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod]

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem card_closure_pair_le [Finite G] {c₁ c₂ : G} (h1 : c₁ ^ 3 = 1) (h2 : c₂ ^ 3 = 1)
    (hc : c₁ * c₂ = c₂ * c₁) : Nat.card (Subgroup.closure ({c₁, c₂} : Set G)) ≤ 9 := by
  have hcl : Subgroup.closure ({c₁, c₂} : Set G) = Subgroup.zpowers c₁ ⊔ Subgroup.zpowers c₂ := by
    rw [Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure,
      ← Subgroup.zpowers_eq_closure]
  have hN : Subgroup.zpowers c₁ ≤ Subgroup.normalizer (Subgroup.zpowers c₂ : Set G) := by
    rw [Subgroup.zpowers_le]
    have hcomm : Commute c₁ c₂ := hc
    refine Subgroup.mem_normalizer_iff.mpr fun y => ?_
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      simp only
      rw [(hcomm.zpow_right k).eq, mul_inv_cancel_right]
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only at hk ⊢
      have e : c₁ * c₂ ^ k * c₁⁻¹ = c₂ ^ k := by
        rw [(hcomm.zpow_right k).eq, mul_inv_cancel_right]
      have h' : c₁ * y * c₁⁻¹ = c₁ * c₂ ^ k * c₁⁻¹ := by rw [e, hk]
      exact (mul_left_cancel (mul_right_cancel h')).symm
  have hset : ((Subgroup.zpowers c₁ ⊔ Subgroup.zpowers c₂ : Subgroup G) : Set G) =
      (Subgroup.zpowers c₁ : Set G) * Subgroup.zpowers c₂ :=
    Subgroup.coe_mul_of_left_le_normalizer_right _ _ hN
  rw [hcl]
  calc Nat.card ↥(Subgroup.zpowers c₁ ⊔ Subgroup.zpowers c₂)
      = Nat.card ↥((Subgroup.zpowers c₁ : Set G) * Subgroup.zpowers c₂) := by
        rw [← hset]; rfl
    _ ≤ Nat.card ↥(Subgroup.zpowers c₁ : Set G) * Nat.card ↥(Subgroup.zpowers c₂ : Set G) :=
        Set.natCard_mul_le
    _ ≤ 3 * 3 := by
        have e1 : Nat.card ↥(Subgroup.zpowers c₁ : Set G) = orderOf c₁ := Nat.card_zpowers c₁
        have e2 : Nat.card ↥(Subgroup.zpowers c₂ : Set G) = orderOf c₂ := Nat.card_zpowers c₂
        rw [e1, e2]
        exact Nat.mul_le_mul (orderOf_le_of_pow_eq_one (by norm_num) h1)
          (orderOf_le_of_pow_eq_one (by norm_num) h2)
    _ = 9 := by norm_num

theorem card_map_eq_of_ker {G' : Type*} [Group G'] (f : G →* G') {A : Subgroup G}
    (h : ∀ a ∈ A, f a = 1 → a = 1) : Nat.card (A.map f) = Nat.card A := by
  have hinj : Function.Injective (f.comp A.subtype) := by
    rw [injective_iff_map_eq_one]
    intro a ha
    exact Subtype.ext (h a a.2 ha)
  have hmap : A.map f = (f.comp A.subtype).range := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [hmap]
  exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm

theorem nfCard_sup_mul_card_inf {A B : Subgroup G} (hAB : A ≤ Subgroup.normalizer (B : Set G)) :
    Nat.card (A ⊔ B : Subgroup G) * Nat.card (A ⊓ B : Subgroup G) = Nat.card A * Nat.card B := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hAB
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hAB
  have he := Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient A B hAB).toEquiv
  change B.relIndex A = B.relIndex (A ⊔ B) at he
  have h1 := Subgroup.relIndex_mul_card B (A ⊔ B)
  have h2 := Subgroup.relIndex_mul_card B A
  rw [inf_eq_left.mpr le_sup_right] at h1
  rw [← h1, ← he, ← h2, inf_comm]
  ring

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

theorem card_sup_of_commute_of_inf {A B : Subgroup G} (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (hdisj : A ⊓ B = ⊥) : Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  apply le_antisymm
  · have hle : B ≤ Subgroup.normalizer (A : Set G) := by
      intro b hb
      rw [Subgroup.mem_normalizer_iff]
      intro a
      constructor
      · intro ha
        have e : b * a * b⁻¹ = a := by rw [← hAB a ha b hb]; group
        rw [e]
        exact ha
      · intro ha
        have h1 := hAB _ ha b hb
        have e : a = b * a * b⁻¹ := by
          calc a = b⁻¹ * (b * a * b⁻¹ * b) := by group
            _ = b⁻¹ * (b * (b * a * b⁻¹)) := by rw [h1]
            _ = b * a * b⁻¹ := by group
        rw [e]
        exact ha
    have e : ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * (B : Set G) :=
      Subgroup.coe_mul_of_right_le_normalizer_left A B hle
    have e' : Nat.card ↥(A ⊔ B) = Nat.card ↥((A : Set G) * (B : Set G)) := by rw [← e]; rfl
    rw [e']
    exact Set.natCard_mul_le
  · rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective
      (fun x => (⟨(x.1 : G) * x.2, Subgroup.mul_mem_sup x.1.2 x.2.2⟩ : ↥(A ⊔ B))) ?_
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 : (a : G) * b = a' * b' := congrArg Subtype.val h
    have h2 : (a' : G)⁻¹ * a = b' * (b : G)⁻¹ := by
      calc (a' : G)⁻¹ * a = (a' : G)⁻¹ * ((a : G) * b) * (b : G)⁻¹ := by group
        _ = (a' : G)⁻¹ * ((a' : G) * b') * (b : G)⁻¹ := by rw [h1]
        _ = b' * (b : G)⁻¹ := by group
    have h3 : (a' : G)⁻¹ * a ∈ A ⊓ B :=
      ⟨A.mul_mem (A.inv_mem a'.2) a.2, h2 ▸ B.mul_mem b'.2 (B.inv_mem b.2)⟩
    rw [hdisj, Subgroup.mem_bot] at h3
    have ha : (a : G) = a' := by
      calc (a : G) = (a' : G) * ((a' : G)⁻¹ * a) := by group
        _ = a' := by rw [h3, mul_one]
    have hb : (b : G) = b' := by
      have := h1
      rw [ha] at this
      exact mul_left_cancel this
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

end

section

open scoped Pointwise
variable {W : Type*} [CommGroup W] [Finite W]

omit [Finite W] in
theorem card_diff_one' (S : Subgroup W) : Nat.card ↥((S : Set W) \ {1}) = Nat.card S - 1 := by
  rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem S.one_mem, ← Nat.card_coe_set_eq]
  rfl

end

section

open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

theorem card_map_mul_card_inf {K : Type*} [Group K] (ρ : G →* K) (A : Subgroup G) :
    Nat.card (A.map ρ) * Nat.card ↥(A ⊓ ρ.ker) = Nat.card A := by
  let f : ↥A →* K := ρ.comp A.subtype
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker] at h1
  have hrange : f.range = A.map ρ := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hker : Nat.card ↥f.ker = Nat.card ↥(A ⊓ ρ.ker) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨(x.1 : G), x.1.2, x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  rw [hrange, hker] at h1
  rw [mul_comm]
  exact h1

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem card_sup_of_comm {K N : Subgroup G} (hc : ∀ k ∈ K, ∀ n ∈ N, k * n = n * k)
    (hKN : K ⊓ N = ⊥) : Nat.card (K ⊔ N : Subgroup G) = Nat.card K * Nat.card N := by
  set f := K.subtype.noncommCoprod N.subtype
    (fun k n => show Commute (K.subtype k) (N.subtype n) from hc k k.2 n n.2) with hf
  have hinj : Function.Injective f := by
    rw [hf, MonoidHom.noncommCoprod_injective, range_subtype, range_subtype, disjoint_iff]
    exact ⟨K.subtype_injective, N.subtype_injective, hKN⟩
  have hrange : f.range = K ⊔ N := by
    rw [hf, MonoidHom.noncommCoprod_range, range_subtype, range_subtype]
  rw [← Nat.card_prod, Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, hrange]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem eq_of_card_two_subgroup {H : Subgroup G} (h2 : Nat.card H = 2) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  by_contra hab
  have hsub : ({1, a, b} : Set G) ⊆ H := by
    rintro y (rfl | rfl | rfl)
    · exact one_mem H
    · exact ha
    · exact hb
  have h3 : ({1, a, b} : Set G).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨1, a, b, ha1.symm, hb1.symm, hab, rfl⟩
  have h2' : (H : Set G).ncard = 2 := (Nat.card_coe_set_eq (H : Set G)).symm.trans h2
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [h3, h2'] at hle
  omega

omit [Finite G] in
theorem ng_sec_image {Ω X R : Subgroup G} {V : Type} [AddCommGroup V]
    (π : ↥Ω → V) (hπ0 : ∀ a, π a = 0 ↔ (a : G) ∈ X) (hπadd : ∀ a a', π (a * a') = π a + π a')
    (hXR : X ≤ R) (hRΩ : R ≤ Ω) :
    ∃ E : AddSubgroup V, (∀ r : ↥Ω, (r : G) ∈ R → π r ∈ E) ∧
      (∀ v ∈ E, ∃ r : ↥Ω, (r : G) ∈ R ∧ π r = v) ∧ Nat.card ↥E * Nat.card ↥X = Nat.card ↥R := by
  classical
  let φ : Additive ↥R →+ V :=
    AddMonoidHom.mk' (fun r => π ⟨r.toMul.1, hRΩ r.toMul.2⟩)
      (fun a b => hπadd ⟨a.toMul.1, hRΩ a.toMul.2⟩ ⟨b.toMul.1, hRΩ b.toMul.2⟩)
  have hker : Nat.card ↥φ.ker = Nat.card ↥X := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.toMul.1, (hπ0 _).1 x.2⟩
        invFun := fun y => ⟨Additive.ofMul ⟨y.1, hXR y.2⟩, (hπ0 _).2 y.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  have h1 := AddSubgroup.card_ker_mul_card_range φ
  have h2 : Nat.card (Additive ↥R) = Nat.card ↥R := Nat.card_congr Additive.toMul
  refine ⟨φ.range, ?_, ?_, ?_⟩
  · intro r hr
    exact ⟨Additive.ofMul ⟨r.1, hr⟩, rfl⟩
  · rintro v ⟨x, rfl⟩
    exact ⟨⟨x.toMul.1, hRΩ x.toMul.2⟩, x.toMul.2, rfl⟩
  · rw [← h2, ← h1, hker, mul_comm]

omit [Finite G] in
theorem odd_card_sup_of_le_normalizer' {H N : Subgroup G} (hHN : H ≤ normalizer (N : Set G)) (hH : Odd (Nat.card H))
    (hN : Odd (Nat.card N)) : Odd (Nat.card (H ⊔ N : Subgroup G)) := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hHN
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hHN
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient H N hHN
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (H ⊔ N)),
    ← Nat.card_congr e.toEquiv,
    Nat.card_congr (subgroupOfEquivOfLe (le_sup_right : N ≤ H ⊔ N)).toEquiv]
  exact (Odd.of_dvd_nat hH (Subgroup.card_quotient_dvd_card _)).mul hN

omit [Finite G] in
theorem pow_five_of_card {X : Subgroup G} (hX : Nat.card ↥X = 5) {x : G} (hx : x ∈ X) : x ^ 5 = 1 := by
  have := pow_card_eq_one' (G := ↥X) (x := ⟨x, hx⟩)
  rw [hX] at this
  simpa using congrArg Subtype.val this

theorem r889_card_lt_of_lt {H K : Subgroup G} (h : H < K) : Nat.card ↥H < Nat.card ↥K :=
  lt_of_le_of_ne (Subgroup.card_le_of_le h.le) (fun heq => h.ne (Subgroup.eq_of_le_of_card_ge h.le heq.ge))

theorem sa_card_mul_le_sup {X Y : Subgroup G} (hXY : X ⊓ Y = ⊥) :
    Nat.card X * Nat.card Y ≤ Nat.card (X ⊔ Y : Subgroup G) := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun q : X × Y => (⟨q.1 * q.2, Subgroup.mul_mem_sup q.1.2 q.2.2⟩ : ↥(X ⊔ Y))) ?_
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab
  have h' : a * b = a' * b' := congrArg Subtype.val hab
  have hm : a'⁻¹ * a = b' * b⁻¹ := by
    calc a'⁻¹ * a = a'⁻¹ * (a * b) * b⁻¹ := by group
      _ = a'⁻¹ * (a' * b') * b⁻¹ := by rw [h']
      _ = b' * b⁻¹ := by group
  have hmem : a'⁻¹ * a ∈ X ⊓ Y :=
    ⟨X.mul_mem (X.inv_mem ha') ha, hm ▸ Y.mul_mem hb' (Y.inv_mem hb)⟩
  rw [hXY, Subgroup.mem_bot] at hmem
  obtain rfl : a' = a := inv_mul_eq_one.mp hmem
  obtain rfl : b = b' := mul_left_cancel h'
  rfl

end

section

open scoped commutatorElement
open Subgroup
variable {P : Type*} [Group P]

theorem e4_decomp [Finite P] {E U : Subgroup P}
    (hEab : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hUE : U ≤ E) (hcard : Nat.card E = 3 * Nat.card U)
    {e : P} (he : e ∈ E) (heU : e ∉ U) : ∀ z ∈ E, ∃ v ∈ U, ∃ s : ℕ, z = v * e ^ s := by
  let W : Subgroup P :=
    { carrier := {z | ∃ v ∈ U, ∃ s : ℕ, z = v * e ^ s}
      one_mem' := ⟨1, U.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro a b ⟨v, hv, s, rfl⟩ ⟨v', hv', t, rfl⟩
        refine ⟨v * v', U.mul_mem hv hv', s + t, ?_⟩
        have hc : e ^ s * v' = v' * e ^ s :=
          hEab _ (E.pow_mem he s) _ (hUE hv')
        calc v * e ^ s * (v' * e ^ t) = v * (e ^ s * v') * e ^ t := by group
          _ = v * (v' * e ^ s) * e ^ t := by rw [hc]
          _ = v * v' * e ^ (s + t) := by rw [pow_add]; group
      inv_mem' := by
        rintro a ⟨v, hv, s, rfl⟩
        have hpos : 0 < orderOf e := orderOf_pos e
        refine ⟨v⁻¹, U.inv_mem hv, s * (orderOf e - 1), ?_⟩
        have hc : e ^ s * v⁻¹ = v⁻¹ * e ^ s :=
          hEab _ (E.pow_mem he s) _ (hUE (U.inv_mem hv))
        have hinv : (e ^ s)⁻¹ = e ^ (s * (orderOf e - 1)) := by
          rw [inv_eq_iff_mul_eq_one, ← pow_add]
          have : s + s * (orderOf e - 1) = orderOf e * s := by
            rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨m, hm⟩
            rw [hm]; simp; ring
          rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
        calc (v * e ^ s)⁻¹ = (e ^ s)⁻¹ * v⁻¹ := by group
          _ = e ^ (s * (orderOf e - 1)) * v⁻¹ := by rw [hinv]
          _ = v⁻¹ * e ^ (s * (orderOf e - 1)) := by
            rw [← hinv]
            have : (e ^ s)⁻¹ * v⁻¹ = v⁻¹ * (e ^ s)⁻¹ := by
              have := hc
              calc (e ^ s)⁻¹ * v⁻¹ = (v * e ^ s)⁻¹ := by group
                _ = (e ^ s * v)⁻¹ := by
                  rw [show v * e ^ s = e ^ s * v from
                    (hEab _ (E.pow_mem he s) _ (hUE hv)).symm]
                _ = v⁻¹ * (e ^ s)⁻¹ := by group
            exact this }
  have hWE : W ≤ E := by
    rintro z ⟨v, hv, s, rfl⟩
    exact E.mul_mem (hUE hv) (E.pow_mem he s)
  have hUW : U ≤ W := fun v hv => ⟨v, hv, 0, by simp⟩
  have heW : e ∈ W := ⟨1, U.one_mem, 1, by simp⟩
  have hd1 : Nat.card U ∣ Nat.card W := Subgroup.card_dvd_of_le hUW
  have hd2 : Nat.card W ∣ Nat.card E := Subgroup.card_dvd_of_le hWE
  have hUpos : 0 < Nat.card U := Nat.card_pos
  obtain ⟨c, hc⟩ := hd1
  rw [hcard, hc] at hd2
  have hc3 : c ∣ 3 := by
    have : Nat.card U * c ∣ Nat.card U * 3 := by rwa [mul_comm 3] at hd2
    exact Nat.dvd_of_mul_dvd_mul_left hUpos this
  have hcc : c = 1 ∨ c = 3 := (Nat.dvd_prime Nat.prime_three).mp hc3
  have hne : W ≠ U := fun h => heU (h ▸ heW)
  have hWcard : Nat.card W = Nat.card E := by
    rcases hcc with rfl | rfl
    · exfalso
      apply hne
      exact (Subgroup.eq_of_le_of_card_ge hUW (by rw [hc]; simp)).symm
    · rw [hcard, hc]; ring
  have hWeq : W = E := Subgroup.eq_of_le_of_card_ge hWE (by rw [hWcard])
  intro z hz
  rw [← hWeq] at hz
  exact hz

end

section

open scoped commutatorElement
open Subgroup
variable {S : Type} [Group S]

theorem card_map_eq_of_inj {H : Type} [Group H] (f : S →* H) (V : Subgroup S)
    (hinj : ∀ x ∈ V, ∀ y ∈ V, f x = f y → x = y) : Nat.card (V.map f) = Nat.card V := by
  symm
  refine Nat.card_eq_of_bijective
    (fun v : V => (⟨f v, Subgroup.mem_map_of_mem f v.2⟩ : V.map f)) ⟨?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (hinj a a.2 b b.2 (congrArg Subtype.val hab))
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

end

section

open scoped commutatorElement
variable {A : Type*} {B : Type*} [Group A] [Group B]

theorem card_map_of_inf_ker {φ : A →* B} {P : Subgroup A} (h : P ⊓ φ.ker = ⊥) :
    Nat.card (P.map φ) = Nat.card P := by
  have hinj : Function.Injective (φ.comp P.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hx' : (x : A) ∈ P ⊓ φ.ker := ⟨x.2, hx⟩
    rw [h, Subgroup.mem_bot] at hx'
    exact (Subgroup.mem_bot).2 (Subtype.ext hx')
  rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, MonoidHom.range_comp,
    Subgroup.range_subtype]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem exists_mem_ne_ne_of_three_le_card [Finite G] {H : Subgroup G} (h : 3 ≤ Nat.card H) (x y : G) :
    ∃ z ∈ H, z ≠ x ∧ z ≠ y := by
  by_contra hcon
  push Not at hcon
  have hsub : (H : Set G) ⊆ {x, y} := by
    intro z hz
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr (hcon z hz hzx)
  have h1 : Nat.card H = (H : Set G).ncard := (Nat.card_coe_set_eq _)
  have h2 : (H : Set G).ncard ≤ ({x, y} : Set G).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have h3 : ({x, y} : Set G).ncard ≤ 2 :=
    (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])
  omega

theorem pow_eq_one_of_card_eq_prime {p : ℕ} {A : Subgroup G} (hA : Nat.card A = p) {x : G}
    (hx : x ∈ A) : x ^ p = 1 := by
  have := pow_card_eq_one' (G := A) (x := ⟨x, hx⟩)
  rw [hA] at this
  exact congrArg Subtype.val this

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem conj_eq_of_card_two {Z : Subgroup G} (hZ : Nat.card ↥Z = 2) {g : G}
    (hg : g ∈ Subgroup.normalizer (Z : Set G)) {z : G} (hz : z ∈ Z) : g * z * g⁻¹ = z := by
  by_cases hz1 : z = 1
  · subst hz1
    simp
  · obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : ↥Z)).1 hZ
    have h1 : (⟨z, hz⟩ : ↥Z) = y := hy _ (fun h => hz1 (congrArg Subtype.val h))
    have hgz : g * z * g⁻¹ ∈ Z := (Subgroup.mem_normalizer_iff.1 hg z).1 hz
    have hne : g * z * g⁻¹ ≠ 1 := fun h => hz1 (by simpa using h)
    have h2 : (⟨g * z * g⁻¹, hgz⟩ : ↥Z) = y := hy _ (fun h => hne (congrArg Subtype.val h))
    exact congrArg Subtype.val (h2.trans h1.symm)

theorem eq_one_or_eq_of_card_eq_two [Finite G] {X : Subgroup G} (hX : Nat.card X = 2) {x y : G}
    (hx : x ∈ X) (hx1 : x ≠ 1) (hy : y ∈ X) : y = 1 ∨ y = x := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hsub : ({1, x, y} : Set G) ⊆ X := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    exacts [X.one_mem, hx, hy]
  have hcard : ({1, x, y} : Set G).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair (Ne.symm h2)]
    rintro (h | h)
    · exact hx1 h.symm
    · exact h1 h.symm
  have hle : ({1, x, y} : Set G).ncard ≤ (X : Set G).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hcard, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hX] at hle
  omega

theorem exists_gen_of_card_two {A : Subgroup G} (hA : Nat.card A = 2) :
    ∃ a ∈ A, a ≠ 1 ∧ ∀ b ∈ A, b = 1 ∨ b = a := by
  obtain ⟨y, hy, huniq⟩ := (Nat.card_eq_two_iff' (1 : ↥A)).mp hA
  refine ⟨y, y.2, fun h => hy (Subtype.ext h), fun b hb => ?_⟩
  by_cases hb1 : b = 1
  · exact Or.inl hb1
  · right
    exact congrArg Subtype.val (huniq ⟨b, hb⟩ fun e => hb1 (congrArg Subtype.val e))

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

theorem eq_of_card_eq_of_le_cyclic {Z Y₁ Y₂ : Subgroup G} (hZ : IsCyclic Z) (h1 : Y₁ ≤ Z)
    (h2 : Y₂ ≤ Z) (hc : Nat.card Y₁ = Nat.card Y₂) : Y₁ = Y₂ := by
  have h : Y₁.subgroupOf Z = Y₂.subgroupOf Z := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe h1).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe h2).toEquiv]
    exact hc
  rw [← Subgroup.map_subgroupOf_eq_of_le h1, ← Subgroup.map_subgroupOf_eq_of_le h2, h]

omit [Finite G] in
theorem inf_eq_bot_of_card_two {Z V : Subgroup G} (hZ : Nat.card Z = 2) (h : ¬ Z ≤ V) :
    Z ⊓ V = ⊥ := by
  have : Fact (Nat.Prime (Nat.card Z)) := ⟨hZ ▸ Nat.prime_two⟩
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card ((Z ⊓ V).subgroupOf Z) with h1 | h1
  · rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hx.1⟩ : ↥Z) ∈ (Z ⊓ V).subgroupOf Z := hx
    rw [h1] at this
    have h2 := Subgroup.mem_bot.mp this
    have : x = 1 := congrArg Subtype.val h2
    simp [this]
  · exact absurd (fun x hx => by
      have : (⟨x, hx⟩ : ↥Z) ∈ (Z ⊓ V).subgroupOf Z := by rw [h1]; trivial
      exact (Subgroup.mem_inf.mp this).2) h

theorem mem_or_of_card_eq_two_mul {K C : Subgroup G} (hCK : C ≤ K)
    (hcard : Nat.card K = 2 * Nat.card C) {x₀ x : G} (hx₀ : x₀ ∈ K) (hx₀C : x₀ ∉ C) (hx : x ∈ K) :
    x ∈ C ∨ x₀⁻¹ * x ∈ C := by
  have hidx : (C.subgroupOf K).index = 2 := by
    have h1 := Subgroup.card_mul_index (C.subgroupOf K)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCK).toEquiv, hcard] at h1
    have hC0 : 0 < Nat.card C := Nat.card_pos
    nlinarith
  by_cases hxC : x ∈ C
  · exact Or.inl hxC
  right
  have h := (Subgroup.mul_mem_iff_of_index_two hidx (a := (⟨x₀, hx₀⟩ : ↥K)⁻¹)
    (b := (⟨x, hx⟩ : ↥K))).mpr
  have h' : (⟨x₀, hx₀⟩ : ↥K)⁻¹ * ⟨x, hx⟩ ∈ C.subgroupOf K := by
    apply h
    constructor
    · intro h0
      exact absurd (by simpa [Subgroup.mem_subgroupOf] using h0) hx₀C
    · intro h0
      exact absurd (by simpa [Subgroup.mem_subgroupOf] using h0) hxC
  simpa [Subgroup.mem_subgroupOf] using h'

theorem sec53n_two_ne_one {W : Subgroup G} (h : 2 < Nat.card W) :
    ∃ u ∈ W, ∃ v ∈ W, u ≠ 1 ∧ v ≠ 1 ∧ u ≠ v := by
  have := Fintype.ofFinite W
  have h' : 2 < Fintype.card W := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 h'
  by_cases ha : (a : G) = 1
  · refine ⟨b, b.2, c, c.2, fun h1 => hab (Subtype.ext (by rw [ha, h1])),
      fun h1 => hac (Subtype.ext (by rw [ha, h1])), fun h1 => hbc (Subtype.ext h1)⟩
  · by_cases hb : (b : G) = 1
    · exact ⟨a, a.2, c, c.2, ha, fun h1 => hbc (Subtype.ext (by rw [hb, h1])),
        fun h1 => hac (Subtype.ext h1)⟩
    · exact ⟨a, a.2, b, b.2, ha, hb, fun h1 => hab (Subtype.ext h1)⟩

theorem v_card_sup_le {H N : Subgroup G} (hHN : H ≤ Subgroup.normalizer (N : Set G)) :
    Nat.card (H ⊔ N : Subgroup G) ≤ Nat.card H * Nat.card N := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hHN
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hHN
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient H N hHN
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (H ⊔ N)),
    ← Nat.card_congr e.toEquiv,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : N ≤ H ⊔ N)).toEquiv]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd Nat.card_pos (Subgroup.card_quotient_dvd_card _))

end

section

open scoped commutatorElement
variable {H : Type*} [Group H]

theorem pow_natCard_eq_one {θ : Subgroup H} [Finite θ] {y : H} (hy : y ∈ θ) :
    y ^ Nat.card θ = 1 := by
  have := orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard θ hy)
  exact this

end

section

open scoped commutatorElement
variable {I' : Type*} {P : Type*} [Group I'] [Group P]

theorem card_fibre (ψ : I' →* P) (y₀ : I') :
    Nat.card {y : I' // ψ y = ψ y₀} = Nat.card ψ.ker :=
  Nat.card_congr
    { toFun := fun y => ⟨y₀⁻¹ * y.1, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, y.2, inv_mul_cancel]⟩
      invFun := fun k => ⟨y₀ * k.1, by
        rw [map_mul, MonoidHom.mem_ker.mp k.2, mul_one]⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun k => Subtype.ext (by simp) }

end

section

open scoped commutatorElement
variable {V : Type} [CommGroup V] [Finite V] {Y : Subgroup (MulAut V)}

end

section

open scoped commutatorElement Matrix
variable {G : Type} [Group G]

theorem natCard_subgroupOf_eq_inf (K L' : Subgroup G) : Nat.card (K.subgroupOf L') = Nat.card ↥(K ⊓ L') := by
  rw [← Subgroup.subgroupOf_map_subtype, Subgroup.card_map_of_injective L'.subtype_injective]

end

section

open scoped commutatorElement Matrix Pointwise
variable {G : Type*} [Group G]

theorem card_mul_card_le_card_sup' {A B : Subgroup G} [Finite ↥(A ⊔ B)] (hAB : A ⊓ B = ⊥) :
    Nat.card ↥A * Nat.card ↥B ≤ Nat.card ↥(A ⊔ B) := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun p => ⟨(p.1 : G) * p.2, Subgroup.mul_mem_sup p.1.2 p.2.2⟩) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩ heq
  have heq' : (a : G) * b = a' * b' := congrArg Subtype.val heq
  have h1 : (a' : G)⁻¹ * a = b' * (b : G)⁻¹ := by
    calc (a' : G)⁻¹ * a = (a' : G)⁻¹ * (a * b) * (b : G)⁻¹ := by group
      _ = (a' : G)⁻¹ * (a' * b') * (b : G)⁻¹ := by rw [heq']
      _ = b' * (b : G)⁻¹ := by group
  have hmem : (a' : G)⁻¹ * a ∈ A ⊓ B :=
    ⟨A.mul_mem (A.inv_mem a'.2) a.2, h1 ▸ B.mul_mem b'.2 (B.inv_mem b.2)⟩
  rw [hAB, Subgroup.mem_bot] at hmem
  have ha : (a : G) = a' := by
    calc (a : G) = a' * ((a' : G)⁻¹ * a) := by group
      _ = a' := by rw [hmem, mul_one]
  have hb : (b : G) = b' := by
    rw [ha] at heq'
    exact mul_left_cancel heq'
  rw [Subtype.ext ha, Subtype.ext hb]

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G]

end

section

open scoped commutatorElement Pointwise
variable {A : Type} [Group A]

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_sup_le_mul_of_le_normalizer_count33 {X Y : Subgroup G} (hXY : X ≤ Subgroup.normalizer (Y : Set G)) :
    Nat.card ↥(X ⊔ Y) ≤ Nat.card X * Nat.card Y := by
  have h := Subgroup.coe_mul_of_left_le_normalizer_right X Y hXY
  calc Nat.card ↥(X ⊔ Y) = Nat.card ((X : Set G) * (Y : Set G)) := by
        rw [← h]; rfl
    _ ≤ Nat.card (X : Set G) * Nat.card (Y : Set G) := Set.natCard_mul_le
    _ = Nat.card X * Nat.card Y := rfl

end

section

open scoped commutatorElement Pointwise
variable {Γ : Type u} [Group Γ]

theorem card_lt_of_ne [Finite Γ] {H K : Subgroup Γ} (hHK : H ≤ K) (hne : H ≠ K) :
    Nat.card H < Nat.card K :=
  lt_of_le_of_ne (Subgroup.card_le_of_le hHK) fun heq =>
    hne (Subgroup.eq_of_le_of_card_ge hHK heq.ge)

end

section

variable {C : Type*} [Group C] [Finite C]

end

section

variable {D : Type*} [Group D]

theorem exists_two_nonid {E : Subgroup D} (hE : Nat.card E = 4) :
    ∃ a ∈ E, ∃ b ∈ E, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, ha1⟩ : ∃ a ∈ E, a ≠ 1 := by
    by_contra h'
    push Not at h'
    have hb : E = ⊥ := (Subgroup.eq_bot_iff_forall E).mpr h'
    rw [hb, Subgroup.card_bot] at hE
    omega
  have hsub : (E : Set D) ⊆ {1, a} := by
    intro x hx
    by_cases hx1 : x = 1
    · exact Or.inl hx1
    · exact Or.inr (h x hx a ha hx1 ha1)
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({1, a} : Set D).ncard ≤ 2 :=
    (Set.ncard_insert_le 1 {a}).trans (by rw [Set.ncard_singleton])
  have h3 : (E : Set D).ncard = 4 := by rw [← Nat.card_coe_set_eq]; exact hE
  omega

end

section

variable {G : Type*} [Group G]

lemma card_normalizer_map_conj (T : Subgroup G) (g : G) :
    Nat.card (Subgroup.normalizer ((T.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)) =
      Nat.card (Subgroup.normalizer (T : Set G)) := by
  rw [← Subgroup.map_equiv_normalizer_eq T (MulAut.conj g)]
  exact Subgroup.card_map_of_injective (MulAut.conj g).injective

theorem mul_comm_of_card_nine {P : Subgroup G} (hP : Nat.card P = 9) {a b : G} (ha : a ∈ P)
    (hb : b ∈ P) : a * b = b * a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (G := P)
    (by rw [hP]; norm_num)
  exact congrArg Subtype.val ((IsMulCommutative.is_comm (M := P)).comm ⟨a, ha⟩ ⟨b, hb⟩)

theorem secTwo_eq_one_of_sq {O : Subgroup G} (hO : Odd (Nat.card O)) {z : G} (hz : z ∈ O)
    (hz2 : z ^ 2 = 1) : z = 1 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hz2) with h | h
  · exact orderOf_eq_one_iff.mp h
  · have h2 : 2 ∣ Nat.card O := h ▸ O.orderOf_dvd_natCard hz
    exact absurd (even_iff_two_dvd.mpr h2) (Nat.not_even_iff_odd.mpr hO)

end

section

variable {G : Type} [Group G]

theorem card_closure_pair_le_four [Finite G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) : Nat.card (Subgroup.closure ({a, b} : Set G)) ≤ 4 := by
  classical
  have hba : b * a = a * b := hab.symm
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have ha' : ∀ y, a * (a * y) = y := fun y => by rw [← mul_assoc, ha, one_mul]
  have hab' : ∀ y, b * (a * y) = a * (b * y) := fun y => by rw [← mul_assoc, hba, mul_assoc]
  have hsub : ((Subgroup.closure ({a, b} : Set G) : Subgroup G) : Set G) ⊆
      (({1, a, b, a * b} : Finset G) : Set G) := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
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
  calc Nat.card (Subgroup.closure ({a, b} : Set G))
      = Nat.card ((Subgroup.closure ({a, b} : Set G) : Subgroup G) : Set G) := rfl
    _ ≤ Nat.card (({1, a, b, a * b} : Finset G) : Set G) := Nat.card_mono (Set.toFinite _) hsub
    _ = Finset.card ({1, a, b, a * b} : Finset G) := Nat.card_eq_finsetCard _
    _ ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      simp

theorem eq_one_of_mem_of_card_eq_three [Finite G] {A B : Subgroup G} (hA : Nat.card A = 3)
    (hB : Nat.card B = 3) (hAB : A ≠ B) {x : G} (hxA : x ∈ A) (hxB : x ∈ B) : x = 1 := by
  by_contra hx
  have hd : orderOf x ∣ 3 := by
    have h := orderOf_dvd_natCard (⟨x, hxA⟩ : A)
    rw [Subgroup.orderOf_mk, hA] at h
    exact h
  have h3 : orderOf x = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hx
    · exact h
  have hzA : Subgroup.zpowers x = A :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxA)
      (le_of_eq (by rw [Nat.card_zpowers, h3, hA]))
  have hzB : Subgroup.zpowers x = B :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxB)
      (le_of_eq (by rw [Nat.card_zpowers, h3, hB]))
  exact hAB (hzA.symm.trans hzB)

theorem eq_or_eq_of_card_three [Finite G] {B K P : Subgroup G} (hBK : B ≤ K) (hKP : K ≤ P)
    (hcard : Nat.card P = 3 * Nat.card B) : K = B ∨ K = P := by
  have h1 : Nat.card B ∣ Nat.card K := Subgroup.card_dvd_of_le hBK
  have h2 : Nat.card K ∣ Nat.card P := Subgroup.card_dvd_of_le hKP
  have hBpos : 0 < Nat.card B := Nat.card_pos
  obtain ⟨d, hd⟩ := h1
  have hd3 : d ∣ 3 := by
    rw [hcard, hd, mul_comm 3] at h2
    exact Nat.dvd_of_mul_dvd_mul_left hBpos h2
  rcases (Nat.dvd_prime Nat.prime_three).1 hd3 with h | h
  · left
    subst h
    exact (Subgroup.eq_of_le_of_card_ge hBK (by rw [hd]; omega)).symm
  · right
    subst h
    exact Subgroup.eq_of_le_of_card_ge hKP (by rw [hcard, hd]; omega)

theorem exists_mem_notMem_finset [Finite G] (P : Subgroup G) (s : Finset G)
    (h : s.card < Nat.card ↥P) : ∃ k ∈ P, k ∉ s := by
  obtain ⟨e, he, hes⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (s := (s : Set G))
    (t := (P : Set G)) (by rwa [Set.ncard_coe_finset, ← Nat.card_coe_set_eq])
  exact ⟨e, he, by simpa using hes⟩

end

section

variable {G : Type} [Group G] [Finite G]

theorem card_lt_of_ne_top {Y : Subgroup G} (hY : Y ≠ ⊤) : Nat.card ↥Y < Nat.card G :=
  not_le.mp fun h => hY (Subgroup.eq_top_of_le_card Y h)

omit [Finite G] in
theorem card_sup_mul_card_inf_of_normal (A L : Subgroup G) [L.Normal] :
    Nat.card (A ⊔ L : Subgroup G) * Nat.card (A ⊓ L : Subgroup G) = Nat.card A * Nat.card L := by
  have h1 := Subgroup.relIndex_mul_card (H := L) (K := A ⊔ L)
  have h2 := Subgroup.relIndex_mul_card (H := L) (K := A)
  rw [Subgroup.relIndex_sup_right, inf_of_le_left (le_sup_right : L ≤ A ⊔ L)] at h1
  rw [inf_comm] at h2
  rw [← h1, ← h2]
  ring

theorem comm_mem_of_card {U W : Subgroup G} (hUW : U ≤ W) (hcard : Nat.card W = 2 * Nat.card U)
    {s : G} (hsU : s ∈ Subgroup.normalizer (U : Set G)) (hsW : s ∈ Subgroup.normalizer (W : Set G))
    {z : G} (hz : z ∈ W) : s * z * s⁻¹ * z⁻¹ ∈ U := by
  have hidx : (U.subgroupOf W).index = 2 := by
    have h1 := (U.subgroupOf W).card_mul_index
    have h2 : Nat.card (U.subgroupOf W) = Nat.card U :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUW).toEquiv
    rw [h2, hcard] at h1
    have hpos : 0 < Nat.card U := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans (mul_comm 2 _))
  obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff.mp hidx
  have hmem : ∀ x : G, x ∈ W → (x * (a : G) ∈ U ↔ x ∉ U) := by
    intro x hx
    have := xor_iff_iff_not.mp (ha ⟨x, hx⟩)
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul] using this
  have hsz : s * z * s⁻¹ ∈ W := (Subgroup.mem_normalizer_iff.mp hsW z).mp hz
  by_cases hzU : z ∈ U
  · have : s * z * s⁻¹ ∈ U := (Subgroup.mem_normalizer_iff.mp hsU z).mp hzU
    exact U.mul_mem this (U.inv_mem hzU)
  · have hsU' : s * z * s⁻¹ ∉ U := fun h => hzU ((Subgroup.mem_normalizer_iff.mp hsU z).mpr h)
    have h1 : z * (a : G) ∈ U := (hmem z hz).mpr hzU
    have h2 : s * z * s⁻¹ * (a : G) ∈ U := (hmem _ hsz).mpr hsU'
    have h3 := U.mul_mem h2 (U.inv_mem h1)
    have e : s * z * s⁻¹ * (a : G) * (z * (a : G))⁻¹ = s * z * s⁻¹ * z⁻¹ := by group
    rwa [e] at h3

omit [Finite G] in
theorem coprime_ker_subtype (L : Subgroup G) (A : Subgroup ↥L) :
    Nat.Coprime 3 (Nat.card ↥(A ⊓ (L.subtype).ker)) := by
  rw [Subgroup.ker_subtype, inf_bot_eq, Subgroup.card_bot]; exact Nat.coprime_one_right _

omit [Finite G] in
theorem eq_one_of_pow_three_pow {N : Subgroup G} (hN : Nat.Coprime 3 (Nat.card N))
    {x : G} (hx : x ∈ N) {k : ℕ} (hk : x ^ 3 ^ k = 1) : x = 1 := by
  have h1 : orderOf x ∣ Nat.card N := Subgroup.orderOf_dvd_natCard N hx
  have h2 : orderOf x ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h3 : Nat.Coprime (orderOf x) (Nat.card N) :=
    Nat.Coprime.coprime_dvd_left h2 (Nat.Coprime.pow_left k hN)
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd h3 h1)

omit [Finite G] in
theorem exists_mem_ne_ne {Z : Subgroup G} (hZcard : Nat.card Z = 4) (z : G) :
    ∃ u ∈ Z, u ≠ 1 ∧ u ≠ z := by
  by_contra h
  push Not at h
  have hsub : (Z : Set G) ⊆ {1, z} := by
    intro w hw
    by_cases hw1 : w = 1
    · simp [hw1]
    · simp [h w hw hw1]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hZ' : (Z : Set G).ncard = 4 := by rw [← Nat.card_coe_set_eq]; exact hZcard
  rw [hZ'] at hle
  have h2 : ({1, z} : Set G).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  omega

theorem extq_card_sup_le {N H : Subgroup G} (hH : H ≤ Subgroup.normalizer (N : Set G)) :
    Nat.card ↥(N ⊔ H) ≤ Nat.card N * Nat.card H := by
  have hs := Subgroup.coe_mul_of_right_le_normalizer_left N H hH
  let f : N × H → ↥(N ⊔ H) := fun p => ⟨p.1 * p.2, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
  have hf : Function.Surjective f := by
    intro x
    have hx := x.2
    rw [← SetLike.mem_coe, hs] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  calc Nat.card ↥(N ⊔ H) ≤ Nat.card (N × H) := Nat.card_le_card_of_surjective f hf
    _ = Nat.card N * Nat.card H := Nat.card_prod _ _

end

section

variable {G : Type} [Group G] [Finite G] {A : Subgroup G} {L : Subgroup G}

omit [Finite G] in
theorem three_dvd_card_L (h9 : Nat.card (A ⊓ L : Subgroup G) = 9) : 3 ∣ Nat.card L := by
  have := Subgroup.card_dvd_of_le (inf_le_right : A ⊓ L ≤ L)
  rw [h9] at this
  exact (by norm_num : 3 ∣ 9).trans this

end

section

variable {M : Type*} [Group M] {N : Subgroup M}

theorem card_map_subtype (X : Subgroup N) : Nat.card (X.map N.subtype) = Nat.card X :=
  Subgroup.card_map_of_injective N.subtype_injective

end

section

variable {P : Type*} [Group P]

theorem exists_ne_one_of_card_two {X : Subgroup P} (h : Nat.card X = 2) : ∃ u ∈ X, u ≠ 1 := by
  obtain ⟨w, hw⟩ := (Nat.card_eq_two_iff' (1 : X)).mp h
  exact ⟨w, w.2, fun h1 => hw.1 (Subtype.ext h1)⟩

end

section

variable {Q : Type} [Group Q]

end

section

variable {Q : Type} [Group Q] [Finite Q]

theorem sq_eq_one_of_natCard_le_two {W : Subgroup Q} (hW : Nat.card W ≤ 2) {u : Q} (hu : u ∈ W) :
    u * u = 1 := by
  have h1 : orderOf u ∣ Nat.card W := Subgroup.orderOf_dvd_natCard W hu
  have h2 : 0 < Nat.card W := Nat.card_pos
  have h3 : orderOf u ∣ 2 := by
    interval_cases hc : Nat.card W
    · exact h1.trans (by norm_num)
    · exact h1
  have := orderOf_dvd_iff_pow_eq_one.mp h3
  simpa [pow_two] using this

end

section

variable {R : Type} {R' : Type} [Group R] [Group R']

theorem card_map_mulAut_congr (e : R ≃* R') (E : Subgroup (MulAut R)) :
    Nat.card (E.map (MulAut.congr e).toMonoidHom) = Nat.card E :=
  Subgroup.card_map_of_injective (MulAut.congr e).injective

end

section

variable {S : Type} [Group S] [Finite S]

theorem exists_ne_one_pow_three {E : Subgroup S} (hE3 : ∀ a ∈ E, a ^ 3 = 1)
    (hE9 : Nat.card E = 9) : ∃ k ∈ E, k ≠ 1 ∧ k ^ 3 = 1 := by
  have : Nontrivial E := by
    rw [← Finite.one_lt_card_iff_nontrivial, hE9]
    norm_num
  obtain ⟨k, hk⟩ := exists_ne (1 : E)
  exact ⟨k, k.2, fun h => hk (Subtype.ext h), hE3 k k.2⟩

end

section

variable {V : Type} [CommGroup V]

end

section

variable {W : Type*} [CommGroup W] [Finite W]

omit [Finite W] in
theorem card_sup_of_inf {A B : Subgroup W} (h : A ⊓ B = ⊥) :
    Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  rw [← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun p : ↥A × ↥B => (⟨p.1 * p.2,
    Subgroup.mul_mem_sup p.1.2 p.2.2⟩ : ↥(A ⊔ B))) ⟨?_, ?_⟩)
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ he
    have e : a * b = a' * b' := congrArg Subtype.val he
    have hm : a'⁻¹ * a ∈ A ⊓ B := by
      refine ⟨A.mul_mem (A.inv_mem ha') ha, ?_⟩
      have : a'⁻¹ * a = b' * b⁻¹ := by
        calc a'⁻¹ * a = a'⁻¹ * (a * b) * b⁻¹ := by group
          _ = a'⁻¹ * (a' * b') * b⁻¹ := by rw [e]
          _ = b' * b⁻¹ := by group
      rw [this]
      exact B.mul_mem hb' (B.inv_mem hb)
    rw [h, Subgroup.mem_bot, inv_mul_eq_one] at hm
    subst hm
    have hbb : b = b' := mul_left_cancel e
    subst hbb
    rfl
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 hx
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩

end

section

variable {X : Type*} [Group X]

theorem eq_one_of_mem_of_pow_three_pow {N : Subgroup X} [Finite N]
    (hN : ¬ 3 ∣ Nat.card N) {x : X} (hx : x ∈ N) {k : ℕ} (hk : x ^ 3 ^ k = 1) : x = 1 := by
  have h1 : orderOf x ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h2 : orderOf x ∣ Nat.card N := Subgroup.orderOf_dvd_natCard N hx
  have hcop : Nat.Coprime (3 ^ k) (Nat.card N) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hN)
  have h3 : orderOf x ∣ 1 := by
    rw [← Nat.Coprime.gcd_eq_one hcop]
    exact Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

end

section

variable {X : Type} [Group X]

theorem eq_one_of_pow_three_of_coprime {N : Subgroup X} [Finite N]
    (hN : Nat.Coprime 3 (Nat.card N)) {x : X} (hx : x ∈ N) (h3 : x ^ 3 = 1) : x = 1 := by
  have h1 : orderOf (⟨x, hx⟩ : N) ∣ 3 :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using h3))
  have h2 : orderOf (⟨x, hx⟩ : N) ∣ Nat.card N := orderOf_dvd_natCard _
  have h := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hN) h2
  exact congrArg Subtype.val (orderOf_eq_one_iff.mp h)

end

section

variable {X : Type} [Group X] [Finite X]

end

section

variable {Y : Type} [Group Y] [Finite Y]

theorem card_mul_le_of_inf_bot {N A B : Subgroup Y} (hA : A ≤ N) (hB : B ≤ N) (hAB : A ⊓ B = ⊥) :
    Nat.card A * Nat.card B ≤ Nat.card N := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun ab => (⟨ab.1 * ab.2, N.mul_mem (hA ab.1.2) (hB ab.2.2)⟩ : N)) ?_
  rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h
  have h1 : a₁ * b₁ = a₂ * b₂ := congrArg Subtype.val h
  have h2 : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
    calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
      _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [h1]
      _ = b₂ * b₁⁻¹ := by group
  have h3 : a₂⁻¹ * a₁ ∈ A ⊓ B :=
    ⟨A.mul_mem (A.inv_mem ha₂) ha₁, h2 ▸ B.mul_mem hb₂ (B.inv_mem hb₁)⟩
  rw [hAB, Subgroup.mem_bot, inv_mul_eq_one] at h3
  subst h3
  have hb : b₁ = b₂ := mul_left_cancel h1
  subst hb
  rfl

end

section

variable {Γ : Type u} [Group Γ]

theorem natCard_subgroupOf_eq_natCard_of_le {X H : Subgroup Γ} (h : X ≤ H) :
    Nat.card (X.subgroupOf H) = Nat.card X :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv

end

section

theorem a10k_card_map_of_injOn {G N : Type*} [Group G] [Group N] (T : Subgroup G)
    (f : G →* N) (hinj : ∀ a ∈ T, ∀ b ∈ T, f a = f b → a = b) :
    Nat.card (T.map f) = Nat.card T := by
  have hinj' : Set.InjOn f (T : Set G) := by
    intro a ha b hb hab
    exact hinj a ha b hb hab
  have h := Nat.card_image_of_injOn hinj'
  rw [← Subgroup.coe_map] at h
  exact h

theorem bar_exists_involution {G : Type} [Group G] [Finite G] {K :
    Subgroup G}
    (hK : Even (Nat.card K)) : ∃ i ∈ K, i ^ 2 = 1 ∧ i ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ↥K) 2 (even_iff_two_dvd.1 hK)
  have hx' : orderOf (x : G) = 2 := by rw [Subgroup.orderOf_coe, hx]
  refine ⟨x, x.2, ?_, ?_⟩
  · have := pow_orderOf_eq_one (x : G)
    rwa [hx'] at this
  · intro h1
    rw [h1, orderOf_one] at hx'
    omega

theorem burnsideF4c_card_le_two_mul {G : Type*} [Group G] (U R : Subgroup G) (ρ : G)
    (hcov : ∀ g : G, g ∈ R ∨ g * ρ ∈ R) [Finite U] :
    Nat.card U ≤ 2 * Nat.card ↥(R ⊓ U) := by
  have hdvd : R.relIndex U ∣ 2 := by
    rw [Subgroup.relIndex_dvd_two_iff]
    by_cases hU : U ≤ R
    · exact ⟨1, U.one_mem, fun b hb => Or.inr (hU hb)⟩
    · obtain ⟨a₀, ha₀U, ha₀R⟩ := not_le_iff_exists_mem_notMem.1 hU
      refine ⟨a₀⁻¹, U.inv_mem ha₀U, fun b hb => ?_⟩
      by_cases hbR : b ∈ R
      · exact Or.inr hbR
      · refine Or.inl ?_
        have h1 : b * ρ ∈ R := (hcov b).resolve_left hbR
        have h2 : a₀ * ρ ∈ R := (hcov a₀).resolve_left ha₀R
        have := R.mul_mem h1 (R.inv_mem h2)
        simpa [mul_assoc] using this
  have hle : R.relIndex U ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hmul := Subgroup.relIndex_mul_card (H := R) (K := U)
  calc Nat.card U = R.relIndex U * Nat.card ↥(R ⊓ U) := hmul.symm
    _ ≤ 2 * Nat.card ↥(R ⊓ U) := Nat.mul_le_mul_right _ hle

theorem card_closure_pair_map {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (a b : G) :
    Nat.card (Subgroup.closure ({f a, f b} : Set H)) = Nat.card (Subgroup.closure ({a, b} : Set G)) := by
  have : Subgroup.closure ({f a, f b} : Set H) = (Subgroup.closure ({a, b} : Set G)).map f := by
    rw [MonoidHom.map_closure, Set.image_pair]
  rw [this, Subgroup.card_map_of_injective hf]

theorem card_comap_eq_mul_ker {G N : Type*} [Group G] [Finite G] [Group N] (f : G →* N)
    {E : Subgroup N} (hE : E ≤ f.range) :
    Nat.card (E.comap f) = Nat.card E * Nat.card f.ker := by
  let g : ↥(E.comap f) →* ↥E := (f.domRestrict (E.comap f)).codRestrict E fun x => x.2
  have hg : Function.Surjective g := by
    rintro ⟨e, he⟩
    obtain ⟨x, hx⟩ := hE he
    exact ⟨⟨x, by rw [Subgroup.mem_comap, hx]; exact he⟩, Subtype.ext hx⟩
  have hle : f.ker ≤ E.comap f := fun x hx => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
    exact E.one_mem
  have hk : g.ker = f.ker.subgroupOf (E.comap f) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, ← Subtype.val_inj]
    rfl
  have hcard := Subgroup.card_ker_mul_card_range g
  rw [MonoidHom.range_eq_top.mpr hg, Subgroup.card_top, hk,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at hcard
  rw [← hcard, mul_comm]

theorem card_dvd_card_range_of_ker_le {W S Λ : Type*} [Group W] [Group S] [Group Λ]
    (ρ : W →* Λ) (ψ : W →* S) (hψ : Function.Surjective ψ) (hker : ρ.ker ≤ ψ.ker) :
    Nat.card S ∣ Nat.card ρ.range := by
  have h1 := Subgroup.index_ker ψ
  have h2 := Subgroup.index_ker ρ
  rw [MonoidHom.range_eq_top_of_surjective ψ hψ, Subgroup.card_top] at h1
  rw [← h1, ← h2]
  exact Subgroup.index_dvd_of_le hker

theorem card_eq_length8 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {H : Subgroup G}
    {l : List G} (hl : ∀ x, x ∈ H ↔ x ∈ l) (hnd : l.Nodup) : Nat.card H = l.length := by
  have e : ↥H ≃ ↥(l.toFinset) := Equiv.subtypeEquivRight fun x => by rw [hl, List.mem_toFinset]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup hnd]

theorem card_eq_two_of_forall_eq {X : Type*} [Group X] (H : Subgroup X) (a : X)
    (ha : a ≠ 1) (haH : a ∈ H) (h : ∀ x ∈ H, x = 1 ∨ x = a) : Nat.card H = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, ⟨a, haH⟩, fun h1 => ha (congrArg Subtype.val h1).symm, ?_⟩
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases h x x.2 with h1 | h1
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Subtype.ext h1)

theorem card_fixedPoints_map_congr {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (D : Subgroup (MulAut X)) :
    Nat.card {y : Y // ∀ d ∈ D.map (MulAut.congr e).toMonoidHom, d y = y} =
      Nat.card {x : X // ∀ d ∈ D, d x = x} := by
  refine Nat.card_congr
    { toFun := fun y => ⟨e.symm y.1, fun d hd => ?_⟩
      invFun := fun x => ⟨e x.1, fun d hd => ?_⟩
      left_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1) }
  · have h : e (d (e.symm y.1)) = y.1 := y.2 _ ⟨d, hd, rfl⟩
    simpa using congrArg e.symm h
  · obtain ⟨d, hd, rfl⟩ := hd
    change e (d (e.symm (e x.1))) = e x.1
    rw [e.symm_apply_apply, x.2 d hd]

theorem card_map_mul_card_ker_subgroupOf {X Y : Type*} [Group X] [Group Y] [Finite X]
    (f : X →* Y) (H : Subgroup X) :
    Nat.card (H.map f) * Nat.card (f.ker.subgroupOf H) = Nat.card H := by
  have h1 := Subgroup.card_mul_index (f.comp H.subtype).ker
  rw [Subgroup.index_ker, MonoidHom.range_comp, Subgroup.range_subtype] at h1
  rw [mul_comm, ← h1]
  rfl

theorem card_mul_card_range_dvd_of_le_ker {G : Type*} [Group G] (N X : Subgroup G)
    {α : Type*} (ρ : N →* Equiv.Perm α) (hXN : X ≤ N) (hX : X.subgroupOf N ≤ ρ.ker) :
    Nat.card X * Nat.card ρ.range ∣ Nat.card N := by
  have hdvd : Nat.card (X.subgroupOf N) ∣ Nat.card ρ.ker := Subgroup.card_dvd_of_le hX
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hXN).toEquiv] at hdvd
  rw [← Subgroup.card_ker_mul_card_range ρ]
  exact mul_dvd_mul_right hdvd _

open scoped Pointwise in
theorem card_ne_one_of_ne_bot_local
    {G : Type u} [Group G] [Finite G]
    (X : Subgroup G) (hXne : X ≠ ⊥) : Nat.card X ≠ 1 := by
  intro hcard
  exact hXne (Subgroup.eq_bot_of_card_eq X hcard)

theorem card_product_mul_card_intersection {G : Type*} [Group G] (H K : Subgroup G)
    (h : H ≤ Subgroup.normalizer (K : Set G)) :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  have : (K.subgroupOf H).Normal := Subgroup.normal_subgroupOf_of_le_normalizer h
  have : (K.subgroupOf (H ⊔ K)).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
  have quotient_card := Nat.card_congr
    (QuotientGroup.quotientInfEquivProdNormalizerQuotient H K h).toEquiv
  have first_card := (K.subgroupOf H).card_mul_index
  have product_card := (K.subgroupOf (H ⊔ K)).card_mul_index
  rw [Subgroup.index_eq_card] at first_card
  rw [Subgroup.index_eq_card,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show K ≤ H ⊔ K from le_sup_right)).toEquiv,
    ← quotient_card] at product_card
  rw [← product_card]
  have hinter : Nat.card (K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
    rw [← Subgroup.inf_subgroupOf_left K H]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  calc
    Nat.card K * Nat.card (H ⧸ K.subgroupOf H) * Nat.card ↥(H ⊓ K) =
        Nat.card K * (Nat.card ↥(H ⊓ K) * Nat.card (H ⧸ K.subgroupOf H)) := by ac_rfl
    _ = Nat.card K * Nat.card H := by rw [← hinter, first_card]
    _ = Nat.card H * Nat.card K := mul_comm _ _

theorem card_range_eq {Γ : Type*} [Group Γ] {U L : Subgroup Γ} (hUL : U ≤ L) {H : Type*} [Group H]
    (φ : ↥L →* H) (hker : φ.ker = U.subgroupOf L) :
    Nat.card φ.range * Nat.card U = Nat.card L := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUL).toEquiv] at h1
  exact h1.symm

lemma card_subgroup_pi {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Group (A i)]
    (H : ∀ i, Subgroup (A i)) :
    Nat.card ↥(Subgroup.pi Set.univ H) = ∏ i, Nat.card ↥(H i) := by
  calc Nat.card ↥(Subgroup.pi Set.univ H)
      = Nat.card {f : ∀ i, A i // ∀ i, f i ∈ H i} :=
        Nat.card_congr (Equiv.subtypeEquivRight (fun f => by rw [Subgroup.mem_pi]; simp))
    _ = Nat.card (Π i, ↥(H i)) :=
        Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i z => z ∈ H i))
    _ = ∏ i, Nat.card ↥(H i) := Nat.card_pi

theorem card_sup_dvd_mul_of_commute {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : Nat.card ↥(A ⊔ B) ∣ Nat.card A * Nat.card B := by
  have hc : ∀ (a : ↥A) (b : ↥B), Commute (A.subtype a) (B.subtype b) :=
    fun a b => hAB a a.2 b b.2
  have hr : (MonoidHom.noncommCoprod A.subtype B.subtype hc).range = A ⊔ B := by
    have := MonoidHom.noncommCoprod_range A.subtype B.subtype hc
    rwa [Subgroup.range_subtype, Subgroup.range_subtype] at this
  rw [← hr, ← Nat.card_prod]
  exact Subgroup.card_range_dvd _

theorem card_toAddSubgroup_eq {A : Type} [AddGroup A] (S : Subgroup (Multiplicative A)) :
    Nat.card (Subgroup.toAddSubgroup' S) = Nat.card S := by
  refine Nat.card_congr
    { toFun := fun x => ⟨Multiplicative.ofAdd (x : A), (Subgroup.mem_toAddSubgroup' S _).1 x.2⟩
      invFun := fun y => ⟨Multiplicative.toAdd (y : Multiplicative A),
        (Subgroup.mem_toAddSubgroup' S _).2 (by simp)⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }

/-- In a subgroup of order two, every nonidentity element is the same. -/
lemma eq_of_mem_card_two {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) (hA : Nat.card ↥A = 2)
    {a b : G} (ha : a ∈ A) (hb : b ∈ A) (hane : a ≠ 1) (hbne : b ≠ 1) :
    a = b := by
  classical
  have hle : Subgroup.zpowers a ≤ A := by
    intro x hx
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, rfl⟩
    exact A.zpow_mem ha n
  have hord2 : orderOf a = 2 := by
    have hdvd := Subgroup.orderOf_dvd_natCard A ha
    rw [hA] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exfalso
      exact hane (orderOf_eq_one_iff.mp h1)
    · exact h2
  have hgen : Subgroup.zpowers a = A := by
    apply Subgroup.eq_of_le_of_card_ge (H := Subgroup.zpowers a) (K := A) hle
    rw [Nat.card_zpowers, hord2, hA]
  have hbzp : b ∈ Subgroup.zpowers a := by
    rw [hgen]
    exact hb
  rcases (Subgroup.mem_zpowers_iff).mp hbzp with ⟨n, hbn⟩
  have hnmod : n % (2 : ℤ) = 1 := by
    by_contra hn0
    have hn0' : n % (2 : ℤ) = 0 := by
      have hlt : n % (2 : ℤ) < 2 :=
        Int.emod_lt_of_pos n (by norm_num : 0 < (2 : ℤ))
      have hge : 0 ≤ n % (2 : ℤ) :=
        Int.emod_nonneg n (by norm_num : (2 : ℤ) ≠ 0)
      omega
    have h1 : a ^ n = 1 := by
      rw [← zpow_mod_orderOf a n, hord2]
      change a ^ (n % (2 : ℤ)) = 1
      rw [hn0']
      simp
    apply hbne
    calc
      b = a ^ n := hbn.symm
      _ = 1 := h1
  calc
    a = a ^ n := by
      rw [← zpow_mod_orderOf a n]
      norm_num [hord2, hnmod]
    _ = b := hbn

theorem eq_of_mem_of_card_dvd_two {G : Type*} [Group G] {Z : Subgroup G} (hZ : Nat.card Z ∣ 2) {a b : G}
    (ha : a ∈ Z) (hb : b ∈ Z) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  rcases (Nat.dvd_prime Nat.prime_two).1 hZ with h1 | h2
  · obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 h1
    exact absurd (congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : Z) 1)) ha1
  · obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : Z)).1 h2
    have e1 := hy ⟨a, ha⟩ (fun h => ha1 (congrArg Subtype.val h))
    have e2 := hy ⟨b, hb⟩ (fun h => hb1 (congrArg Subtype.val h))
    exact congrArg Subtype.val (e1.trans e2.symm)

theorem eq_one_of_fixed_displacement
    {G : Type*} [Group G] (N : Subgroup G) [Finite N]
    (a : MulAut G) (k : ℕ) (hak : a ^ k = 1)
    (hcop : k.Coprime (Nat.card N))
    (hfix : ∀ z ∈ N, a z = z)
    (hdisp : ∀ x : G, x⁻¹ * a x ∈ N) : a = 1 := by
  apply MulEquiv.ext
  intro x
  let z := x⁻¹ * a x
  have hzN : z ∈ N := hdisp x
  have hz : a z = z := hfix z hzN
  have hx : a x = x * z := by simp [z]
  have hi (n : ℕ) : (a ^ n) x = x * z ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',MulAut.mul_apply,ih,map_mul,map_pow,hz,hx,mul_assoc,← pow_succ']
  have hzk : z ^ k = 1 := by
    apply mul_left_cancel (a := x)
    rw [← hi,hak]
    simp
  have hzk' : (⟨z,hzN⟩ : N) ^ k = 1 := Subtype.ext hzk
  have hzOne : (⟨z,hzN⟩ : N) = 1 :=
    (pow_eq_one_iff_of_coprime hcop).mp ⟨hzk',pow_card_eq_one'⟩
  have hzVal : z = 1 := congrArg Subtype.val hzOne
  simpa only [hzVal,mul_one,MulAut.one_apply] using hx

theorem eq_one_of_mem_odd_subgroup_of_sq_eq_one
    {G : Type*} [Group G] [Finite G] {D : Subgroup G}
    (hDodd : Odd (Nat.card D)) {x : G} (hxD : x ∈ D)
    (hx2 : x ^ 2 = 1) :
    x = 1 := by
  let xd : D := ⟨x, hxD⟩
  have hxd2 : xd ^ 2 = 1 := by
    ext
    simpa [xd] using hx2
  have horder_two : orderOf xd ∣ 2 := orderOf_dvd_of_pow_eq_one hxd2
  have horder_card : orderOf xd ∣ Nat.card D := orderOf_dvd_natCard xd
  have hcop : Nat.Coprime (Nat.card D) 2 := hDodd.coprime_two_right
  have horder_one : orderOf xd = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop horder_card horder_two
  have hxd_one : xd = 1 := orderOf_eq_one_iff.mp horder_one
  simpa [xd] using congrArg Subtype.val hxd_one

open scoped commutatorElement in
open Subgroup in
theorem exists_elementary_sixteen {S : Type*} [Group S] {V₁ V₂ : Subgroup S}
    (h₁c : ∀ x ∈ V₁, ∀ y ∈ V₁, x * y = y * x) (h₂c : ∀ x ∈ V₂, ∀ y ∈ V₂, x * y = y * x)
    (h₁2 : ∀ x ∈ V₁, x ^ 2 = 1) (h₂2 : ∀ x ∈ V₂, x ^ 2 = 1) (h₁4 : Nat.card V₁ = 4)
    (h₂4 : Nat.card V₂ = 4) (h12 : ∀ x ∈ V₁, ∀ y ∈ V₂, x * y = y * x) (hinf : V₁ ⊓ V₂ = ⊥) :
    ∃ V : Subgroup S, (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) ∧ (∀ x ∈ V, x ^ 2 = 1) ∧
      Nat.card V = 16 := by
  have hcomm : ∀ (a : V₁) (b : V₂), Commute (V₁.subtype a) (V₂.subtype b) :=
    fun a b => h12 a a.2 b b.2
  set f : V₁ × V₂ →* S := V₁.subtype.noncommCoprod V₂.subtype hcomm with hf
  have hfapp : ∀ x : V₁ × V₂, f x = (x.1 : S) * (x.2 : S) := fun x => rfl
  have hinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨a, b⟩ hx
    rw [MonoidHom.mem_ker, hfapp] at hx
    have ha : (a : S) = (b : S)⁻¹ := eq_inv_of_mul_eq_one_left hx
    have hab : (a : S) ∈ V₁ ⊓ V₂ := ⟨a.2, ha ▸ V₂.inv_mem b.2⟩
    rw [hinf, mem_bot] at hab
    have hb : (b : S) = 1 := by rw [hab] at ha; exact inv_eq_one.mp ha.symm
    exact mem_bot.mpr (Prod.ext (Subtype.ext hab) (Subtype.ext hb))
  have hfc : ∀ x y : V₁ × V₂, f x * f y = f y * f x := by
    intro x y
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext (Subtype.ext (h₁c _ x.1.2 _ y.1.2)) (Subtype.ext (h₂c _ x.2.2 _ y.2.2))
  refine ⟨f.range, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hfc x y
  · rintro _ ⟨x, rfl⟩
    rw [← map_pow]
    have : x ^ 2 = 1 := Prod.ext (Subtype.ext (h₁2 _ x.1.2)) (Subtype.ext (h₂2 _ x.2.2))
    rw [this, map_one]
  · rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm, Nat.card_prod, h₁4, h₂4]

open Subgroup in
theorem exists_maximal_of_mulEquiv {A A' : Type*} [Group A] [Group A'] {n : ℕ}
    (e : A ≃* A') (h : ∃ R : Subgroup A, Nat.card R = n ∧ ∀ Y : Subgroup A, R ≤ Y → Y = R ∨ Y = ⊤) :
    ∃ R : Subgroup A', Nat.card R = n ∧ ∀ Y : Subgroup A', R ≤ Y → Y = R ∨ Y = ⊤ := by
  obtain ⟨R, hRc, hRmax⟩ := h
  refine ⟨R.map e.toMonoidHom, by rw [card_map_of_injective e.injective, hRc], fun Y hY => ?_⟩
  have hY' : R ≤ Y.map e.symm.toMonoidHom := fun r hr => ⟨e r, hY ⟨r, hr, rfl⟩, by simp⟩
  rcases hRmax _ hY' with h1 | h1
  · left
    rw [← h1, map_map]
    convert (map_id Y).symm
    ext x
    simp
  · right
    rw [eq_top_iff]
    intro x _
    have : e.symm x ∈ Y.map e.symm.toMonoidHom := h1 ▸ mem_top _
    obtain ⟨y, hy, hyx⟩ := this
    rwa [show y = x from e.symm.injective hyx] at hy

theorem exists_ne_of_two_lt_card {Y : Type*} [Group Y] [Finite Y] {N : Subgroup Y}
    (a : Y) (h : 2 < Nat.card N) : ∃ x ∈ N, x ≠ 1 ∧ x ≠ a := by
  by_contra hall
  push Not at hall
  have hsub : (N : Set Y) ⊆ {1, a} := by
    intro x hx
    by_cases hx1 : x = 1
    · exact Or.inl hx1
    · exact Or.inr (hall x hx hx1)
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq] at h
  have h2 : ({1, a} : Set Y).ncard ≤ 2 := by
    have := Set.ncard_insert_le 1 ({a} : Set Y)
    rwa [Set.ncard_singleton] at this
  omega

theorem exists_ne_one_T3J3 {G : Type} [Group G] [Finite G] {K : Subgroup G}
    (h : 2 ≤ Nat.card ↥K) : ∃ a ∈ K, a ≠ 1 := by
  have hnt : Nontrivial ↥K := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨⟨a, ha⟩, hne⟩ := exists_ne (1 : ↥K)
  exact ⟨a, ha, fun h1 => hne (Subtype.ext h1)⟩

theorem exists_ne_one_of_two_lt {J : Type} [Group J] {B : Subgroup J} [Finite B]
    (h : 2 < Nat.card ↥B) : ∃ t ∈ B, ∃ u ∈ B, t ≠ 1 ∧ u ≠ 1 ∧ t ≠ u := by
  have := Fintype.ofFinite ↥B
  have h' : 2 < Fintype.card ↥B := by rwa [Fintype.card_eq_nat_card]
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 h'
  by_cases ha : a = 1
  · exact ⟨b, b.2, c, c.2, fun h => hab (ha.trans (Subtype.ext h.symm)),
      fun h => hac (ha.trans (Subtype.ext h.symm)), fun h => hbc (Subtype.ext h)⟩
  · by_cases hb : b = 1
    · exact ⟨a, a.2, c, c.2, fun h => ha (Subtype.ext h),
        fun h => hbc (hb.trans (Subtype.ext h.symm)), fun h => hac (Subtype.ext h)⟩
    · exact ⟨a, a.2, b, b.2, fun h => ha (Subtype.ext h), fun h => hb (Subtype.ext h),
        fun h => hab (Subtype.ext h)⟩

theorem exists_not_mem_of_card_lt {G : Type*} [Group G] [Finite G]
    {E H : Subgroup G} (h : Nat.card H < Nat.card E) : ∃ a ∈ E, a ∉ H := by
  by_contra hcon
  have hle : E ≤ H := fun a ha => by
    by_contra haH
    exact hcon ⟨a, ha, haH⟩
  exact absurd (Subgroup.card_le_of_le hle) (not_le.2 h)

theorem exists_section_of_coprime {R H : Type*} [Group R] [Group H] [Finite R]
    (ρ : R →* H) (hρ : Function.Surjective ρ)
    (hcop : Nat.Coprime (Nat.card ρ.ker) (Nat.card H)) :
    ∃ s : H →* R, ∀ x, ρ (s x) = x := by
  have hidx : ρ.ker.index = Nat.card H := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hρ, Subgroup.card_top]
  obtain ⟨C, hC⟩ :=
    Subgroup.exists_right_complement'_of_coprime (N := ρ.ker) (by rw [hidx]; exact hcop)
  let φ : C →* H := ρ.comp C.subtype
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro c hc
    exact Subtype.ext (Subgroup.disjoint_def.mp hC.disjoint hc c.2)
  have hsurj : Function.Surjective φ := by
    intro h
    obtain ⟨r, rfl⟩ := hρ h
    obtain ⟨⟨⟨n, hn⟩, c⟩, hnc⟩ := hC.2 r
    refine ⟨c, ?_⟩
    have hn1 : ρ n = 1 := hn
    have : r = n * (c : R) := hnc.symm
    change ρ (c : R) = ρ r
    rw [this, map_mul, hn1, one_mul]
  let e : C ≃* H := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  refine ⟨C.subtype.comp e.symm.toMonoidHom, fun x => ?_⟩
  change φ (e.symm x) = x
  exact e.apply_symm_apply x

theorem fixed_mul_pow {H : Type*} [Group H] {N : Subgroup H} {σ : H →* H}
    (hσ : ∀ g, σ (σ g) = g) {k : ℕ} (hk : Nat.card N = 2 * k + 1) {g : H}
    (hg : g⁻¹ * σ g ∈ N) :
    σ (g * (g⁻¹ * σ g) ^ (k + 1)) = g * (g⁻¹ * σ g) ^ (k + 1) := by
  have hnN : (g⁻¹ * σ g) ^ (2 * k + 1) = 1 := by
    have h := pow_card_eq_one' (G := N) (x := ⟨g⁻¹ * σ g, hg⟩)
    rw [hk] at h
    simpa using congrArg Subtype.val h
  have hσn : σ (g⁻¹ * σ g) = (g⁻¹ * σ g)⁻¹ := by
    rw [map_mul, map_inv, hσ, mul_inv_rev, inv_inv]
  have hσg : σ g = g * (g⁻¹ * σ g) := by group
  generalize g⁻¹ * σ g = n at hnN hσn hσg ⊢
  have key : n ^ (k + 1) * n ^ (k + 1) = n := by
    rw [← pow_add, show k + 1 + (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, hnN, one_mul]
  rw [map_mul, map_pow, hσn, hσg, inv_pow, mul_assoc]
  congr 1
  rw [mul_inv_eq_iff_eq_mul]
  exact key.symm

theorem four_le_card_of_four_distinct {Y : Type*} [Group Y] [Finite Y] {V : Subgroup Y} {a b c e : Y} (ha : a ∈ V)
    (hb : b ∈ V) (hc : c ∈ V) (he : e ∈ V) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) : 4 ≤ Nat.card V := by
  classical
  let F : Finset Y := {a, b, c, e}
  have hF : F.card = 4 := by
    simp only [F]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbe]),
      Finset.card_insert_of_notMem (by simp [hce]), Finset.card_singleton]
  have hinj : Function.Injective (fun f : F => (⟨f.1, by
      rcases Finset.mem_insert.mp f.2 with h | h
      · rw [h]; exact ha
      rcases Finset.mem_insert.mp h with h | h
      · rw [h]; exact hb
      rcases Finset.mem_insert.mp h with h | h
      · rw [h]; exact hc
      rw [Finset.mem_singleton.mp h]; exact he⟩ : V)) := by
    intro f₁ f₂ hf
    have h1 := congrArg Subtype.val hf
    exact Subtype.ext h1
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_finsetCard, hF] at this

theorem ggK1Cs_ker_pow_eq_one {p : ℕ} {R L' : Type} [Group R] [Group L']
    (ψ : L' →* R) (hcop : (Nat.card ψ.ker).Coprime p)
    {x : L'} (hx : x ∈ ψ.ker) (hp : x ^ p = 1) : x = 1 := by
  have h1 : orderOf x ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hp
  have h2 : orderOf x ∣ Nat.card ψ.ker := Subgroup.orderOf_dvd_natCard ψ.ker hx
  have h3 : orderOf x ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd h2 h1
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

theorem hmem_eq_one_of_coprime_card
    {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) (hcoprime : Nat.Coprime (Nat.card A) (Nat.card B))
    {x : G} (hxA : x ∈ A) (hxB : x ∈ B) :
    x = 1 := by
  have horder_A : orderOf x ∣ Nat.card A := by
    simpa [Subgroup.orderOf_coe] using
      (orderOf_dvd_natCard (⟨x, hxA⟩ : A))
  have horder_B : orderOf x ∣ Nat.card B := by
    simpa [Subgroup.orderOf_coe] using
      (orderOf_dvd_natCard (⟨x, hxB⟩ : B))
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hcoprime horder_A horder_B)

theorem huppert_II_8_22_punctured_subgroup_card
    {G : Type*} [Group G] [Finite G] (A : Subgroup G) :
    Nat.card {x : A // (x : G) ≠ 1} = Nat.card A - 1 := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype {x : A // (x : G) ≠ 1} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp

theorem k330c_card_map_mul_card_subgroupOf_ker {G N : Type} [Group G] [Group N]
    (f : G →* N) (T : Subgroup G) :
    Nat.card (T.map f) * Nat.card ((f.ker).subgroupOf T) = Nat.card T := by
  have h := Subgroup.card_ker_mul_card_range (f.comp T.subtype)
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at h
  have hker : (f.comp T.subtype).ker = (f.ker).subgroupOf T := by
    ext x
    simp [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  rw [hker] at h
  rw [mul_comm] at h
  exact h

theorem kd291_card_sup_of_commute {G : Type*} [Group G] {A B : Subgroup G}
    (hdisj : A ⊓ B = ⊥) (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) :
    Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  have hc' : ∀ m : A, ∀ n : B, Commute (m : G) (n : G) := fun m n => hc m.1 m.2 n.1 n.2
  set f : A × B →* G := MonoidHom.noncommCoprod A.subtype B.subtype hc' with hf
  have hfval : ∀ x : A × B, f x = (x.1 : G) * (x.2 : G) := fun _ => rfl
  have hker : ∀ x : A × B, f x = 1 → x = 1 := by
    intro x hx
    have hmul : (x.1 : G) * (x.2 : G) = 1 := by rw [← hfval]; exact hx
    have h1 : (x.1 : G) = (x.2 : G)⁻¹ := by
      calc (x.1 : G) = (x.1 : G) * (x.2 : G) * (x.2 : G)⁻¹ := by group
        _ = 1 * (x.2 : G)⁻¹ := by rw [hmul]
        _ = (x.2 : G)⁻¹ := by rw [one_mul]
    have hB : (x.2 : G)⁻¹ ∈ B := inv_mem x.2.2
    have hxA : (x.1 : G) ∈ A ⊓ B := ⟨x.1.2, by rw [h1]; exact hB⟩
    rw [hdisj] at hxA
    have hx1 : (x.1 : G) = 1 := by simpa using hxA
    have hx2 : (x.2 : G) = 1 := by
      have h2 : (x.2 : G)⁻¹ = 1 := by rw [← h1, hx1]
      calc (x.2 : G) = ((x.2 : G)⁻¹)⁻¹ := (inv_inv _).symm
        _ = 1 := by rw [h2, inv_one]
    exact Prod.ext (Subtype.ext hx1) (Subtype.ext hx2)
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 : f (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy, mul_inv_cancel]
    have h2 := hker (x * y⁻¹) h1
    rwa [mul_inv_eq_one] at h2
  have hrange : f.range = A ⊔ B := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      rw [hfval]
      exact mul_mem (Subgroup.mem_sup_left x.1.2) (Subgroup.mem_sup_right x.2.2)
    · intro x hx
      exact ⟨(⟨x, hx⟩, 1), by rw [hfval]; simp⟩
    · intro y hy
      exact ⟨(1, ⟨y, hy⟩), by rw [hfval]; simp⟩
  let F : A × B → ↥(A ⊔ B) := fun x =>
    ⟨f x, by rw [← hrange]; exact MonoidHom.mem_range.2 ⟨x, rfl⟩⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x y h => hinj (congrArg Subtype.val h), ?_⟩
    intro z
    have hz : (z : G) ∈ f.range := by rw [hrange]; exact z.2
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod]

theorem ktw_card_comap {G Y : Type*} [Group G] [Group Y] (ι : G →* Y)
    (hι : Function.Injective ι) {H : Subgroup Y} (h : H ≤ ι.range) :
    Nat.card (H.comap ι) = Nat.card H := by
  rw [← Subgroup.card_map_of_injective hι (K := H.comap ι), Subgroup.map_comap_eq_self h]

theorem l2cr_su5t_card_map_mul_card_inf_ker {H K : Type*} [Group H] [Group K] [Finite H] (f : H →* K)
    (Y : Subgroup H) : Nat.card (Y.map f) * Nat.card (Y ⊓ f.ker : Subgroup H) = Nat.card Y := by
  set g : ↥Y →* K := f.comp Y.subtype with hg
  have h1 := Subgroup.card_ker_mul_card_range g
  have hrange : g.range = Y.map f := by
    rw [hg, MonoidHom.range_comp, Subgroup.range_subtype]
  have hker : Nat.card g.ker = Nat.card (Y ⊓ f.ker : Subgroup H) := by
    have : g.ker = f.ker.subgroupOf Y := rfl
    rw [this, ← Subgroup.card_map_of_injective Y.subtype_injective, Subgroup.subgroupOf_map_subtype,
      inf_comm]
  rw [hrange, hker, mul_comm] at h1
  exact h1

theorem ld_card_comap {J P : Type*} [Group J] [Finite J] [Group P]
    (π : J →* P) (hπ : Function.Surjective π) (U₀ : Subgroup P) :
    Nat.card (U₀.comap π) = Nat.card π.ker * Nat.card U₀ := by
  have : Finite P := Finite.of_surjective π hπ
  have h1 := Subgroup.card_mul_index (U₀.comap π)
  have h2 := Subgroup.card_mul_index U₀
  have h3 := Subgroup.card_ker_mul_card_of_surjective hπ
  have h4 := Subgroup.index_comap_of_surjective (H := U₀) hπ
  rw [h4] at h1
  have hpos : 0 < U₀.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h1, ← h3, ← h2]
  ring

theorem list_length_le_card {G : Type*} [Group G] (F : Subgroup G) [Finite F] (l : List G)
    (hl : l.Nodup) (hF : ∀ x ∈ l, x ∈ F) : l.length ≤ Nat.card F := by
  let f : Fin l.length → F := fun i => ⟨l.get i, hF _ (List.get_mem l i)⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact (List.nodup_iff_injective_get.1 hl) (congrArg Subtype.val hij)
  simpa using Nat.card_le_card_of_injective f hf

theorem lup10sc_card_comap_eq_card_mul_card_ker {L R : Type} [Group L] [Finite L] [Group R]
    (π : L →* R) (hπ : Function.Surjective π) (E : Subgroup R) :
    Nat.card (E.comap π) = Nat.card E * Nat.card π.ker := by
  let N : Subgroup L := E.comap π
  let Z : Subgroup L := π.ker
  have hZN : Z ≤ N := by
    intro z hz
    exact Subgroup.mem_comap.mpr (by rw [MonoidHom.mem_ker.mp hz]; exact E.one_mem)
  let f : N →* E :=
    { toFun := fun x => ⟨π x, x.2⟩
      map_one' := by ext; simp
      map_mul' := by intro x y; ext; simp }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hπ y.1
    refine ⟨⟨x, ?_⟩, ?_⟩
    · rw [Subgroup.mem_comap]; rw [hx]; exact y.2
    · ext; exact hx
  have hker : f.ker = Z.subgroupOf N := by
    ext x
    constructor
    · intro hx
      rw [Subgroup.mem_subgroupOf]
      have hx' : f x = 1 := MonoidHom.mem_ker.mp hx
      have hv : π (x : L) = 1 := by
        have := congrArg Subtype.val hx'
        simpa [f] using this
      exact MonoidHom.mem_ker.mpr hv
    · intro hx
      rw [MonoidHom.mem_ker]
      ext
      exact Subgroup.mem_subgroupOf.mp hx
  have hmap : Subgroup.map N.subtype (Z.subgroupOf N) = Z := by
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hZN]
  have hcardZ : Nat.card (Z.subgroupOf N) = Nat.card Z := by
    rw [← Subgroup.card_map_of_injective (K := Z.subgroupOf N) N.subtype_injective, hmap]
  calc
    Nat.card N = Nat.card f.ker * Nat.card E :=
      (Subgroup.card_ker_mul_card_of_surjective (f := f) hf).symm
    _ = Nat.card (Z.subgroupOf N) * Nat.card E := by rw [hker]
    _ = Nat.card Z * Nat.card E := by rw [hcardZ]
    _ = Nat.card E * Nat.card Z := Nat.mul_comm _ _

theorem mul_card_le_of_inv_mul_mem {G : Type*} [Group G] [Finite G] {H N : Subgroup G}
    (hNH : N ≤ H) {n : ℕ} (h : Fin n → G) (hh : ∀ i, h i ∈ H)
    (hinj : ∀ i j, (h i)⁻¹ * h j ∈ N → i = j) : n * Nat.card N ≤ Nat.card H := by
  let f : Fin n → ↥H ⧸ N.subgroupOf H := fun i => QuotientGroup.mk ⟨h i, hh i⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply hinj
    have h1 := QuotientGroup.eq.mp hij
    have h2 := Subgroup.mem_subgroupOf.mp h1
    simpa using h2
  have hn : n ≤ (N.subgroupOf H).index := by
    have := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_fin] at this
  have hNcard : Nat.card ↥(N.subgroupOf H) = Nat.card ↥N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNH).toEquiv
  have hci := Subgroup.card_mul_index (N.subgroupOf H)
  rw [hNcard] at hci
  rw [← hci, mul_comm]
  exact Nat.mul_le_mul_left _ hn

lemma natCard_ker_comp_of_surjective {G H K : Type*} [Group G] [Group H] [Group K] [Finite G]
    {f : G →* H} {g : H →* K} (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  have hH : Finite H := Finite.of_surjective f hf
  have hK : Finite K := Finite.of_surjective g hg
  have hgf : Function.Surjective (g.comp f) := by simpa using hg.comp hf
  have h1 := Subgroup.card_ker_mul_card_of_surjective (f := g.comp f) hgf
  have h2 := Subgroup.card_ker_mul_card_of_surjective (f := f) hf
  have h3 := Subgroup.card_ker_mul_card_of_surjective (f := g) hg
  have hKpos : 0 < Nat.card K := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_right hKpos ?_
  calc
    Nat.card (g.comp f).ker * Nat.card K = Nat.card G := h1
    _ = Nat.card f.ker * Nat.card H := h2.symm
    _ = Nat.card f.ker * (Nat.card g.ker * Nat.card K) := by rw [← h3]
    _ = (Nat.card f.ker * Nat.card g.ker) * Nat.card K := by ring

open scoped Pointwise in
open Subgroup in
theorem natCard_sup_of_disjoint {G : Type*} [Group G] [Finite G] (A C : Subgroup G)
    (hC : C ≤ normalizer (A : Set G)) (hAC : A ⊓ C = ⊥) :
    Nat.card ↥(A ⊔ C) = Nat.card A * Nat.card C := by
  classical
  have hset : ((A ⊔ C : Subgroup G) : Set G) = (A : Set G) * (C : Set G) :=
    Subgroup.coe_mul_of_right_le_normalizer_left A C hC
  let f : A × C → ↥(A ⊔ C) := fun ac => ⟨ac.1 * ac.2, by
    rw [← SetLike.mem_coe, hset]; exact Set.mul_mem_mul ac.1.2 ac.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, c⟩ ⟨a', c'⟩ h
      have h' : (a : G) * c = a' * c' := congrArg Subtype.val h
      have hx : (a' : G)⁻¹ * a = c' * (c : G)⁻¹ := by
        calc (a' : G)⁻¹ * a = (a' : G)⁻¹ * (a * c) * (c : G)⁻¹ := by group
          _ = c' * (c : G)⁻¹ := by rw [h']; group
      have hmem : (a' : G)⁻¹ * a ∈ A ⊓ C :=
        Subgroup.mem_inf.mpr ⟨A.mul_mem (A.inv_mem a'.2) a.2, hx ▸ C.mul_mem c'.2 (C.inv_mem c.2)⟩
      rw [hAC, Subgroup.mem_bot, inv_mul_eq_one] at hmem
      have hcc : (c : G) = c' := by
        rw [hmem] at h'
        exact mul_left_cancel h'
      exact Prod.ext (Subtype.ext hmem.symm) (Subtype.ext hcc)
    · rintro ⟨x, hx⟩
      rw [← SetLike.mem_coe, hset] at hx
      obtain ⟨a, ha, c, hc, rfl⟩ := hx
      exact ⟨(⟨a, ha⟩, ⟨c, hc⟩), rfl⟩
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

theorem ncard_setOf_mem_and {G : Type*} [Group G] (H : Subgroup G) (P : G → Prop) :
    {t | t ∈ H ∧ P t}.ncard = Nat.card {g : H // P g} := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ H) P).symm

theorem ne_bot_of_one_lt_card {G : Type*} [Group G] {X : Subgroup G} (h : 1 < Nat.card X) :
    X ≠ ⊥ := by
  rintro rfl
  rw [Subgroup.card_bot] at h
  exact lt_irrefl 1 h

theorem odd_card_of_no_inv {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (h : ∀ c ∈ H, c ^ 2 = 1 → c = 1) : Odd (Nat.card H) := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (even_iff_two_dvd.mp hodd)
  have hc2 : (c : G) ^ 2 = 1 := by
    rw [← Subgroup.coe_pow, ← hc, pow_orderOf_eq_one, Subgroup.coe_one]
  have h1 : c = 1 := Subtype.ext (h c c.2 hc2)
  rw [h1, orderOf_one] at hc
  norm_num at hc

theorem odd_subgroupOf {X : Type*} [Group X] (O Y : Subgroup X) (hO : Odd (Nat.card O)) :
    Odd (Nat.card (O.subgroupOf Y)) :=
  Odd.of_dvd_nat hO
    (Subgroup.card_comap_dvd_of_injective O Y.subtype (Subgroup.subtype_injective Y))

open scoped BigOperators in
theorem pf4_exists_ne_one_mem_of_natCard_ne_one_sec9
    {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (hH : Nat.card H ≠ 1) :
    ∃ x : G, x ∈ H ∧ x ≠ 1 := by
  have hH_ne_bot : H ≠ ⊥ := by
    intro hbot
    apply hH
    simp [hbot]
  rcases Subgroup.ne_bot_iff_exists_ne_one.mp hH_ne_bot with ⟨x, hx1⟩
  exact ⟨x, x.2, by simpa using hx1⟩

theorem s11y_card_closure_le_comm {X : Type*} [CommGroup X] {ι : Type*}
    (s : Finset ι) (f : ι → X) (hsq : ∀ i ∈ s, f i ^ 2 = 1) :
    Nat.card (Subgroup.closure (f '' (↑s : Set ι))) ≤ 2 ^ s.card := by
  have hset := Finset.closure_image_eq_image_powerset s f hsq
  have hmain : ((fun S : Finset ι => ∏ i ∈ S, f i) '' (↑s.powerset : Set (Finset ι))).ncard
      ≤ 2 ^ s.card := by
    calc ((fun S : Finset ι => ∏ i ∈ S, f i) '' (↑s.powerset : Set (Finset ι))).ncard
        ≤ ((↑s.powerset : Set (Finset ι))).ncard := Set.ncard_image_le s.powerset.finite_toSet
      _ = 2 ^ s.card := by rw [Set.ncard_coe_finset, Finset.card_powerset]
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hset]
  exact hmain

theorem s12_card_le_two_of_forall_eq {G : Type*} [Group G] [Finite G] (S : Subgroup G)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ 1 → b ≠ 1 → a = b) : Nat.card S ≤ 2 := by
  classical
  have := Nat.card_le_card_of_injective (fun a : S => decide ((a : G) ≠ 1)) fun a b hab => ?_
  · simpa using this
  · by_cases ha : (a : G) = 1
    · have hb : (b : G) = 1 := by
        by_contra hb
        simp [ha, hb] at hab
      exact Subtype.ext (ha.trans hb.symm)
    · have hb : (b : G) ≠ 1 := by
        intro hb
        simp [ha, hb] at hab
      exact Subtype.ext (h a a.2 b b.2 ha hb)

theorem s16h_H5E8_sq_eq_one_of_mem_of_card_le_two {W : Type} [Group W] [Finite W]
    {Z : Subgroup W} (hZ : Nat.card Z ≤ 2) {z : W} (hz : z ∈ Z) : z ^ 2 = 1 := by
  have : Nonempty Z := ⟨⟨z, hz⟩⟩
  have hpos : 1 ≤ Nat.card Z := Nat.card_pos
  have hcases : Nat.card Z = 1 ∨ Nat.card Z = 2 := by omega
  rcases hcases with h1 | h2
  · have hbot : Z = ⊥ := Subgroup.card_eq_one.mp h1
    rw [hbot] at hz
    rw [Subgroup.mem_bot.mp hz, one_pow]
  · have h := pow_card_eq_one' (x := (⟨z, hz⟩ : Z))
    rw [h2] at h
    exact congrArg Subtype.val h

lemma section13_odd_card_subgroup_of_odd_group
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hodd : Odd (Nat.card G)) :
    Odd (Nat.card H) :=
  Odd.of_dvd_nat hodd H.card_subgroup_dvd_card

lemma seven_eleven_small_eq_of_mem {G : Type} [Group G] {H : Subgroup G}
    (hH : Nat.card ↥H = 2) {e h : G} (he : e ∈ H) (he1 : e ≠ 1) (hh : h ∈ H) (hh1 : h ≠ 1) :
    h = e := by
  obtain ⟨y, -, hyuniq⟩ := (Nat.card_eq_two_iff' (1 : ↥H)).mp hH
  have he' : (⟨e, he⟩ : ↥H) = y := hyuniq _ (by simpa using he1)
  have hh' : (⟨h, hh⟩ : ↥H) = y := hyuniq _ (by simpa using hh1)
  exact Subtype.ext_iff.mp (hh'.trans he'.symm)

theorem square_mem_implies_mem {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (subgroup : Subgroup G) (member : G)
    (hsquare : member ^ 2 ∈ subgroup) : member ∈ subgroup := by
  let equivalence := powCoprime hodd.coprime_two_right
  have hrecover : equivalence.symm (member ^ 2) = member := by
    rw [← powCoprime_apply hodd.coprime_two_right member]
    exact equivalence.symm_apply_apply member
  rw [← hrecover, powCoprime_symm_apply]
  exact subgroup.zpow_mem hsquare _

theorem square_one_eq_one_of_mem_odd_subgroup
    {G : Type*} [Group G] [Finite G] (D : Subgroup G)
    (hDodd : Odd (Nat.card D)) {x : G} (hxD : x ∈ D) (hx2 : x ^ 2 = 1) :
    x = 1 := by
  by_contra hxne
  let xD : D := ⟨x, hxD⟩
  have hxD_sq : xD ^ 2 = 1 := by
    ext
    simpa [xD] using hx2
  have hxD_ne : xD ≠ 1 := by
    intro h
    exact hxne (Subtype.ext_iff.mp h)
  have htwo_dvd : 2 ∣ orderOf xD := by
    rw [orderOf_eq_prime hxD_sq hxD_ne]
  have horder_dvd : orderOf xD ∣ Nat.card D :=
    orderOf_dvd_natCard xD
  have horder_odd : Odd (orderOf xD) :=
    Odd.of_dvd_nat hDodd horder_dvd
  exact horder_odd.not_two_dvd_nat htwo_dvd

theorem suz_card_le_of_cover {G : Type*} [Group G] [Finite G] {T U : Subgroup G}
    (hUT : U ≤ T) {n : ℕ} (x : Fin n → G) (hx : ∀ i, x i ∈ T)
    (hcov : ∀ t ∈ T, ∃ i, ∃ u ∈ U, t = u * x i) : Nat.card T ≤ n * Nat.card U := by
  let f : U × Fin n → T := fun p => ⟨p.1 * x p.2, T.mul_mem (hUT p.1.2) (hx p.2)⟩
  have hf : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨i, u, hu, rfl⟩ := hcov t ht
    exact ⟨(⟨u, hu⟩, i), rfl⟩
  have h := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h
  rwa [mul_comm] at h

theorem sz5e1_kfo_not_two_gen {E : Type} [Group E] [Finite E]
    (hcomm : ∀ a b : E, a * b = b * a) (hsq : ∀ a : E, a ^ 2 = 1) (hcard : Nat.card E = 8) :
    ¬ ∃ u v : E, ∀ e : E, e ∈ Subgroup.closure ({u, v} : Set E) := by
  rintro ⟨u, v, huv⟩
  have hu : u ^ 2 = 1 := hsq u
  have hv : v ^ 2 = 1 := hsq v
  have e1 : u * u = 1 := by rw [← pow_two]; exact hu
  have e2 : v * v = 1 := by rw [← pow_two]; exact hv
  have e3 : v * u = u * v := hcomm v u
  have e4 : u * (u * v) = v := by rw [← mul_assoc, e1, one_mul]
  have e6 : v * (u * v) = u := by rw [← mul_assoc, e3, mul_assoc, e2, mul_one]
  have e7 : u * v * u = v := by rw [mul_assoc, e3, e4]
  have e8 : u * v * v = u := by rw [mul_assoc, e2, mul_one]
  have e9 : u * v * (u * v) = 1 := by rw [mul_assoc, e6, e1]
  have hsub' : ∀ g ∈ Subgroup.closure ({u, v} : Set E), g = 1 ∨ g = u ∨ g = v ∨ g = u * v := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ => g = 1 ∨ g = u ∨ g = v ∨ g = u * v)
      ?_ ?_ ?_ ?_ hg
    · rintro x (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
    · intro x y _ _ hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp [e1, e2, e3, e4, e6, e7, e8, e9]
    · intro x _ hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp
      · exact Or.inr (Or.inl (by rw [inv_eq_of_mul_eq_one_right e1]))
      · exact Or.inr (Or.inr (Or.inl (by rw [inv_eq_of_mul_eq_one_right e2])))
      · exact Or.inr (Or.inr (Or.inr (by rw [inv_eq_of_mul_eq_one_right e9])))
  have hsub : (Set.univ : Set E) ⊆ ({1, u, v, u * v} : Set E) := fun e _ => hsub' e (huv e)
  have h4 : Nat.card E ≤ 4 := by
    rw [← Set.ncard_univ]
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    refine (Set.ncard_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_))
    refine (Set.ncard_insert_le _ _).trans ?_
    simp
  omega

theorem three_dvd_card_of_mem {G : Type*} [Group G] {H : Subgroup G} {g : G} (hg : g ∈ H)
    (hg3 : g ^ 3 = 1) (hg1 : g ≠ 1) : 3 ∣ Nat.card H := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := orderOf_dvd_natCard (⟨g, hg⟩ : H)
  rwa [orderOf_eq_prime (Subtype.ext (by simpa using hg3)) (fun h => hg1 (congrArg Subtype.val h))]
    at h

theorem three_le_card_of_mem {G : Type*} [Group G] {K : Subgroup G} [Finite K] {a b : G} (ha : a ∈ K)
    (hb : b ∈ K) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) : 3 ≤ Nat.card K := by
  let f : Fin 3 → K := ![1, ⟨a, ha⟩, ⟨b, hb⟩]
  have hf : Function.Injective f := by
    intro i j hij
    have h := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> simp_all
  simpa using Nat.card_le_card_of_injective f hf

theorem twlk_card_subgroup {M : Type*} [Monoid M] {S : Set M}
    (hinv : ∀ g ∈ Submonoid.closure S, ∃ g' ∈ Submonoid.closure S, g * g' = 1 ∧ g' * g = 1)
    (H : Subgroup Mˣ) (hH : ∀ u : Mˣ, u ∈ H ↔ (u : M) ∈ Submonoid.closure S) :
    Nat.card ↥H = Nat.card ↥(Submonoid.closure S) := by
  apply Nat.card_eq_of_bijective
    (fun u : ↥H => (⟨(u.1 : M), (hH u.1).mp u.2⟩ : ↥(Submonoid.closure S)))
  constructor
  · intro a b hab
    apply Subtype.ext
    apply Units.ext
    simpa using congrArg Subtype.val hab
  · intro g
    obtain ⟨g', -, hg'1, hg'2⟩ := hinv (g : M) g.2
    refine ⟨⟨⟨g, g', hg'1, hg'2⟩, (hH _).mpr g.2⟩, rfl⟩

theorem u3_odd_card_sup_of_normal {H : Type*} [Group H] [Finite H] {A B : Subgroup H}
    (hA : A.Normal) (hB : B.Normal) (hAo : Odd (Nat.card A)) (hBo : Odd (Nat.card B)) :
    Odd (Nat.card (A ⊔ B : Subgroup H)) := by
  have : A.Normal := hA
  have : B.Normal := hB
  have hindexOdd : Odd (A.relIndex (A ⊔ B)) := by
    rw [Subgroup.relIndex_sup_left]
    exact hBo.of_dvd_nat (A.relIndex_dvd_card B)
  have hwithin : Nat.card (A.subgroupOf (A ⊔ B)) = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show A ≤ A ⊔ B from le_sup_left)).toEquiv
  have hproduct := (A.subgroupOf (A ⊔ B)).index_mul_card
  have hindex : (A.subgroupOf (A ⊔ B)).index = A.relIndex (A ⊔ B) := rfl
  rw [hindex, hwithin] at hproduct
  rw [← hproduct]
  exact hindexOdd.mul hAo

theorem w183finExistsTwoNeOne {G : Type*} [Group G] (E : Subgroup G)
    (h : 3 ≤ Nat.card E) : ∃ x ∈ E, ∃ y ∈ E, x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y := by
  classical
  have hfin : Finite E := Nat.finite_of_card_ne_zero (by omega)
  have h3 : Nat.card (E : Set G) = Nat.card E := rfl
  have h2 : 1 < ((E : Set G) \ {1}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem E.one_mem, ← Nat.card_coe_set_eq]
    omega
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).1 h2
  exact ⟨x, hx.1, y, hy.1, hx.2, hy.2, hxy⟩

theorem w183k3_card_closure_pair {G : Type*} [Group G] [Finite G] {d f : G}
    (hd2 : d * d = 1) (hf2 : f * f = 1) (hdf : d * f = f * d)
    (hd1 : d ≠ 1) (hf1 : f ≠ 1) (hne : d ≠ f) :
    Nat.card (Subgroup.closure ({d, f} : Set G)) = 4 := by
  have hmem : ∀ x : G, x ∈ Subgroup.closure ({d, f} : Set G) ↔
      x = 1 ∨ x = d ∨ x = f ∨ x = d * f := by
    have hd' : ∀ y, d * (d * y) = y := fun y => by rw [← mul_assoc, hd2, one_mul]
    have hba : ∀ y, f * (d * y) = d * (f * y) := fun y => by
      rw [← mul_assoc, ← hdf, mul_assoc]
    have hdi : d⁻¹ = d := inv_eq_of_mul_eq_one_right hd2
    have hfi : f⁻¹ = f := inv_eq_of_mul_eq_one_right hf2
    intro x
    constructor
    · intro hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
      | one => exact Or.inl rfl
      | mul y z hy hz ihy ihz =>
          rcases ihy with rfl | rfl | rfl | rfl <;>
            rcases ihz with rfl | rfl | rfl | rfl <;>
            simp only [mul_assoc, hd2, hf2, hd', hba, hdf.symm, mul_one, one_mul,
              true_or, or_true]
      | inv y hy ihy =>
          rcases ihy with rfl | rfl | rfl | rfl <;>
            simp only [inv_one, hdi, hfi, mul_inv_rev, hdf.symm, true_or, or_true]
    · rintro (rfl | rfl | rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))
  have hdf1 : d * f ≠ 1 := by
    intro h
    apply hne
    calc d = d * (f * f) := by rw [hf2, mul_one]
      _ = (d * f) * f := by rw [mul_assoc]
      _ = 1 * f := by rw [h]
      _ = f := one_mul f
  have hd_df : d ≠ d * f := by
    intro h
    exact hf1 (mul_left_cancel (by rw [mul_one]; exact h)).symm
  have hf_df : f ≠ d * f := by
    intro h
    exact hd1 (mul_right_cancel (by rw [one_mul]; exact h.symm))
  have hTcard : ({1, d, f, d * f} : Set G).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hd1.symm, hf1.symm, hdf1.symm⟩),
        Set.ncard_insert_of_notMem (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hne, hd_df⟩),
        Set.ncard_insert_of_notMem (by
          simp only [Set.mem_singleton_iff]
          exact hf_df),
        Set.ncard_singleton]
  have hsub : ({1, d, f, d * f} : Set G) ⊆ (Subgroup.closure ({d, f} : Set G) : Set G) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
  have hfin : (Subgroup.closure ({d, f} : Set G) : Set G).Finite := Set.toFinite _
  have hle : ((Subgroup.closure ({d, f} : Set G) : Set G)).ncard ≤ 4 := by
    calc ((Subgroup.closure ({d, f} : Set G) : Set G)).ncard
        ≤ ({1, d, f, d * f} : Set G).ncard := by
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          intro x hx
          rcases (hmem x).mp hx with h | h | h | h <;> simp [h]
      _ ≤ 4 := by omega
  have hge : 4 ≤ ((Subgroup.closure ({d, f} : Set G) : Set G)).ncard := by
    rw [← hTcard]
    exact Set.ncard_le_ncard hsub hfin
  change ((Subgroup.closure ({d, f} : Set G) : Set G)).ncard = 4
  exact le_antisymm hle hge

theorem y_card_le_two {X : Type} [Group X] {V : Subgroup X} {a : X}
    (h : ∀ v ∈ V, v = 1 ∨ v = a) : Nat.card V ≤ 2 := by
  have hsub : (V : Set X) ⊆ {1, a} := fun v hv => by
    rcases h v hv with h | h <;> simp [h]
  calc Nat.card V = (V : Set X).ncard := Nat.card_coe_set_eq _
    _ ≤ ({1, a} : Set X).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ({a} : Set X).ncard + 1 := Set.ncard_insert_le _ _
    _ = 2 := by rw [Set.ncard_singleton]

theorem z4i_card_mod_three_of_fpf {S : Type*} [Group S] [Finite S] (ρ : MulAut S)
    (hρ : ρ ^ 3 = 1) (hfpf : ∀ g : S, ρ g = g → g = 1) (H : Subgroup S)
    (hH : ∀ h ∈ H, ρ h ∈ H) : Nat.card H % 3 = 1 := by
  classical
  have : Fintype H := Fintype.ofFinite H
  let f : Function.End H := fun h => ⟨ρ h, hH h h.2⟩
  have hf : ∀ k : ℕ, ∀ h : H, ((f ^ k) h : S) = (ρ ^ k) h := by
    intro k
    induction k with
    | zero => intro h; rfl
    | succ k ih =>
      intro h
      rw [pow_succ, pow_succ]
      show ((f ^ k) (f h) : S) = (ρ ^ k) (ρ h)
      rw [ih]
  have hf3 : f ^ 3 ^ 1 = 1 := by
    funext h
    apply Subtype.ext
    rw [pow_one, hf 3 h, hρ]
    rfl
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 3) (n := 1) hf3
  have hfix : Fintype.card f.fixedPoints = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨1, Subtype.ext (map_one ρ)⟩, ?_⟩
    rintro ⟨y, hy⟩
    exact Subtype.ext (Subtype.ext (hfpf y (congrArg Subtype.val hy)))
  rw [Nat.card_eq_fintype_card]
  have h2 : Fintype.card f.fixedPoints % 3 = 1 := by simp [hfix]
  have h3 : Fintype.card H % 3 = Fintype.card f.fixedPoints % 3 := hmod
  omega

section

open Subgroup
variable {G : Type*} [Group G]

end

section

open Subgroup
variable {G : Type} [Group G]

theorem eq_bot_of_inv_and_comm {W W' : Subgroup G} {t : G}
    (hW : Nat.card W = 3) (hinv : ∀ w ∈ W, t * w * t⁻¹ = w⁻¹)
    (hcomm : ∀ w ∈ W', t * w = w * t) (hle : W ≤ W') : W = ⊥ := by
  refine le_bot_iff.mp ?_
  intro w hw
  have hweq : w = w⁻¹ := by
    have h1 : t * w * t⁻¹ = w := by rw [hcomm w (hle hw)]; group
    rw [hinv w hw] at h1
    exact h1.symm
  have hsq : w ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [hweq]
    exact mul_inv_cancel w
  have hdvd2 : orderOf w ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hdvd3 : orderOf w ∣ 3 := by
    have := Subgroup.orderOf_dvd_natCard W hw
    rwa [hW] at this
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (by norm_num : Nat.Coprime 2 3) hdvd2 hdvd3)

theorem le_of_conj_of_mem {D W : Subgroup G} {t v a r : G}
    (hcard : Nat.card W = 3) (ha : a ∈ W) (ha1 : a ≠ 1)
    (hv : v = a * r) (hinv : t * a * t⁻¹ = a⁻¹) (hcent : t * r * t⁻¹ = r)
    (hvD : v ∈ D) (htvD : t * v * t⁻¹ ∈ D) : W ≤ D := by
  have hconj : t * v * t⁻¹ = a⁻¹ * r := by
    rw [hv]
    calc t * (a * r) * t⁻¹ = (t * a * t⁻¹) * (t * r * t⁻¹) := by group
      _ = a⁻¹ * r := by rw [hinv, hcent]
  have hsq : a ^ 2 ∈ D := by
    have hkey : v * (t * v * t⁻¹)⁻¹ = a ^ 2 := by
      rw [hconj, hv, pow_two]
      group
    have hmem : v * (t * v * t⁻¹)⁻¹ ∈ D := D.mul_mem hvD (D.inv_mem htvD)
    rwa [hkey] at hmem
  have : Finite W := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hdvd : orderOf a ∣ Nat.card W := Subgroup.orderOf_dvd_natCard W ha
  rw [hcard] at hdvd
  have hne1 : orderOf a ≠ 1 := fun h => ha1 (orderOf_eq_one_iff.mp h)
  have hord : orderOf a = 3 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h | h
    · exact absurd h hne1
    · exact h
  have hpow : a ^ 3 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hord]
  have hzle : Subgroup.zpowers a ≤ W := Subgroup.zpowers_le.mpr ha
  have hcardz : Nat.card (Subgroup.zpowers a) = 3 := by
    rw [Nat.card_zpowers, hord]
  have hWeq : W = Subgroup.zpowers a :=
    (Subgroup.eq_of_le_of_card_ge hzle (by simp [hcard, hcardz])).symm
  have haD : a ∈ D := by
    have h := D.pow_mem hsq 2
    have heq : (a ^ 2) ^ 2 = a := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_succ, hpow, one_mul]
    rwa [heq] at h
  rw [hWeq]
  exact Subgroup.zpowers_le.mpr haD

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem ncard_coe_subgroup (B : Subgroup G) : (B : Set G).ncard = Nat.card B := by
  rw [← Nat.card_coe_set_eq]
  rfl

theorem p65_exists_max {C : Subgroup G → Prop} (hne : ∃ F, C F) :
    ∃ F, C F ∧ ∀ F', C F' → Nat.card F' ≤ Nat.card F := by
  obtain ⟨F, hF, hmin⟩ := (measure (fun F : Subgroup G => Nat.card G - Nat.card F)).wf.has_min
    {F | C F} hne
  refine ⟨F, hF, fun F' hF' => ?_⟩
  have h1 : ¬ Nat.card G - Nat.card F' < Nat.card G - Nat.card F := hmin F' hF'
  have h2 := Subgroup.card_le_card_group F
  have h3 := Subgroup.card_le_card_group F'
  omega

end

section

open Subgroup
variable {W : Type} [CommGroup W]

lemma s16e_e9_eq_of_card_three_le [Finite W] {L C H : Subgroup (MulAut W)}
    (_hHL : H ≤ L) (hHc : Nat.card H = 3) (hHC : H ≤ C) (hCL : C ≤ L) (hLcard : Nat.card ↥L = 9)
    (hCne : C ≠ L) : C = H := by
  have hHdvd : Nat.card H ∣ Nat.card C := Subgroup.card_dvd_of_le hHC
  rw [hHc] at hHdvd
  have hCdvd : Nat.card C ∣ Nat.card ↥L := Subgroup.card_dvd_of_le hCL
  rw [hLcard] at hCdvd
  have hle9 : Nat.card C ≤ 9 := Nat.le_of_dvd (by norm_num) hCdvd
  have hge3 : 3 ≤ Nat.card C := Nat.le_of_dvd (by norm_num) hHdvd
  have hcard : Nat.card C = 3 := by
    interval_cases h : Nat.card C
    · rfl
    · norm_num [h] at hCdvd
    · norm_num [h] at hCdvd
    · norm_num [h] at hCdvd
    · norm_num [h] at hCdvd
    · norm_num [h] at hCdvd
    · exfalso
      exact hCne (Subgroup.eq_of_le_of_card_ge hCL (by rw [h, hLcard]))
  exact (Subgroup.eq_of_le_of_card_ge hHC (by rw [hcard, hHc])).symm

lemma s16e_e9_sup_eq_L [Finite W] {L H H' : Subgroup (MulAut W)}
    (hHL : H ≤ L) (hH'L : H' ≤ L) (hHc : Nat.card H = 3) (hH'c : Nat.card H' = 3)
    (hLcard : Nat.card ↥L = 9) (hne : H ≠ H') : H ⊔ H' = L := by
  have hle : H ⊔ H' ≤ L := sup_le hHL hH'L
  have hdvd : Nat.card ↥(H ⊔ H') ∣ Nat.card ↥L := Subgroup.card_dvd_of_le hle
  rw [hLcard] at hdvd
  have hHdvd : Nat.card H ∣ Nat.card ↥(H ⊔ H') := Subgroup.card_dvd_of_le le_sup_left
  rw [hHc] at hHdvd
  have hle9 : Nat.card ↥(H ⊔ H') ≤ 9 := Nat.le_of_dvd (by norm_num) hdvd
  have hge3 : 3 ≤ Nat.card ↥(H ⊔ H') := Nat.le_of_dvd (by norm_num) hHdvd
  have hcard : Nat.card ↥(H ⊔ H') = 9 := by
    interval_cases h : Nat.card ↥(H ⊔ H')
    · exfalso
      have h3 : Nat.card ↥(H ⊔ H') = 3 := h
      have hHeq : H ⊔ H' = H :=
        (Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [hHc, h3])).symm
      have hH'le : H' ≤ H := by rw [← hHeq]; exact le_sup_right
      exact hne (Subgroup.eq_of_le_of_card_ge hH'le (by rw [hHc, hH'c])).symm
    · norm_num [h] at hdvd
    · norm_num [h] at hdvd
    · norm_num [h] at hdvd
    · norm_num [h] at hdvd
    · norm_num [h] at hdvd
    · rfl
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard, hLcard])

end

section

open Subgroup
variable {Γ : Type} [Group Γ]

lemma card_dvd_card_of_le {H K : Subgroup Γ} (h : H ≤ K) :
    Nat.card ↥H ∣ Nat.card ↥K := by
  have e := (Subgroup.subgroupOfEquivOfLe h).toEquiv
  rw [← Nat.card_congr e]
  exact Subgroup.card_subgroup_dvd_card _

end

section

open scoped IsMulCommutative
variable {M : Type} [CommGroup M] [Finite M]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma eq_one_or_eq_or_eq_inv_of_mem_of_card_three {W : Subgroup G}
    (hW : Nat.card W = 3) {w : G} (hwW : w ∈ W) (hw1 : w ≠ 1) {x : G} (hxW : x ∈ W) :
    x = 1 ∨ x = w ∨ x = w⁻¹ := by
  have : Finite W := Nat.finite_of_card_ne_zero (by rw [hW]; norm_num)
  have hordw : orderOf w = 3 := by
    have hdvd := Subgroup.orderOf_dvd_natCard W hwW
    rw [hW] at hdvd
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hw1
    · exact h
  have hwinv : w⁻¹ ≠ w := by
    intro h
    have h2 : w ^ 2 = 1 := by
      rw [pow_two]
      calc w * w = w⁻¹ * w := by rw [h]
        _ = 1 := inv_mul_cancel w
    have hdvd : orderOf w ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h2
    rw [hordw] at hdvd
    norm_num at hdvd
  have hset : ({1, w, w⁻¹} : Set G) = (W : Set G) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite (W : Set G))
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact W.one_mem
      · exact hwW
      · exact W.inv_mem hwW
    · have h1 : (W : Set G).ncard = 3 := by
        rw [← Nat.card_coe_set_eq]
        exact hW
      have h2 : ({1, w, w⁻¹} : Set G).ncard = 3 := by
        rw [Set.ncard_eq_three]
        refine ⟨1, w, w⁻¹, hw1.symm, ?_, hwinv.symm, rfl⟩
        intro h
        exact hw1 (by simpa using (congrArg Inv.inv h).symm)
      omega
  have hx : x ∈ ({1, w, w⁻¹} : Set G) := by
    rw [hset]
    exact hxW
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx

end

section

open scoped Pointwise
variable {G : Type u} [Group G]

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem ii34_odd_card_subgroupOf {H Y : Subgroup G} (hYH : Y ≤ H) (hY : Odd (Nat.card Y)) :
    Odd (Nat.card (Y.subgroupOf H)) := by
  rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hYH).toEquiv]

end

section

open scoped Pointwise
variable {S : Type} [CommGroup S]

end

section

open scoped Pointwise commutatorElement
variable {Q : Type*} [Group Q] [Finite Q]

omit [Finite Q] in
theorem card_filter_mem_and_not_mem [Fintype Q] [DecidableEq Q] {K L : Subgroup Q}
    [DecidablePred (· ∈ K)] [DecidablePred (· ∈ L)] (hKL : K ≤ L) :
    ((Finset.univ : Finset Q).filter fun x => x ∈ L ∧ x ∉ K).card =
      Nat.card L - Nat.card K := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset Q).filter fun x => x ∈ L) (fun x => x ∈ K)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have hK : ((Finset.univ : Finset Q).filter fun x => x ∈ L ∧ x ∈ K).card = Nat.card K := by
    rw [Finset.filter_congr fun x _ =>
      (show x ∈ L ∧ x ∈ K ↔ x ∈ K from ⟨fun h => h.2, fun h => ⟨hKL h, h⟩⟩),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hL : ((Finset.univ : Finset Q).filter fun x => x ∈ L).card = Nat.card L := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  omega

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem not_mem_of_odd {N : Subgroup G} (hN : Odd (Nat.card ↥N)) {x : G}
    (hx2 : x * x = 1) (hx1 : x ≠ 1) : x ∉ N := by
  intro hx
  have h1 := Subgroup.orderOf_dvd_natCard N hx
  rw [orderOf_eq_prime (by rw [pow_two]; exact hx2) hx1] at h1
  exact (Nat.not_even_iff_odd.2 hN) (even_iff_two_dvd.2 h1)

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem y7c_order7_fpf {F : Subgroup G} (hF : Nat.card F = 8) {x : G}
    (hx : x ^ 7 = 1) (hn : ∀ f ∈ F, x * f * x⁻¹ ∈ F) (hnc : ∃ f ∈ F, x * f * x⁻¹ ≠ f)
    {f : G} (hf : f ∈ F) (hfx : x * f * x⁻¹ = f) : f = 1 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have : Fintype ↥F := Fintype.ofFinite ↥F
  let g : Function.End ↥F := fun y => ⟨x * (y : G) * x⁻¹, hn (y : G) y.2⟩
  have hg_apply : ∀ y : ↥F, (g y : G) = x * (y : G) * x⁻¹ := fun _ => rfl
  have hiter : ∀ n : ℕ, ∀ y : ↥F, ((g^[n]) y : G) = x ^ n * (y : G) * (x ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => intro y; rw [Function.iterate_zero_apply, pow_zero]; simp
    | succ n ih =>
        intro y
        rw [Function.iterate_succ_apply', hg_apply (g^[n] y), ih y]
        group
  have hg7 : g ^ 7 = 1 := by
    funext y
    apply Subtype.ext
    show ((g^[7]) y : G) = (y : G)
    rw [hiter 7 y, hx]
    simp
  have hcardF : Fintype.card ↥F = 8 :=
    (Nat.card_eq_fintype_card (α := ↥F)).symm.trans hF
  have hmod : 8 ≡ Fintype.card g.fixedPoints [MOD 7] := by
    have h := Equiv.Perm.card_fixedPoints_modEq (f := g) (p := 7) (n := 1) hg7
    rwa [hcardF] at h
  obtain ⟨w, hwF, hwne⟩ := hnc
  have hw_notfix : ¬ (⟨w, hwF⟩ : ↥F) ∈ g.fixedPoints := by
    rw [Function.mem_fixedPoints_iff]
    intro h
    exact hwne (by
      have h' := congrArg (Subtype.val) h
      rwa [hg_apply ⟨w, hwF⟩] at h')
  have hk_lt : Fintype.card g.fixedPoints < 8 := by
    have h := Fintype.card_subtype_lt (p := fun y : ↥F => y ∈ g.fixedPoints)
      (x := (⟨w, hwF⟩ : ↥F)) hw_notfix
    rwa [hcardF] at h
  have hk_le : Fintype.card g.fixedPoints ≤ 7 := by omega
  have hk_mod : Fintype.card g.fixedPoints % 7 = 1 := by
    have h := hmod
    rw [Nat.ModEq] at h
    have h8 : 8 % 7 = 1 := by norm_num
    rw [h8] at h
    exact h.symm
  have hk_eq : Fintype.card g.fixedPoints = 1 := by
    have hlt7 : Fintype.card g.fixedPoints < 7 := by
      rcases lt_or_ge (Fintype.card g.fixedPoints) 7 with h | h
      · exact h
      · have h7 : Fintype.card g.fixedPoints = 7 := le_antisymm hk_le h
        rw [h7] at hk_mod
        norm_num at hk_mod
    rw [Nat.mod_eq_of_lt hlt7] at hk_mod
    exact hk_mod
  by_contra hfne
  have htwo : 2 ≤ Fintype.card g.fixedPoints := by
    let a : g.fixedPoints := ⟨1, by
      rw [Function.mem_fixedPoints_iff]; apply Subtype.ext; rw [hg_apply]; simp⟩
    let b : g.fixedPoints := ⟨⟨f, hf⟩, by
      rw [Function.mem_fixedPoints_iff]; apply Subtype.ext; rw [hg_apply]; exact hfx⟩
    have hab : a ≠ b := by
      intro hab
      apply hfne
      have h := congrArg (fun z : g.fixedPoints => ((z : ↥F) : G)) hab
      simpa [a, b] using h.symm
    have h1lt : 1 < Fintype.card g.fixedPoints := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
    omega
  omega

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

end

section

variable {G : Type u} [Group G] [Finite G]

end

section

variable {G : Type*} [Group G]

lemma exists_mem_not_mem_of_ncard_lt {E : Subgroup G} {S : Set G} (hSfin : S.Finite)
    (hS : S.ncard < Nat.card ↥E) : ∃ x ∈ E, x ∉ S := by
  by_contra h
  rw [not_exists] at h
  have hsub : (E : Set G) ⊆ S := by
    intro x hx
    by_contra hxS
    exact h x ⟨hx, hxS⟩
  have hEncard : (E : Set G).ncard = Nat.card ↥E := by
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
  have hle : (E : Set G).ncard ≤ S.ncard := Set.ncard_le_ncard hsub hSfin
  omega

lemma sixFin_closure_four {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    (hxy : x * y = y * x) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hne : x ≠ y) :
    Nat.card ↥(Subgroup.closure {x, y}) = 4 ∧
      ∀ z ∈ Subgroup.closure {x, y}, z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  let T : Subgroup G :=
    { carrier := {1, x, y, x * y}
      one_mem' := by simp
      mul_mem' := by
        intro u v hu hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
        rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv
        · rw [hu, hv]; exact Or.inl (one_mul 1)
        · rw [hu, hv]; exact Or.inr (Or.inl (one_mul x))
        · rw [hu, hv]; exact Or.inr (Or.inr (Or.inl (one_mul y)))
        · rw [hu, hv]; exact Or.inr (Or.inr (Or.inr (one_mul (x * y))))
        · rw [hu, hv]; exact Or.inr (Or.inl (mul_one x))
        · rw [hu, hv]; exact Or.inl hx
        · rw [hu, hv]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hu, hv]
          exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, hx, one_mul])))
        · rw [hu, hv]; exact Or.inr (Or.inr (Or.inl (mul_one y)))
        · rw [hu, hv]; exact Or.inr (Or.inr (Or.inr hxy.symm))
        · rw [hu, hv]; exact Or.inl hy
        · rw [hu, hv]
          exact Or.inr (Or.inl (by rw [← mul_assoc, hxy.symm, mul_assoc, hy, mul_one]))
        · rw [hu, hv]; exact Or.inr (Or.inr (Or.inr (mul_one (x * y))))
        · rw [hu, hv]
          exact Or.inr (Or.inr (Or.inl (by rw [mul_assoc, hxy.symm, ← mul_assoc, hx, one_mul])))
        · rw [hu, hv]
          exact Or.inr (Or.inl (by rw [mul_assoc, hy, mul_one]))
        · rw [hu, hv]
          exact Or.inl (by
            have hself : (x * y)⁻¹ = x * y := by rw [mul_inv_rev, hxinv, hyinv, hxy.symm]
            exact inv_eq_iff_mul_eq_one.mp hself)
      inv_mem' := by
        intro u hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
        rcases hu with hu | hu | hu | hu
        · rw [hu]; exact Or.inl (inv_one)
        · rw [hu]; exact Or.inr (Or.inl hxinv)
        · rw [hu]; exact Or.inr (Or.inr (Or.inl hyinv))
        · rw [hu]; exact Or.inr (Or.inr (Or.inr (by
            rw [mul_inv_rev, hxinv, hyinv, hxy.symm]))) }
  have hTle : T ≤ Subgroup.closure ({x, y} : Set G) := by
    intro z hz
    have hz' : z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by
      change z ∈ ({1, x, y, x * y} : Set G) at hz
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
    rcases hz' with hz' | hz' | hz' | hz'
    · rw [hz']; exact (Subgroup.closure {x, y}).one_mem
    · rw [hz']; exact Subgroup.subset_closure (by simp)
    · rw [hz']; exact Subgroup.subset_closure (by simp)
    · rw [hz']
      exact (Subgroup.closure {x, y}).mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
  have hcle : Subgroup.closure ({x, y} : Set G) ≤ T := by
    rw [Subgroup.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · rw [hz]
      change (x : G) = 1 ∨ (x : G) = x ∨ (x : G) = y ∨ (x : G) = x * y
      exact Or.inr (Or.inl rfl)
    · rw [hz]
      change (y : G) = 1 ∨ (y : G) = x ∨ (y : G) = y ∨ (y : G) = x * y
      exact Or.inr (Or.inr (Or.inl rfl))
  have heq : Subgroup.closure ({x, y} : Set G) = T := le_antisymm hcle hTle
  have hTcard : Nat.card ↥T = 4 := by
    have h1 : Nat.card ↥T = (T : Set G).ncard := by
      rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
    have h2 : (T : Set G).ncard = 4 := by
      change ({1, x, y, x * y} : Set G).ncard = 4
      rw [Set.ncard_eq_four]
      refine ⟨1, x, y, x * y, hx1.symm, hy1.symm, ?_, hne, ?_, ?_, rfl⟩
      · intro h
        have : x = y := by
          calc x = x * y * y⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
            _ = 1 * y⁻¹ := by rw [h.symm]
            _ = y := by rw [hyinv, one_mul]
        exact hne this
      · intro h
        have : y = 1 := by
          have h3 := congrArg (fun z => x * z) h
          rw [hx, ← mul_assoc, hx, one_mul] at h3
          exact h3.symm
        exact hy1 this
      · intro h
        have : x = 1 := by
          have h3 := congrArg (fun z => z * y⁻¹) h
          rw [mul_assoc, mul_inv_cancel, mul_one] at h3
          exact h3.symm
        exact hx1 this
    rw [h1, h2]
  refine ⟨?_, ?_⟩
  · rw [heq]; exact hTcard
  · intro z hz
    have hzT : z ∈ T := hcle hz
    change z ∈ ({1, x, y, x * y} : Set G) at hzT
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hzT

lemma sixFin_closure_two {x : G} (hx : x * x = 1) (hx1 : x ≠ 1) :
    Nat.card ↥(Subgroup.closure {x}) = 2 ∧ ∀ z ∈ Subgroup.closure {x}, z = 1 ∨ z = x := by
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  let T : Subgroup G :=
    { carrier := {1, x}
      one_mem' := by simp
      mul_mem' := by
        intro u v hu hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · rw [hu, hv]; exact Or.inl (one_mul 1)
        · rw [hu, hv]; exact Or.inr (one_mul x)
        · rw [hu, hv]; exact Or.inr (mul_one x)
        · rw [hu, hv]; exact Or.inl hx
      inv_mem' := by
        intro u hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
        rcases hu with hu | hu
        · rw [hu]; exact Or.inl (inv_one)
        · rw [hu]; exact Or.inr hxinv }
  have hTle : T ≤ Subgroup.closure {x} := by
    intro z hz
    have hz' : z = 1 ∨ z = x := by
      change z ∈ ({1, x} : Set G) at hz
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
    rcases hz' with hz' | hz'
    · rw [hz']; exact (Subgroup.closure {x}).one_mem
    · rw [hz']; exact Subgroup.subset_closure (by simp)
  have hcle : Subgroup.closure {x} ≤ T := by
    rw [Subgroup.closure_le]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    rw [hz]
    change (x : G) = 1 ∨ (x : G) = x
    exact Or.inr rfl
  have heq : Subgroup.closure {x} = T := le_antisymm hcle hTle
  have hTcard : Nat.card ↥T = 2 := by
    have h1 : Nat.card ↥T = (T : Set G).ncard := by
      rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
    have h2 : (T : Set G).ncard = 2 := by
      change ({1, x} : Set G).ncard = 2
      exact Set.ncard_pair hx1.symm
    rw [h1, h2]
  refine ⟨?_, ?_⟩
  · rw [heq]; exact hTcard
  · intro z hz
    have hzT : z ∈ T := hcle hz
    change z ∈ ({1, x} : Set G) at hzT
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hzT

end

section

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem card_of_tab {m : ℕ} {T : ℕ → G} {S : Subgroup G} (hS : ∀ x, x ∈ S ↔ ∃ i < m, T i = x)
    (hinj : ∀ i < m, ∀ j < m, T i = T j → i = j) : Nat.card S = m := by
  have hb : Function.Bijective (fun i : Fin m => (⟨T i, (hS _).2 ⟨i, i.2, rfl⟩⟩ : S)) := by
    refine ⟨fun i j e => Fin.ext (hinj i i.2 j j.2 (congrArg Subtype.val e)), fun x => ?_⟩
    obtain ⟨i, hi, e⟩ := (hS x).1 x.2
    exact ⟨⟨i, hi⟩, Subtype.ext e⟩
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fin]

end

section

variable {G : Type} [Group G]

theorem q13d_card_mul_le_card_sup_mul_card_inf [Finite G] (A B : Subgroup G) :
    Nat.card A * Nat.card B ≤ Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) := by
  have h1 := Subgroup.relIndex_mul_card A B
  have h2 := Subgroup.relIndex_mul_card A (A ⊔ B)
  have h3 : A.relIndex B ≤ A.relIndex (A ⊔ B) :=
    Subgroup.relIndex_le_of_le_right le_sup_right Subgroup.index_ne_zero_of_finite
  rw [inf_sup_self] at h2
  rw [← h1, ← h2]
  calc Nat.card A * (A.relIndex B * Nat.card ↥(A ⊓ B))
      = A.relIndex B * Nat.card A * Nat.card ↥(A ⊓ B) := by ring
    _ ≤ A.relIndex (A ⊔ B) * Nat.card A * Nat.card ↥(A ⊓ B) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)

end

section

variable {G : Type} [Group G] [Finite G]

theorem card_le_card_of_finset {E : Subgroup G} (S : Finset G) (hS : ∀ w ∈ S, w ∈ E) :
    S.card ≤ Nat.card E := by
  have := Set.ncard_le_ncard (fun w hw => hS w (Finset.mem_coe.mp hw) :
    (S : Set G) ⊆ (E : Set G)) (Set.toFinite _)
  rwa [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at this

theorem card_le_two_mul_card_inf_of_mem_or {K C : Subgroup G} {y₁ : G} (hy₁ : y₁ ∈ K)
    (hK : ∀ y ∈ K, y ∈ C ∨ y₁⁻¹ * y ∈ C) : Nat.card K ≤ 2 * Nat.card ↥(K ⊓ C) := by
  classical
  let f : K → (K ⊓ C : Subgroup G) ⊕ (K ⊓ C : Subgroup G) := fun y =>
    if hy : (y : G) ∈ C then Sum.inl ⟨y, y.2, hy⟩
    else Sum.inr ⟨y₁⁻¹ * y, K.mul_mem (K.inv_mem hy₁) y.2, (hK y y.2).resolve_left hy⟩
  have hf : Function.Injective f := by
    intro a b hab
    by_cases ha : (a : G) ∈ C <;> by_cases hb : (b : G) ∈ C <;>
      simp only [f, ha, hb, dite_eq_left, dite_eq_right, not_false_eq_true, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at hab
    · exact Subtype.ext (congrArg (fun z : (K ⊓ C : Subgroup G) => (z : G)) hab)
    · exact Subtype.ext (mul_left_cancel
        (congrArg (fun z : (K ⊓ C : Subgroup G) => (z : G)) hab))
  calc Nat.card K ≤ Nat.card ((K ⊓ C : Subgroup G) ⊕ (K ⊓ C : Subgroup G)) :=
        Nat.card_le_card_of_injective f hf
    _ = 2 * Nat.card ↥(K ⊓ C) := by rw [Nat.card_sum]; ring

omit [Finite G] in
theorem eq_of_le_isCyclic {K : Type*} [Group K] [Finite K] {P A B : Subgroup K}
    [IsCyclic ↥P] (hA : A ≤ P) (hB : B ≤ P) (h : Nat.card A = Nat.card B) : A = B := by
  have h' : A.subgroupOf P = B.subgroupOf P := by
    rw [IsCyclic.subgroup_eq_iff_card_eq,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB).toEquiv]
    exact h
  rw [Subgroup.subgroupOf_inj, inf_eq_left.mpr hA, inf_eq_left.mpr hB] at h'
  exact h'

theorem eq_of_ne_bot_of_le_card_two {C Z : Subgroup G} (hne : C ≠ ⊥) (hle : C ≤ Z)
    (hZ : Nat.card Z = 2) : C = Z := by
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  have h1 : Nat.card C ≠ 1 := fun h => hne (Subgroup.card_eq_one.mp h)
  have h0 : 0 < Nat.card C := Nat.card_pos
  omega

theorem mem_of_pow_three_of_cyclic {C Z : Subgroup G} [IsCyclic ↥C] (hZC : Z ≤ C)
    (hZ : Nat.card Z = 3) {c : G} (hcC : c ∈ C) (hc3 : c ^ 3 = 1) : c ∈ Z := by
  by_cases hc1 : c = 1
  · rw [hc1]; exact Z.one_mem
  have hcZ : Nat.card (Subgroup.zpowers (⟨c, hcC⟩ : ↥C)) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.card_zpowers]
    refine orderOf_eq_prime ?_ ?_
    · exact Subtype.ext hc3
    · intro h
      apply hc1
      exact congrArg Subtype.val h
  have hZ' : Nat.card (Z.subgroupOf C) = 3 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZC).toEquiv, hZ]
  have heq : Subgroup.zpowers (⟨c, hcC⟩ : ↥C) = Z.subgroupOf C :=
    (IsCyclic.subgroup_eq_iff_card_eq).2 (by rw [hcZ, hZ'])
  have hmem : (⟨c, hcC⟩ : ↥C) ∈ Z.subgroupOf C := by
    rw [← heq]
    exact Subgroup.mem_zpowers _
  exact Subgroup.mem_subgroupOf.1 hmem

end

section

variable {K : Type*} {L : Type*} [Group K] [Group L]

end

section

variable {V : Type} [CommGroup V]

theorem s168e3_cyc_card_map (y : MulAut V) (U : Subgroup V) :
    Nat.card ↥(U.map y.toMonoidHom) = Nat.card ↥U :=
  Subgroup.card_map_of_injective y.injective

end

section

variable {X : Type*} [Group X]

end

section

variable {X : Type} [Group X]

theorem exists_ne_one_of_card3 [Finite X] {Y : Subgroup X} (hY : Nat.card Y = 3) :
    ∃ y ∈ Y, y ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hbot : Y = ⊥ := (Subgroup.eq_bot_iff_forall Y).mpr hcon
  rw [hbot, Subgroup.card_bot] at hY
  norm_num at hY

end

end

end CFSG

end

namespace CFSG.BenderSuzuki.External
universe u

public theorem hthree_family_unique_of_same_family
    {G : Type u} [Group G] [Finite G]
    (P U S : Subgroup G)
    (hPU : Nat.Coprime (Nat.card P) (Nat.card U))
    (hPS : Nat.Coprime (Nat.card P) (Nat.card S))
    (hUS : Nat.Coprime (Nat.card U) (Nat.card S))
    (hsameP : ∀ x : G, x ≠ 1 → ∀ g₁ g₂,
      x ∈ P.map (MulAut.conj g₁).toMonoidHom →
      x ∈ P.map (MulAut.conj g₂).toMonoidHom →
      P.map (MulAut.conj g₁).toMonoidHom =
        P.map (MulAut.conj g₂).toMonoidHom)
    (hsameU : ∀ x : G, x ≠ 1 → ∀ g₁ g₂,
      x ∈ U.map (MulAut.conj g₁).toMonoidHom →
      x ∈ U.map (MulAut.conj g₂).toMonoidHom →
      U.map (MulAut.conj g₁).toMonoidHom =
        U.map (MulAut.conj g₂).toMonoidHom)
    (hsameS : ∀ x : G, x ≠ 1 → ∀ g₁ g₂,
      x ∈ S.map (MulAut.conj g₁).toMonoidHom →
      x ∈ S.map (MulAut.conj g₂).toMonoidHom →
      S.map (MulAut.conj g₁).toMonoidHom =
        S.map (MulAut.conj g₂).toMonoidHom) :
    ∀ x : G, x ≠ 1 →
      ∀ T₁ T₂ : Subgroup G, x ∈ T₁ → x ∈ T₂ →
      ((∃ g, T₁ = P.map (MulAut.conj g).toMonoidHom) ∨
        (∃ g, T₁ = U.map (MulAut.conj g).toMonoidHom) ∨
        (∃ g, T₁ = S.map (MulAut.conj g).toMonoidHom)) →
      ((∃ g, T₂ = P.map (MulAut.conj g).toMonoidHom) ∨
        (∃ g, T₂ = U.map (MulAut.conj g).toMonoidHom) ∨
        (∃ g, T₂ = S.map (MulAut.conj g).toMonoidHom)) →
      T₁ = T₂ := by
  intro x hx T₁ T₂ hx₁ hx₂ hT₁ hT₂
  rcases hT₁ with ⟨g₁, rfl⟩ | ⟨g₁, rfl⟩ | ⟨g₁, rfl⟩ <;>
    rcases hT₂ with ⟨g₂, rfl⟩ | ⟨g₂, rfl⟩ | ⟨g₂, rfl⟩
  · exact hsameP x hx g₁ g₂ hx₁ hx₂
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := P)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := U)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hPU) hx₁ hx₂)).elim
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := P)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := S)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hPS) hx₁ hx₂)).elim
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := U)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := P)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hPU.symm) hx₁ hx₂)).elim
  · exact hsameU x hx g₁ g₂ hx₁ hx₂
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := U)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := S)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hUS) hx₁ hx₂)).elim
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := S)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := P)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hPS.symm) hx₁ hx₂)).elim
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := S)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := U)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hUS.symm) hx₁ hx₂)).elim
  · exact hsameS x hx g₁ g₂ hx₁ hx₂

end CFSG.BenderSuzuki.External

namespace CFSG.GorensteinWalter
universe u

/-- The rank-two subgroup `A = P ⊔ P0` has order `p²`. -/
public lemma A_card_eq_p_sq
    {G : Type u} [Group G] [Finite G]
    {P P0 A : Subgroup G} {p : ℕ}
    (hA : A = P ⊔ P0) (hPcard : Nat.card P = p) (hP0card : Nat.card P0 = p)
    (hP0leCGP : P0 ≤ Subgroup.centralizer (P : Set G))
    (hPinterP0 : P ⊓ P0 = ⊥) :
    Nat.card A = p ^ 2 := by
  have hPleN : P ≤ Subgroup.normalizer (P0 : Set G) := by
    intro p hp
    exact (Subgroup.centralizer_le_normalizer (P0 : Set G)) (by
      exact Subgroup.mem_centralizer_iff.mpr (by
        intro p0 hp0
        exact ((Subgroup.mem_centralizer_iff.mp (hP0leCGP hp0)) p hp).symm))
  have hcard : Nat.card (↥(P0 ⊔ P)) = p * p := by
    calc
      Nat.card (↥(P0 ⊔ P)) = Nat.card (↥P0) * Nat.card (↥P) := by
        exact CFSG.natCard_sup_of_disjoint P0 P hPleN (by simpa [inf_comm] using hPinterP0)
      _ = p * p := by rw [hP0card, hPcard]
  calc
    Nat.card (↥A) = Nat.card (↥(P ⊔ P0)) := by rw [hA]
    _ = Nat.card (↥(P0 ⊔ P)) := by rw [sup_comm]
    _ = p * p := hcard
    _ = p ^ 2 := by ring

end CFSG.GorensteinWalter
