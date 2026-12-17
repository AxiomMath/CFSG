module

public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.Group
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.Sylow

/-!
# Supplementary lemmas for `Mathlib.Topology.EMetricSpace.PairReduction`

Lemmas about notions from `Mathlib.Topology.EMetricSpace.PairReduction` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u v

namespace CFSG

theorem card_iSup_of_iSupIndep {A : Type} [Group A] {ι : Type} [Fintype ι] {T : ι → Subgroup A}
    (hcomm : Pairwise fun i j => ∀ x y : A, x ∈ T i → y ∈ T j → Commute x y) (hind : iSupIndep T) :
    Nat.card ↥(⨆ i, T i) = ∏ i, Nat.card ↥(T i) := by
  have hinj := Subgroup.injective_noncommPiCoprod_of_iSupIndep (hcomm := hcomm) hind
  have hr : (Subgroup.noncommPiCoprod hcomm).range = ⨆ i, T i := Subgroup.noncommPiCoprod_range
  rw [← hr, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_pi]

theorem card_map_of_disjoint_ker {A B : Type*} [Group A] [Group B] (φ : A →* B)
    {E : Subgroup A} (h : Disjoint E φ.ker) : Nat.card (E.map φ) = Nat.card E := by
  have hinj : Function.Injective (φ.comp E.subtype) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hx' : (x : A) ∈ φ.ker := hx
    exact Subtype.ext (Subgroup.disjoint_def.mp h x.2 hx')
  have hrange : (φ.comp E.subtype).range = E.map φ := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← hrange]
  exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm

theorem closure_commute_eq_top_of_iSup {G : Type*} [Group G] (N : Subgroup G) (E₁ : Subgroup N)
    (h : (⨆ a ∈ E₁.map N.subtype, ⨆ (_ : a ≠ 1), N ⊓ Subgroup.centralizer ({a} : Set G)) = N) :
    Subgroup.closure {k : N | ∃ x ∈ E₁, x ≠ 1 ∧ k * x = x * k} = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hg : (g : G) ∈ ⨆ a ∈ E₁.map N.subtype, ⨆ (_ : a ≠ 1),
      N ⊓ Subgroup.centralizer ({a} : Set G) := by
    rw [h]
    exact g.2
  have hle : (⨆ a ∈ E₁.map N.subtype, ⨆ (_ : a ≠ 1), N ⊓ Subgroup.centralizer ({a} : Set G)) ≤
      (Subgroup.closure {k : N | ∃ x ∈ E₁, x ≠ 1 ∧ k * x = x * k}).map N.subtype := by
    refine iSup₂_le fun a ha => iSup_le fun ha1 => ?_
    obtain ⟨x, hx, rfl⟩ := ha
    have hx1 : x ≠ 1 := fun h => ha1 (by rw [h]; rfl)
    intro c hc
    obtain ⟨hcN, hcc⟩ := Subgroup.mem_inf.1 hc
    rw [Subgroup.mem_centralizer_singleton_iff] at hcc
    exact ⟨⟨c, hcN⟩, Subgroup.subset_closure ⟨x, hx, hx1, Subtype.ext hcc⟩, rfl⟩
  obtain ⟨s, hs, hsg⟩ := hle hg
  have hsg' : s = g := Subtype.ext hsg
  rw [← hsg']
  exact hs

open scoped Pointwise in
theorem commutingProduct_card {X : Type*} [Group X] (A B : Subgroup X)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hdisj : Disjoint A B) :
    Nat.card (A ⊔ B : Subgroup X) = Nat.card A * Nat.card B := by
  have hnormal : B ≤ Subgroup.normalizer (A : Set X) := fun b hb =>
    Subgroup.centralizer_le_normalizer _
      (Subgroup.mem_centralizer_iff.2 fun a ha => hcomm a ha b hb)
  let toSup : A × B → ↑(A ⊔ B) := fun z =>
    ⟨(z.1 : X) * (z.2 : X), Subgroup.mul_mem_sup z.1.2 z.2.2⟩
  have hinj : Function.Injective toSup := by
    intro x y hxy
    apply Subgroup.mul_injective_of_disjoint hdisj
    exact congrArg Subtype.val hxy
  have hsurj : Function.Surjective toSup := by
    intro z
    have hz : (z : X) ∈ (A : Set X) * (B : Set X) := by
      rw [← Subgroup.coe_mul_of_right_le_normalizer_left A B hnormal]
      exact z.2
    rcases hz with ⟨a, ha, b, hb, hab⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  calc
    Nat.card (A ⊔ B : Subgroup X) = Nat.card (A × B) :=
      Nat.card_congr (Equiv.ofBijective toSup ⟨hinj, hsurj⟩).symm
    _ = Nat.card A * Nat.card B := Nat.card_prod A B

open Subgroup in
theorem disjoint_map_of_injective {A G : Type*} [Group A] [Group G] {f : A →* G}
    (hf : Function.Injective f) {H K : Subgroup A} (h : Disjoint H K) :
    Disjoint (H.map f) (K.map f) := by
  rw [disjoint_iff, ← map_inf_eq _ _ _ hf, disjoint_iff.1 h, Subgroup.map_bot]

theorem disjoint_orbit_of_not_mem {A X : Type*} [Group A] [MulAction A X] {x y : X}
    (hy : y ∉ MulAction.orbit A x) : Disjoint (MulAction.orbit A x) (MulAction.orbit A y) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact hy (MulAction.orbit_eq_iff.mp ((MulAction.orbit_eq_iff.mpr h2).symm.trans
    (MulAction.orbit_eq_iff.mpr h1)))

theorem injOn_of_disjoint_kernel {G : Type u} {H : Type v} [Group G] [Group H]
    (homomorphism : G →* H) (subgroup : Subgroup G)
    (hdisjoint : Disjoint subgroup homomorphism.ker) :
    Set.InjOn homomorphism (subgroup : Set G) := by
  intro first hfirst second hsecond heq
  apply mul_inv_eq_one.mp
  apply Subgroup.disjoint_def.mp hdisjoint
    (subgroup.mul_mem hfirst (subgroup.inv_mem hsecond))
  apply MonoidHom.mem_ker.mpr
  rw [map_mul, map_inv, heq, mul_inv_cancel]

theorem mem_iSup_of_mulSingle_mem {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Type}
    [∀ i, Group (M i)] (S : ι → Subgroup (∀ j, M j)) (z : ∀ j, M j)
    (h : ∀ i, MonoidHom.mulSingle M i (z i) ∈ S i) : z ∈ ⨆ i, S i := by
  rw [← Finset.noncommProd_mulSingle z]
  exact Subgroup.noncommProd_mem _ _ (fun i _ => Subgroup.mem_iSup_of_mem i (h i))

theorem mem_normalizer_iSup {G : Type*} [Group G] {ι : Sort*} {U : ι → Subgroup G} {g : G}
    (h : ∀ i, g ∈ Subgroup.normalizer (U i : Set G)) :
    g ∈ Subgroup.normalizer ((⨆ i, U i : Subgroup G) : Set G) := by
  have key : ∀ g' : G, (∀ i, g' ∈ Subgroup.normalizer (U i : Set G)) →
      (⨆ i, U i) ≤ (⨆ i, U i).comap (MulAut.conj g').toMonoidHom := by
    intro g' hg'
    refine iSup_le fun i x hx => ?_
    show g' * x * g'⁻¹ ∈ ⨆ i, U i
    exact le_iSup U i ((Subgroup.mem_normalizer_iff.1 (hg' i) x).1 hx)
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => key g h hx, fun hx => ?_⟩
  have := key g⁻¹ (fun i => inv_mem (h i)) hx
  simpa [mul_assoc] using this

theorem ncard_iUnion_lt {α : Type*} (S : ℕ → Set α) : ∀ n, (∀ r < n, (S r).Finite) →
    (∀ r < n, ∀ r' < n, r ≠ r' → Disjoint (S r) (S r')) →
    (⋃ r ∈ Set.Iio n, S r).ncard = ((List.range n).map fun r => (S r).ncard).sum
  | 0, _, _ => by simp
  | n + 1, hfin, h => by
    have e : (⋃ r ∈ Set.Iio (n + 1), S r) = (⋃ r ∈ Set.Iio n, S r) ∪ S n := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨r, hr, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
        · exact Or.inl ⟨r, hr, hx⟩
        · exact Or.inr hx
      · rintro (⟨r, hr, hx⟩ | hx)
        · exact ⟨r, by omega, hx⟩
        · exact ⟨n, by omega, hx⟩
    have hd : Disjoint (⋃ r ∈ Set.Iio n, S r) (S n) := by
      rw [Set.disjoint_iUnion₂_left]
      intro r hr
      exact h r (by simp at hr; omega) n (by omega) (by simp at hr; omega)
    have hf : (⋃ r ∈ Set.Iio n, S r).Finite :=
      Set.Finite.biUnion (Set.finite_Iio n) (fun r hr => hfin r (by simp at hr; omega))
    rw [e, Set.ncard_union_eq hd hf (hfin n (by omega)),
      ncard_iUnion_lt S n (fun r hr => hfin r (by omega))
        (fun r hr r' hr' => h r (by omega) r' (by omega)),
      List.range_succ, List.map_append, List.sum_append]
    simp

open Subgroup in
theorem subgroupOf_iSup_of_le_minus {M : Type*} [Group M] {ι : Sort*} {A : ι → Subgroup M}
    {B : Subgroup M} (hA : ∀ j, A j ≤ B) :
    (⨆ j, A j).subgroupOf B = ⨆ j, (A j).subgroupOf B := by
  apply map_injective B.subtype_injective
  rw [subgroupOf_map_subtype, Subgroup.map_iSup, inf_eq_left.2 (iSup_le hA)]
  exact iSup_congr fun j => by rw [subgroupOf_map_subtype, inf_eq_left.2 (hA j)]

theorem wreath_uniq {G : Type*} [Group G] {A B : Subgroup G}
    (hdis : Disjoint A B) {a a' b b' : G} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B)
    (hb' : b' ∈ B) (h : a * b = a' * b') : a = a' ∧ b = b' := by
  have h1 : a'⁻¹ * a = b' * b⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, h]
  have hA : a'⁻¹ * a ∈ A := A.mul_mem (A.inv_mem ha') ha
  have hB : a'⁻¹ * a ∈ B := h1 ▸ B.mul_mem hb' (B.inv_mem hb)
  have h2 : a'⁻¹ * a = 1 := by
    have := hdis.le_bot ⟨hA, hB⟩
    simpa using this
  have h3 : a = a' := by
    rw [inv_mul_eq_one] at h2
    exact h2.symm
  refine ⟨h3, ?_⟩
  rw [h3] at h
  exact mul_left_cancel h

section

open Subgroup
variable {G : Type*} {G' : Type*} [Group G] [Group G']

theorem map_sSup_equiv (e : G ≃* G') (s : Set (Subgroup G)) :
    (sSup s).map e.toMonoidHom = sSup ((fun N : Subgroup G => N.map e.toMonoidHom) '' s) := by
  have h := OrderIso.map_sSup e.mapSubgroup s
  rw [MulEquiv.coe_mapSubgroup] at h
  rw [h, sSup_image]

end

section

open Subgroup
variable {G : Type} [Group G]

theorem mem_normalizer_iSup_of_forall {ι : Sort*} {A : ι → Subgroup G} {x : G}
    (h : ∀ i, x ∈ normalizer (A i : Set G)) : x ∈ normalizer ((⨆ i, A i : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_iSup]
  exact iSup_congr fun i => Subgroup.mem_normalizer_iff_map_conj_eq.mp (h i)

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem uc22p22r_mem_normalizer_iSup {ι : Type*} {F : ι → Subgroup G} {x : G}
    (h : ∀ i, x ∈ normalizer ((F i : Subgroup G) : Set G)) : x ∈ normalizer (((⨆ i, F i) : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_iSup]
  congr 1
  funext i
  exact Subgroup.mem_normalizer_iff_map_conj_eq.1 (h i)

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem le_normalizer_iSup_of_forall {ι : Sort*} {K : Subgroup X} {H : ι → Subgroup X}
    (h : ∀ i, K ≤ normalizer (H i : Set X)) : K ≤ normalizer ((⨆ i, H i : Subgroup X) : Set X) := by
  intro g hg
  rw [mem_normalizer_iff_map_conj_eq, Subgroup.map_iSup]
  exact iSup_congr fun i => mem_normalizer_iff_map_conj_eq.mp (h i hg)

end

section

open scoped Pointwise
open Subgroup QuotientGroup
variable {L : Type*} [Group L]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem card_map_mk_of_disjoint {N S : Subgroup L} [N.Normal] (hd : Disjoint S N) :
    Nat.card (S.map (mk' N)) = Nat.card S := by
  set g : ↥S →* L ⧸ N := (mk' N).comp S.subtype with hg
  have hker : g.ker = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxN : (x : L) ∈ N := by
      simpa [hg, MonoidHom.mem_ker, QuotientGroup.eq_one_iff] using hx
    exact Subgroup.mem_bot.2 (Subtype.ext (Subgroup.disjoint_def.1 hd x.2 hxN))
  have hrange : g.range = S.map (mk' N) := by
    ext y
    exact ⟨by rintro ⟨x, rfl⟩; exact ⟨(x : L), x.2, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
  rw [← hrange]
  exact (Nat.card_congr (MonoidHom.ofInjective ((MonoidHom.ker_eq_bot_iff g).1 hker)).toEquiv).symm

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem disjoint_zpowers {H : Subgroup G} {x : G} (hx3 : x ^ 3 = 1)
    (hxH : x ∉ H) : Disjoint H (Subgroup.zpowers x) := by
  rw [Subgroup.disjoint_def]
  intro y hyH hyx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyx
  have hx3' : x ^ (3 : ℤ) = 1 := by exact_mod_cast hx3
  rw [zpow_eq_zpow_emod k hx3'] at hyH ⊢
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with hk | hk | hk <;> rw [hk] at hyH ⊢
  · exact zpow_zero x
  · exact absurd (by simpa using hyH) hxH
  · exfalso
    apply hxH
    have h1 : x = (x ^ (2 : ℤ)) ^ (2 : ℤ) := by
      rw [← zpow_mul, show (2 : ℤ) * 2 = 1 + 3 by norm_num, zpow_add, hx3', mul_one, zpow_one]
    rw [h1]
    exact H.zpow_mem hyH 2

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem iSup_fin_two_eq (K : Fin 2 → Subgroup G) : (⨆ i, K i) = K 0 ⊔ K 1 :=
  le_antisymm (iSup_le fun i => by fin_cases i <;> simp) (sup_le (le_iSup K 0) (le_iSup K 1))

end

section

open scoped commutatorElement
variable {X : Type*} [Group X] [Finite X] {Cs : Set (Subgroup X)}

omit [Finite X] in
theorem sSup_eq_sup_diff {K : Subgroup X} (hK : K ∈ Cs) : sSup Cs = K ⊔ sSup (Cs \ {K}) := by
  have hCs : Cs = insert K (Cs \ {K}) := by
    ext s
    by_cases hs : s = K
    · subst hs; simp [hK]
    · simp [hs]
  calc sSup Cs = sSup (insert K (Cs \ {K})) := congrArg sSup hCs
    _ = K ⊔ sSup (Cs \ {K}) := sSup_insert

end

section

open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

theorem commute_of_forall_commute_sSup {S T : Set (Subgroup Γ)}
    (h : ∀ J₁ ∈ S, ∀ J₂ ∈ T, ∀ x ∈ J₁, ∀ y ∈ J₂, Commute x y) :
    ∀ x ∈ sSup S, ∀ y ∈ sSup T, Commute x y := by
  have h1 : ∀ J₁ ∈ S, sSup T ≤ Subgroup.centralizer (J₁ : Set Γ) := fun J₁ hJ₁ =>
    sSup_le fun J₂ hJ₂ y hy => Subgroup.mem_centralizer_iff.mpr fun x hx =>
      (h J₁ hJ₁ J₂ hJ₂ x hx y hy).eq
  have h2 : sSup S ≤ Subgroup.centralizer ((sSup T : Subgroup Γ) : Set Γ) :=
    sSup_le fun J₁ hJ₁ => Subgroup.le_centralizer_iff.mpr (h1 J₁ hJ₁)
  intro x hx y hy
  exact (Subgroup.mem_centralizer_iff.mp (h2 hx) y hy).symm

end

section

variable {G : Type*} [Group G] {ι : Type*}

theorem iSup_comm_of_pairwise (H : ι → Subgroup G) (hc : ∀ i j, ∀ a ∈ H i, ∀ b ∈ H j, a * b = b * a) :
    ∀ a ∈ ⨆ i, H i, ∀ b ∈ ⨆ i, H i, a * b = b * a := by
  have step : ∀ i, ∀ a ∈ H i, ∀ b ∈ ⨆ j, H j, a * b = b * a := by
    intro i a ha b hb
    have hle : (⨆ j, H j) ≤ Subgroup.centralizer ({a} : Set G) := by
      refine iSup_le fun j y hy => ?_
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact (hc i j a ha y hy).symm
    exact (Subgroup.mem_centralizer_singleton_iff.1 (hle hb)).symm
  intro a ha b hb
  induction ha using Subgroup.iSup_induction' with
  | hp i x hx => exact step i x hx b hb
  | h1 => simp
  | hmul x y _ _ hx hy =>
    calc x * y * b = x * (y * b) := by group
      _ = x * (b * y) := by rw [hy]
      _ = (x * b) * y := by group
      _ = (b * x) * y := by rw [hx]
      _ = b * (x * y) := by group

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem disjoint_zpowers_of_not_mem {H : Subgroup G} {x : G} (hx3 : x ^ 3 = 1) (hxH : x ∉ H) :
    Disjoint H (Subgroup.zpowers x) := by
  rw [Subgroup.disjoint_def]
  intro y hyH hyx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyx
  have hx3' : x ^ (3 : ℤ) = 1 := by exact_mod_cast hx3
  rw [zpow_eq_zpow_emod k hx3'] at hyH ⊢
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with hk | hk | hk <;> rw [hk] at hyH ⊢
  · exact zpow_zero x
  · exact absurd (by simpa using hyH) hxH
  · exfalso
    apply hxH
    have h1 : x = (x ^ (2 : ℤ)) ^ (2 : ℤ) := by
      rw [← zpow_mul, show (2 : ℤ) * 2 = 1 + 3 by norm_num, zpow_add, hx3', mul_one, zpow_one]
    rw [h1]
    exact H.zpow_mem hyH 2

omit [Finite G] in
theorem le_normalizer_iSup_finset {K : Subgroup G} (S : Finset (Subgroup G))
    (h : ∀ A ∈ S, K ≤ Subgroup.normalizer (A : Set G)) :
    K ≤ Subgroup.normalizer ((⨆ A ∈ S, A : Subgroup G) : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  simp only [Subgroup.map_iSup]
  exact iSup_congr fun A => iSup_congr fun hA =>
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (h A hA hg)

end

section

variable {K : Type*} [Group K]

end

section

variable {X : Type*} [Group X]

end

section

universe groupUniverse indexUniverse

theorem characteristic_iSup_map_mulAut {M : Type*} [Group M] (X : Subgroup M) :
    (⨆ α : MulAut M, X.map α.toMonoidHom).Characteristic := by
  rw [Subgroup.characteristic_iff_map_le]
  intro φ
  rw [Subgroup.map_iSup]
  refine iSup_le fun α => ?_
  rw [Subgroup.map_map]
  exact le_iSup (fun β : MulAut M => X.map β.toMonoidHom) (φ * α)

theorem disjoint_subgroupOf {G : Type*} [Group G]
    {A B N : Subgroup G} (h : A ⊓ B = ⊥) :
    Disjoint (A.subgroupOf N) (B.subgroupOf N) := by
  rw [Subgroup.disjoint_def]
  intro x hxA hxB
  apply Subtype.ext
  have hx : (x : G) ∈ A ⊓ B := ⟨hxA, hxB⟩
  rw [h, Subgroup.mem_bot] at hx
  exact hx

theorem disjoint_zpowers_of_center {G : Type} [Group G] {b₀ : G} {K : Subgroup G}
    (hKC : K ≤ Subgroup.centralizer ({b₀} : Set G)) (hcenter : Subgroup.center K = ⊥) :
    Disjoint (Subgroup.zpowers b₀) K := by
  rw [Subgroup.disjoint_def]
  intro x hx hxK
  have hxcenter : (⟨x, hxK⟩ : K) ∈ Subgroup.center K := by
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hcomm : Commute b₀ (y : G) := (Subgroup.mem_centralizer_singleton_iff.mp (hKC y.2)).symm
    exact (hcomm.zpow_left m).eq.symm
  rw [hcenter] at hxcenter
  simpa using hxcenter

theorem ggK1Dc_iSup_conj_mem {G : Type*} [Group G] {ι : Type*}
    (A : ι → Subgroup G)
    (hc : ∀ i j : ι, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, Commute a b) (i : ι) :
    ∀ c ∈ ⨆ j, A j, ∀ g ∈ A i, c * g * c⁻¹ ∈ A i := by
  intro c hc'
  refine Subgroup.iSup_induction A (C := fun c => ∀ g ∈ A i, c * g * c⁻¹ ∈ A i) hc' ?_ ?_ ?_
  · intro j y hy g hg
    by_cases hji : j = i
    · rw [← hji] at hg ⊢
      exact (A j).mul_mem ((A j).mul_mem hy hg) ((A j).inv_mem hy)
    · rw [(hc j i hji y hy g hg).eq, mul_inv_cancel_right]
      exact hg
  · intro g hg
    simpa using hg
  · intro u v hu hv g hg
    have e : u * v * g * (u * v)⁻¹ = u * (v * g * v⁻¹) * u⁻¹ := by group
    rw [e]
    exact hu _ (hv g hg)

theorem iSup_stable_of_stable {W : Type} [CommGroup W] {H : Subgroup (MulAut W)}
    {ι : Sort*} {f : ι → Subgroup W}
    (hf : ∀ i, ∀ x : ↥H, ∀ u ∈ f i, (x : MulAut W) u ∈ f i) :
    ∀ x : ↥H, ∀ u ∈ (⨆ i, f i), (x : MulAut W) u ∈ (⨆ i, f i) := by
  intro x u hu
  refine Subgroup.iSup_induction f hu (C := fun z => (x : MulAut W) z ∈ ⨆ i, f i) ?_ ?_ ?_
  · intro i z hz
    exact le_iSup f i (hf i x z hz)
  · rw [map_one]
    exact Subgroup.one_mem (⨆ i, f i)
  · intro a b ha hb
    rw [map_mul]
    exact Subgroup.mul_mem (⨆ i, f i) ha hb

theorem iSup_subgroupOf_self {G : Type*} [Group G] {ι : Type*} (U : ι → Subgroup G) :
    ⨆ i, (U i).subgroupOf (⨆ i, U i) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Subgroup.iSup_induction' with
  | hp i x hx => exact Subgroup.mem_iSup_of_mem i ((Subgroup.mem_subgroupOf).mpr hx)
  | h1 => exact one_mem _
  | hmul x y hx hy hx' hy' => exact mul_mem hx' hy'

theorem k2_iSup_le_normalizer_of_eq_or_comm {A : Type} [Group A] {ι : Type}
    {T : ι → Subgroup A}
    (hcomm : ∀ i j, T i = T j ∨ ∀ x ∈ T i, ∀ y ∈ T j, x * y = y * x) (i : ι) :
    (⨆ j, T j) ≤ Subgroup.normalizer (T i : Set A) := by
  refine iSup_le fun j => ?_
  rcases hcomm i j with h | h
  · rw [h]; exact Subgroup.le_normalizer
  · refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    intro y hy
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    exact h x hx y hy

theorem k329pc_pi_eq_iSup {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Type}
    [∀ i, Group (M i)] (S : (i : ι) → Subgroup (M i)) :
    Subgroup.pi Set.univ S = ⨆ i, (S i).map (MonoidHom.mulSingle M i) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.pi_le_iff]
    intro i
    exact le_iSup (fun i => (S i).map (MonoidHom.mulSingle M i)) i
  · refine iSup_le fun i => ?_
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    rw [Subgroup.mem_pi]
    intro j _
    rw [MonoidHom.mulSingle_apply]
    by_cases h : j = i
    · subst h; simpa using ha
    · rw [Pi.mulSingle_eq_of_ne h]; exact Subgroup.one_mem _

open scoped Pointwise commutatorElement in
open Subgroup in
theorem le_normalizer_iSup_map_conj {H : Type} [Group H] (Γ U : Subgroup H) :
    Γ ≤ Subgroup.normalizer
      (((⨆ g ∈ Γ, U.map (MulAut.conj g).toMonoidHom) : Subgroup H) : Set H) := by
  have key : ∀ r ∈ Γ, (⨆ g ∈ Γ, U.map (MulAut.conj g).toMonoidHom).map
      (MulAut.conj r).toMonoidHom ≤ ⨆ g ∈ Γ, U.map (MulAut.conj g).toMonoidHom := by
    intro r hr
    simp only [Subgroup.map_iSup, map_map]
    refine iSup₂_le fun g hg => le_iSup₂_of_le (r * g) (mul_mem hr hg) ?_
    have : (MulAut.conj r).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
        (MulAut.conj (r * g)).toMonoidHom := by
      ext w
      simp [MulAut.conj_apply, mul_assoc]
    rw [this]
  intro r hr
  rw [mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    exact key r hr ⟨h, hh, rfl⟩
  · intro hh
    have := key r⁻¹ (inv_mem hr) ⟨_, hh, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using this

open scoped Pointwise in
theorem lemma106_natCard_eq_mul_of_set_mul_disjoint
    {G : Type u} [Group G] [Finite G]
    {N A B : Subgroup G}
    (hN : (N : Set G) = (A : Set G) * (B : Set G))
    (hdisj : Disjoint A B) :
    Nat.card N = Nat.card A * Nat.card B := by
  let f : A × B → N := fun z =>
    ⟨(z.1 : G) * (z.2 : G), by
      change (z.1 : G) * (z.2 : G) ∈ (N : Set G)
      rw [hN]
      exact ⟨z.1, z.1.property, z.2, z.2.property, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subgroup.mul_injective_of_disjoint hdisj
      exact congrArg Subtype.val hxy
    · intro n
      have hn : (n : G) ∈ (A : Set G) * (B : Set G) := by
        rw [← hN]
        exact n.property
      rcases hn with ⟨a, ha, b, hb, hab⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  calc
    Nat.card N = Nat.card (A × B) :=
      Nat.card_congr (Equiv.ofBijective f hf).symm
    _ = Nat.card A * Nat.card B := Nat.card_prod A B

theorem mem_normalizer_sSup_of_map_mem_gn {Γ : Type*} [Group Γ]
    {𝒦 : Set (Subgroup Γ)} {g : Γ} (h : ∀ K ∈ 𝒦, K.map (MulAut.conj g).toMonoidHom ∈ 𝒦)
    (h' : ∀ K ∈ 𝒦, K.map (MulAut.conj g⁻¹).toMonoidHom ∈ 𝒦) :
    g ∈ Subgroup.normalizer ((sSup 𝒦 : Subgroup Γ) : Set Γ) := by
  have key : ∀ k : Γ, (∀ K ∈ 𝒦, K.map (MulAut.conj k).toMonoidHom ∈ 𝒦) →
      (sSup 𝒦).map (MulAut.conj k).toMonoidHom ≤ sSup 𝒦 := by
    intro k hk
    rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun K hK => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    exact le_sSup (hk K hK)
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => key g h ⟨x, hx, rfl⟩, fun hx => ?_⟩
  have h1 := key g⁻¹ h' ⟨_, hx, rfl⟩
  simpa [mul_assoc] using h1

lemma order_three_disjoint {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) (hA : Nat.card A = 3) (hB : Nat.card B = 3)
    (hne : A ≠ B) : Disjoint A B := by
  rw [disjoint_iff_inf_le]
  intro x hx
  by_contra hxne
  have horder : orderOf x = 3 := by
    have hd : orderOf x ∣ 3 := by
      have h := Subgroup.orderOf_dvd_natCard A hx.1
      simpa [hA] using h
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h3
    · exact False.elim (hxne (orderOf_eq_one_iff.mp h1))
    · exact h3
  have hAgen : Subgroup.zpowers x = A := by
    apply Subgroup.eq_of_le_of_card_ge
    · exact Subgroup.zpowers_le.mpr hx.1
    · rw [Nat.card_zpowers, horder, hA]
  have hBgen : Subgroup.zpowers x = B := by
    apply Subgroup.eq_of_le_of_card_ge
    · exact Subgroup.zpowers_le.mpr hx.2
    · rw [Nat.card_zpowers, horder, hB]
  exact hne (hAgen.symm.trans hBgen)

theorem pow_eq_one_of_mem_iSup {Ω : Type*} [Group Ω] (n : ℕ)
    (𝓕 : Finset (Subgroup Ω)) (hn : ∀ H ∈ 𝓕, ∀ x ∈ H, x ^ n = 1)
    (hc : ∀ H ∈ 𝓕, ∀ H' ∈ 𝓕, H ≠ H' → ∀ a ∈ H, ∀ b ∈ H', a * b = b * a) :
    ∀ x ∈ ⨆ H ∈ 𝓕, H, x ^ n = 1 := by
  classical
  induction 𝓕 using Finset.induction_on with
  | empty =>
    intro x hx
    have : (⨆ H ∈ (∅ : Finset (Subgroup Ω)), H) = ⊥ := by simp
    rw [this, Subgroup.mem_bot] at hx
    rw [hx, one_pow]
  | insert H₀ 𝓕 hH₀ ih =>
    intro x hx
    rw [Finset.iSup_insert] at hx
    have hn' : ∀ H ∈ 𝓕, ∀ x ∈ H, x ^ n = 1 := fun H hH => hn H (Finset.mem_insert_of_mem hH)
    have hc' : ∀ H ∈ 𝓕, ∀ H' ∈ 𝓕, H ≠ H' → ∀ a ∈ H, ∀ b ∈ H', a * b = b * a :=
      fun H hH H' hH' => hc H (Finset.mem_insert_of_mem hH) H' (Finset.mem_insert_of_mem hH')
    have hK : (⨆ H ∈ 𝓕, H) ≤ Subgroup.centralizer (H₀ : Set Ω) := by
      refine iSup₂_le fun H hH b hb => ?_
      rw [Subgroup.mem_centralizer_iff]
      intro a ha
      have hne : H₀ ≠ H := fun h => hH₀ (h ▸ hH)
      exact hc H₀ (Finset.mem_insert_self _ _) H (Finset.mem_insert_of_mem hH) hne a ha b hb
    have hnorm : (⨆ H ∈ 𝓕, H) ≤ Subgroup.normalizer (H₀ : Set Ω) :=
      hK.trans (Subgroup.centralizer_le_normalizer _)
    have hx' : x ∈ ((H₀ ⊔ ⨆ H ∈ 𝓕, H : Subgroup Ω) : Set Ω) := hx
    rw [Subgroup.coe_mul_of_right_le_normalizer_left H₀ _ hnorm] at hx'
    obtain ⟨h, hh, k, hk, rfl⟩ := hx'
    have hcomm : Commute h k := Subgroup.mem_centralizer_iff.1 (hK hk) h hh
    rw [hcomm.mul_pow, hn H₀ (Finset.mem_insert_self _ _) h hh, ih hn' hc' k hk, one_mul]

theorem s15_semiBot_iSup_map_conj_normal {A : Type*} [Group A] {K B : Subgroup A}
    (hKB : K ≤ B) :
    ((⨆ φ : B, K.map (MulAut.conj (φ : A)).toMonoidHom).subgroupOf B).Normal := by
  classical
  set X : Subgroup A := ⨆ φ : B, K.map (MulAut.conj (φ : A)).toMonoidHom with hX
  have hXB : X ≤ B := by
    refine iSup_le fun φ => ?_
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.1 hx
    exact B.mul_mem (B.mul_mem φ.2 (hKB hc)) (B.inv_mem φ.2)
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hXB]
  have hfwd : ∀ b ∈ B, ∀ x ∈ X, MulAut.conj b x ∈ X := by
    intro b hb x hx
    have hx' : x ∈ ⨆ φ : B, K.map (MulAut.conj (φ : A)).toMonoidHom := by
      rw [hX] at hx; exact hx
    refine Subgroup.iSup_induction (fun φ : B => K.map (MulAut.conj (φ : A)).toMonoidHom)
      (C := fun z => MulAut.conj b z ∈ X) hx' ?_ ?_ ?_
    · intro φ c hc
      obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.1 hc
      have h1 : MulAut.conj b ((MulEquiv.toMonoidHom (MulAut.conj (φ : A))) d) =
          (MulEquiv.toMonoidHom (MulAut.conj (((⟨b * φ, B.mul_mem hb φ.2⟩ : B)) : A))) d := by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
      rw [h1]
      exact Subgroup.mem_iSup_of_mem ⟨b * φ, B.mul_mem hb φ.2⟩
        (Subgroup.mem_map_of_mem _ hd)
    · simp
    · intro x y hx hy
      rw [map_mul]
      exact X.mul_mem hx hy
  intro b hb
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact hfwd b hb x hx
  · intro hx
    have hb' : b⁻¹ ∈ B := B.inv_mem hb
    have h1 := hfwd b⁻¹ hb' (b * x * b⁻¹) hx
    rwa [show MulAut.conj b⁻¹ (b * x * b⁻¹) = x by
      simp only [MulAut.conj_apply]; group] at h1

open scoped commutatorElement Pointwise in
open Subgroup in
theorem s16h_iSup_subgroupOf {A : Type} [Group A] {S : Subgroup A}
    {ι : Sort*} (H : ι → Subgroup A) (hH : ∀ i, H i ≤ S) :
    (⨆ i, H i).subgroupOf S = ⨆ i, (H i).subgroupOf S := by
  apply Subgroup.map_injective (Subgroup.subtype_injective S)
  rw [Subgroup.subgroupOf_map_subtype, Subgroup.map_iSup]
  rw [show (⨆ i, map S.subtype ((H i).subgroupOf S)) = ⨆ i, H i by
    apply iSup_congr
    intro i
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 (hH i)]]
  exact inf_eq_left.2 (iSup_le hH)

lemma s16t_l4f_disjoint_zpowers_of_prime {H : Type*} [Group H] {p : ℕ} (hp : p.Prime)
    {a b : H} (ha : a ^ p = 1) (ha1 : a ≠ 1) (hain : a ∉ Subgroup.zpowers b) :
    Disjoint (Subgroup.zpowers a) (Subgroup.zpowers b) := by
  rw [Subgroup.disjoint_def]
  intro x hxa hxb
  by_contra hx1
  have : Fact p.Prime := ⟨hp⟩
  have hoa : orderOf a = p := orderOf_eq_prime ha ha1
  have hdvd : orderOf x ∣ p := by
    rw [← hoa]
    exact orderOf_dvd_of_mem_zpowers hxa
  have hox : orderOf x = p := by
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · exact absurd (orderOf_eq_one_iff.mp h1) hx1
    · exact h1
  have : Finite (Subgroup.zpowers a) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, ha⟩).finite_zpowers
  have heq : Subgroup.zpowers x = Subgroup.zpowers a :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hxa)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hoa, hox])
  have hax : a ∈ Subgroup.zpowers x := heq ▸ Subgroup.mem_zpowers a
  exact hain (Subgroup.zpowers_le.2 hxb hax)

theorem sSupIndep_insert_of_disjoint_of_irreducible {α : Type*} [CompleteLattice α] [IsModularLattice α]
    {s : Set α} {a : α} (hs : sSupIndep s) (ha : a ∉ s) (hd : Disjoint a (sSup s)) :
    sSupIndep (insert a s) := by
  intro b hb
  rcases hb with rfl | hb
  · rwa [Set.insert_sdiff_of_mem s (Set.mem_singleton b), Set.sdiff_singleton_eq_self ha]
  · have hba : a ∉ ({b} : Set α) := fun h => ha (Set.mem_singleton_iff.mp h ▸ hb)
    rw [Set.insert_sdiff_of_notMem s hba, sSup_insert]
    have h2 : Disjoint (b ⊔ sSup (s \ {b})) a :=
      (hd.mono_right (sup_le (le_sSup hb) (sSup_le_sSup Set.sdiff_subset))).symm
    have h := (hs hb).disjoint_sup_right_of_disjoint_sup_left h2
    rwa [sup_comm] at h

section

open Multiplicative
variable {G : Type} [Group G]

lemma le_join_of_mem {L K : Subgroup G} {𝒦 : Finset (Subgroup G)} (hK : K ∈ 𝒦) :
    K ≤ L ⊔ ⨆ K' ∈ 𝒦, K' :=
  le_sup_of_le_right (le_iSup₂_of_le K hK le_rfl)

end

section

open Subgroup
variable {T : Type} [CommGroup T] [Finite T]

omit [Finite T] in
theorem s16t_ten_decomp_unique {A B : Subgroup T} (hd : Disjoint A B)
    {u u' : T} (hu : u ∈ A) (hu' : u' ∈ A) {v v' : T} (hv : v ∈ B) (hv' : v' ∈ B)
    (h : u * v = u' * v') : u = u' ∧ v = v' := by
  have hkey : u⁻¹ * u' = v * v'⁻¹ := by
    calc u⁻¹ * u' = u⁻¹ * u' * (v' * v'⁻¹) := by group
      _ = u⁻¹ * (u' * v') * v'⁻¹ := by group
      _ = u⁻¹ * (u * v) * v'⁻¹ := by rw [← h]
      _ = v * v'⁻¹ := by group
  have hmem : u⁻¹ * u' ∈ A ⊓ B :=
    ⟨A.mul_mem (A.inv_mem hu) hu', by rw [hkey]; exact B.mul_mem hv (B.inv_mem hv')⟩
  rw [hd.eq_bot, Subgroup.mem_bot] at hmem
  have hu_eq : u = u' := inv_mul_eq_one.1 hmem
  refine ⟨hu_eq, ?_⟩
  have hv_eq : v * v'⁻¹ = 1 := by rw [← hkey, hu_eq]; exact inv_mul_cancel u'
  exact mul_inv_eq_one.1 hv_eq

end

section

open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem s16h_e3_iSup_ne_zero (I : Fin 3 → Subgroup W) :
    (⨆ (j : Fin 3) (_ : j ≠ 0), I j) = I 1 ⊔ I 2 := by
  refine le_antisymm (iSup₂_le fun j hj => ?_)
    (sup_le (le_iSup₂_of_le 1 (by decide) le_rfl)
      (le_iSup₂_of_le 2 (by decide) le_rfl))
  fin_cases j
  · exact absurd rfl hj
  · exact le_sup_left
  · exact le_sup_right

end

section

open scoped Matrix
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
theorem s16h_e3_l3_iSup_inv {B : Subgroup (MulAut V)} {ι : Sort*} (I : ι → Subgroup V)
    (hinv : ∀ i, ∀ b ∈ B, ∀ x ∈ I i, b x ∈ I i) : ∀ b ∈ B, ∀ x ∈ ⨆ i, I i, b x ∈ ⨆ i, I i := by
  intro b hb x hx
  refine Subgroup.iSup_induction I (C := fun x => b x ∈ ⨆ i, I i) hx (fun i y hy => ?_) ?_ ?_
  · exact (le_iSup I i) (hinv i b hb y hy)
  · rw [map_one]; exact Subgroup.one_mem _
  · intro y z hy hz
    rw [map_mul]
    exact Subgroup.mul_mem _ hy hz

end

section

open scoped Pointwise
variable {G : Type*} [Group G]

theorem le_normalizer_iSup_of_le {ι : Sort*} {X : Subgroup G} {H : ι → Subgroup G}
    (h : ∀ i, X ≤ Subgroup.normalizer (H i)) :
    X ≤ Subgroup.normalizer ((⨆ i, H i : Subgroup G) : Set G) :=
  (le_iInf h).trans (Subgroup.iInf_normalizer_le_normalizer_iSup H)

end

section

open scoped Pointwise
variable {Γ : Type*} [Group Γ] {Q : Type*} [CommGroup Q] [MulDistribMulAction Γ Q]

theorem smul_iSup_subgroup {ι : Sort*} (g : Γ) (R : ι → Subgroup Q) :
    g • (⨆ i, R i) = ⨆ i, g • R i := by
  have h : ∀ T : Subgroup Q, g • T = T.map (MulDistribMulAction.toMonoidHom Q g) := fun T => rfl
  rw [h, Subgroup.map_iSup]
  exact iSup_congr fun i => (h (R i)).symm

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem iSup_subgroupOf_eq {H : Subgroup X} (S : Finset (Subgroup X))
    (hle : ∀ L ∈ S, L ≤ H) : ⨆ L ∈ S, L.subgroupOf H = (⨆ L ∈ S, L).subgroupOf H := by
  apply Subgroup.map_injective H.subtype_injective
  rw [Subgroup.map_subgroupOf_eq_of_le (iSup₂_le hle)]
  simp only [Subgroup.map_iSup]
  exact iSup_congr fun L => iSup_congr fun hL => Subgroup.map_subgroupOf_eq_of_le (hle L hL)

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem iSup_fin_three_subgroup (f : Fin 3 → Subgroup G) : ⨆ k, f k = f 0 ⊔ f 1 ⊔ f 2 := by
  apply le_antisymm
  · refine iSup_le fun k => ?_
    fin_cases k
    · exact le_sup_left.trans le_sup_left
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
  · exact sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2)

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

end

section

open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem sk_mem_normalizer_sSup {𝒳 : Set (Subgroup G)} {g : G}
    (h : ∀ L ∈ 𝒳, g ∈ Subgroup.normalizer (L : Set G)) :
    g ∈ Subgroup.normalizer ((sSup 𝒳 : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, (Subgroup.gc_map_comap _).l_sSup, sSup_eq_iSup]
  exact iSup_congr fun L => iSup_congr fun hL => Subgroup.mem_normalizer_iff_map_conj_eq.mp (h L hL)

end

section

variable {GroupType : Type groupUniverse} [Group GroupType]

theorem normalizes_iSup {Index : Sort indexUniverse}
    (actor : Subgroup GroupType) (family : Index → Subgroup GroupType)
    (invariant : ∀ index, actor ≤ Subgroup.normalizer (family index : Set GroupType)) :
    actor ≤ Subgroup.normalizer ((⨆ index, family index : Subgroup GroupType) : Set GroupType) :=
  (le_iInf invariant).trans (Subgroup.iInf_normalizer_le_normalizer_iSup family)

end

section

variable {K : Type} [Group K]

theorem le_iSup_planes_of_card {p : ℕ} [Fact p.Prime] [Finite K] (U : Subgroup K)
    {n : ℕ} (hn : 2 ≤ n) (hcard : Nat.card U = p ^ n) (hexp : ∀ x ∈ U, x ^ p = 1) :
    U ≤ ⨆ (E : Subgroup K) (_ : E ≤ U ∧ Nat.card E = p ^ 2 ∧ ∀ y ∈ E, y ^ p = 1), E := by
  intro x hx
  by_cases hx1 : x = 1
  · rw [hx1]
    exact one_mem _
  have hord : orderOf (⟨x, hx⟩ : U) = p := by
    apply orderOf_eq_prime
    · exact Subtype.ext (hexp x hx)
    · intro h
      exact hx1 (congrArg Subtype.val h)
  have hH : Nat.card (Subgroup.zpowers (⟨x, hx⟩ : U)) = p ^ 1 := by
    rw [Nat.card_zpowers, hord, pow_one]
  have hdvd : p ^ (1 + 1) ∣ Nat.card U := by
    rw [hcard]
    exact pow_dvd_pow p (by omega)
  obtain ⟨E', hE'card, hE'le⟩ := Sylow.exists_subgroup_card_pow_succ hdvd hH
  have hxE : x ∈ E'.map U.subtype := ⟨⟨x, hx⟩, hE'le (Subgroup.mem_zpowers _), rfl⟩
  refine Subgroup.mem_iSup_of_mem (E'.map U.subtype) (Subgroup.mem_iSup_of_mem ?_ hxE)
  exact ⟨Subgroup.map_subtype_le _,
    by rw [Subgroup.card_map_of_injective U.subtype_injective, hE'card],
    fun y hy => by
      obtain ⟨y', -, rfl⟩ := hy
      exact hexp y' y'.2⟩

end

section

variable {W : Type} [CommGroup W]

theorem map_sSup_eq_of_maps {S : Set (Subgroup (MulAut W))} {g : MulAut W}
    (h : ∀ A ∈ S, A.map (MulAut.conj g).toMonoidHom ∈ S)
    (h' : ∀ A ∈ S, A.map (MulAut.conj g⁻¹).toMonoidHom ∈ S) :
    (sSup S).map (MulAut.conj g).toMonoidHom = sSup S := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun A hA => ?_
    exact Subgroup.map_le_iff_le_comap.mp (le_sSup (h A hA))
  · have h2 : (sSup S).map (MulAut.conj g⁻¹).toMonoidHom ≤ sSup S := by
      rw [Subgroup.map_le_iff_le_comap]
      refine sSup_le fun A hA => ?_
      exact Subgroup.map_le_iff_le_comap.mp (le_sSup (h' A hA))
    have h3 : ((sSup S).map (MulAut.conj g⁻¹).toMonoidHom).map
        (MulAut.conj g).toMonoidHom ≤ (sSup S).map (MulAut.conj g).toMonoidHom :=
      Subgroup.map_mono h2
    have hcomp : (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom =
        MonoidHom.id (MulAut W) := by
      ext x
      simp [MulAut.conj_apply, mul_assoc]
    rwa [Subgroup.map_map, hcomp, Subgroup.map_id] at h3

end

end

end CFSG

end

namespace CFSG.StandardType

public theorem ggK1Dc_iSup_normal {G : Type*} [Group G] {ι : Type*}
    (A : ι → Subgroup G)
    (hc : ∀ i j : ι, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, Commute a b) (i : ι) :
    ((A i).subgroupOf (⨆ j, A j)).Normal := by
  rw [Subgroup.normal_subgroupOf_iff (le_iSup A i)]
  intro h k hh hk
  exact ggK1Dc_iSup_conj_mem A hc i k hk h hh

end CFSG.StandardType
