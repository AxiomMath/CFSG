module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Order.CompletePartialOrder
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.FieldTheory.Normal.Defs

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.GroupAction.ConjAct`

Lemmas about notions from `Mathlib.GroupTheory.GroupAction.ConjAct` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

open scoped commutatorElement in
open Subgroup in
theorem centralizer_eq_comap {E : Type*} [Group E] (y : E) :
    centralizer ({y} : Set E) =
      (MulAction.stabilizer (ConjAct E) y).comap
        (ConjAct.toConjAct : E ≃* ConjAct E).toMonoidHom := by
  ext g
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, Subgroup.mem_comap,
    MulAction.mem_stabilizer_iff, MulEquiv.coe_toMonoidHom, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct]
  rw [mul_inv_eq_iff_eq_mul]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

open Subgroup in
theorem conjNormal_injective_of_centralizer_eq_bot {H : Type} [Group H] (G : Subgroup H) [G.Normal]
    (hC : centralizer (G : Set H) = ⊥) :
    Function.Injective (MulAut.conjNormal : H →* MulAut G) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro t ht
  rw [← hC, mem_centralizer_iff]
  intro g hg
  have h1 := congrArg (fun φ : MulAut G => ((φ ⟨g, hg⟩ : G) : H)) (MonoidHom.mem_ker.mp ht)
  simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h1
  calc g * t = t * g * t⁻¹ * t := by rw [h1]
    _ = t * g := by group

theorem conjNormal_of_mem {X : Type*} [Group X] {F : Subgroup X} [F.Normal] {f : X}
    (hf : f ∈ F) :
    MulAut.conjNormal f = MulAut.conj (⟨f, hf⟩ : F) := by
  refine MulEquiv.ext fun x => Subtype.ext ?_
  rw [MulAut.conjNormal_apply, MulAut.conj_apply]
  rfl

theorem conj_inv_mem_zpowers {M : Type*} [Group M] [Finite M] {a d : M}
    (h : a * d * a⁻¹ ∈ Subgroup.zpowers d) : a⁻¹ * d * a ∈ Subgroup.zpowers d := by
  have hle : Subgroup.zpowers (a * d * a⁻¹) ≤ Subgroup.zpowers d := Subgroup.zpowers_le.mpr h
  have heq : Subgroup.zpowers (a * d * a⁻¹) = Subgroup.zpowers d := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, ← MulAut.conj_apply, MulEquiv.orderOf_eq]
  have hd : d ∈ Subgroup.zpowers (a * d * a⁻¹) := heq ▸ Subgroup.mem_zpowers d
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hd
  rw [conj_zpow] at hk
  have e : a⁻¹ * d * a = d ^ k := by
    calc a⁻¹ * d * a = a⁻¹ * (a * d ^ k * a⁻¹) * a := by rw [hk]
      _ = d ^ k := by group
  rw [e]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers d) k

theorem fus_mem_normalizer_of_conj_mem {G : Type} [Group G] [Finite G] {c y : G}
    (h : y⁻¹ * c * y ∈ Subgroup.zpowers c) :
    y ∈ Subgroup.normalizer (Subgroup.zpowers c : Set G) := by
  rw [← Subgroup.inv_mem_iff]
  apply Subgroup.mem_normalizer_fintype
  intro n hn
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have e : y⁻¹ * c ^ k * y⁻¹⁻¹ = (y⁻¹ * c * y⁻¹⁻¹) ^ k := conj_zpow.symm
  have h' : y⁻¹ * c * y⁻¹⁻¹ ∈ Subgroup.zpowers c := by
    rw [inv_inv]
    exact h
  rw [e]
  exact (Subgroup.zpowers c).zpow_mem h' k

theorem isCyclic_of_comparable_finite {G : Type*} [Group G] [Finite G]
    (h : ∀ x y : G, x ∈ Subgroup.zpowers y ∨ y ∈ Subgroup.zpowers x) : IsCyclic G := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨g, -, hg⟩ := Finset.exists_max_image (Finset.univ : Finset G) (fun x => orderOf x)
    ⟨1, Finset.mem_univ _⟩
  refine isCyclic_iff_exists_zpowers_eq_top.2 ⟨g, eq_top_iff.2 fun y _ => ?_⟩
  rcases h y g with hy | hy
  · exact hy
  · have hle : Subgroup.zpowers g ≤ Subgroup.zpowers y := (Subgroup.zpowers_le).2 hy
    have hcard : Nat.card (Subgroup.zpowers y) ≤ Nat.card (Subgroup.zpowers g) := by
      rw [Nat.card_zpowers, Nat.card_zpowers]
      exact hg y (Finset.mem_univ _)
    rw [Subgroup.eq_of_le_of_card_ge hle hcard]
    exact Subgroup.mem_zpowers y

open scoped commutatorElement in
open Subgroup in
theorem ker_conjNormal_eq {X : Type} [Group X] (N : Subgroup X) [N.Normal] :
    (MulAut.conjNormal : X →* MulAut N).ker = centralizer (N : Set X) := by
  ext x
  rw [MonoidHom.mem_ker, mem_centralizer_iff]
  constructor
  · intro h n hn
    have := congrArg (fun f : MulAut N => (f ⟨n, hn⟩ : N).1) h
    simp only [MulAut.conjNormal_apply, MulAut.one_apply] at this
    calc n * x = (x * n * x⁻¹) * x := by rw [this]
      _ = x * n := by group
  · intro h
    ext ⟨n, hn⟩
    simp only [MulAut.conjNormal_apply, MulAut.one_apply]
    rw [← h n hn, mul_inv_cancel_right]

theorem mem_normalizer_zpowers_of_mul_eq {G : Type*} [Group G] [Finite G] {r x : G} {e : Nat}
    (h : x * r = r ^ e * x) : x ∈ Subgroup.normalizer (Subgroup.zpowers r : Set G) := by
  have hc : MulAut.conj x r = r ^ e := by
    rw [MulAut.conj_apply, h, mul_inv_cancel_right]
  have hle : (Subgroup.zpowers r).map (MulAut.conj x).toMonoidHom ≤ Subgroup.zpowers r := by
    rw [MonoidHom.map_zpowers]
    exact Subgroup.zpowers_le.2 (by
      change MulAut.conj x r ∈ _
      rw [hc]
      exact Subgroup.npow_mem_zpowers r e)
  have heq : (Subgroup.zpowers r).map (MulAut.conj x).toMonoidHom = Subgroup.zpowers r :=
    Subgroup.eq_of_le_of_card_ge hle
      (Subgroup.card_map_of_injective (MulAut.conj x).injective).ge
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    have : MulAut.conj x y ∈ (Subgroup.zpowers r).map (MulAut.conj x).toMonoidHom :=
      Subgroup.mem_map_of_mem _ hy
    rw [heq, MulAut.conj_apply] at this
    exact this
  · intro hy
    rw [← heq] at hy
    obtain ⟨y', hy', hyy⟩ := Subgroup.mem_map.1 hy
    change MulAut.conj x y' = x * y * x⁻¹ at hyy
    rw [MulAut.conj_apply] at hyy
    have : y' = y := by simpa using hyy
    rwa [← this]

theorem mem_zpowers_of_pow_three_ch615 {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] {w z : Q}
    (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) (hz3 : z ^ 3 = 1) : z ∈ Subgroup.zpowers w := by
  classical
  have := Fintype.ofFinite Q
  have hcard := IsCyclic.card_pow_eq_one_le (α := Q) (n := 3) (by norm_num)
  have hw2 : w ^ 2 ≠ 1 := by
    intro h
    apply hw1
    have : w = w ^ 3 * (w ^ 2)⁻¹ := by group
    rw [this, hw3, h, inv_one, one_mul]
  have hww : w ≠ w ^ 2 := by
    intro h
    apply hw1
    have : w = w ^ 2 * w⁻¹ := by group
    rw [this, ← h, mul_inv_cancel]
  by_contra hz
  have hz0 : z ≠ 1 := fun h => hz (h ▸ Subgroup.one_mem _)
  have hzw : z ≠ w := fun h => hz (h ▸ Subgroup.mem_zpowers w)
  have hzw2 : z ≠ w ^ 2 := fun h => hz (h ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers w) 2)
  have hsub : ({z, 1, w, w ^ 2} : Finset Q) ⊆ Finset.univ.filter (fun a : Q => a ^ 3 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ha with rfl | rfl | rfl | rfl
    · exact hz3
    · exact one_pow 3
    · exact hw3
    · rw [← pow_mul, mul_comm, pow_mul, hw3, one_pow]
  have h4 : ({z, 1, w, w ^ 2} : Finset Q).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hww]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hw1.symm, hw2.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hz0, hzw, hzw2⟩
  have := Finset.card_le_card hsub
  omega

open scoped Pointwise in
open Subgroup in
theorem normalizer_zpowers_of_conj_mem {G : Type*} [Group G] [Finite G] {g x : G}
    (h : g * x * g⁻¹ ∈ zpowers x) : g ∈ normalizer (zpowers x : Set G) := by
  have hle : (zpowers x).map (MulAut.conj g).toMonoidHom ≤ zpowers x := by
    rw [MonoidHom.map_zpowers, zpowers_le]
    exact h
  have heq : (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers x :=
    Subgroup.eq_of_le_of_card_ge hle (by
      rw [card_map_of_injective (MulAut.conj g).injective])
  rw [mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    rw [← heq]
    exact ⟨y, hy, rfl⟩
  · intro hy
    rw [← heq] at hy
    obtain ⟨w, hw, hwy⟩ := hy
    have : w = y := by
      have := congrArg (fun z => g⁻¹ * z * g) hwy
      simpa [MulAut.conj_apply, mul_assoc] using this
    rw [← this]; exact hw

theorem rho_mem_normalizer {Y : Type} [Group Y] {K : Subgroup Y} [K.Normal] {T : Subgroup Y} {g : Y}
    (hg : g ∈ Subgroup.normalizer (T : Set Y)) :
    (MulAut.conjNormal (H := K) g) ∈
      Subgroup.normalizer ((T.map (MulAut.conjNormal (H := K)) : Subgroup (MulAut ↥K)) : Set (MulAut ↥K)) := by
  rw [Subgroup.mem_normalizer_iff] at hg ⊢
  intro h
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨g * t * g⁻¹, (hg t).1 ht, ?_⟩
    simp
  · rintro ⟨t, ht, hth⟩
    refine ⟨g⁻¹ * t * g, (hg (g⁻¹ * t * g)).2 (by simpa [mul_assoc] using ht), ?_⟩
    have : h = (MulAut.conjNormal (H := K) g)⁻¹ * (MulAut.conjNormal (H := K) g * h *
        (MulAut.conjNormal (H := K) g)⁻¹) * MulAut.conjNormal (H := K) g := by group
    rw [this, ← hth]
    simp [mul_assoc]

section

open Matrix
variable {G : Type} [Group G] [Finite G]

theorem mem_normalizer_zpowers {g d : G} (h : g * d * g⁻¹ ∈ Subgroup.zpowers d) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers d : Set G) := by
  refine Subgroup.mem_normalizer_fintype fun z hz => ?_
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  rw [← conj_zpow]
  exact Subgroup.zpow_mem _ h k

end

section

open Pointwise
variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem conjAct_smul_set (g : G) (S : Set G) :
    ConjAct.toConjAct g • S = MulAut.conj g '' S := by
  rw [← Set.image_smul]; rfl

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem conj_eq_inv_of_inf_centralizer_eq_bot {U : Subgroup G} {s : G} (hs : s * s = 1)
    (hU : ∀ u ∈ U, s * u * s⁻¹ ∈ U) (hfix : U ⊓ centralizer ({s} : Set G) = ⊥) :
    ∀ u ∈ U, s * u * s⁻¹ = u⁻¹ := by
  let φ : U →* U :=
    { toFun := fun a => ⟨s * (a : G) * s⁻¹, hU a a.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_assoc] }
  have hφ : MonoidHom.FixedPointFree φ := by
    intro a ha
    have h : s * (a : G) * s⁻¹ = a := congrArg Subtype.val ha
    have hmem : (a : G) ∈ U ⊓ centralizer ({s} : Set G) := by
      refine ⟨a.2, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      calc (a : G) * s = s * (a : G) * s⁻¹ * s := by rw [h]
        _ = s * (a : G) := by group
    rw [hfix, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  have hinv : Function.Involutive φ := by
    intro a
    apply Subtype.ext
    change s * (s * (a : G) * s⁻¹) * s⁻¹ = a
    have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
    rw [hs']
    calc s * (s * (a : G) * s) * s = (s * s) * (a : G) * (s * s) := by group
      _ = a := by rw [hs]; group
  have h := MonoidHom.FixedPointFree.coe_eq_inv_of_involutive hφ hinv
  intro u hu
  exact congrArg Subtype.val (congrFun h ⟨u, hu⟩)

end

section

open Subgroup
variable {G : Type} [Group G]

theorem gens_exists_pow [Finite G] {ρ x : G} (hx : x ∈ zpowers ρ) : ∃ k : ℕ, x = ρ ^ k := by
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff x ρ).1 (mem_powers_iff_mem_zpowers.2 hx)
  exact ⟨k, hk.symm⟩

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem mem_zpowers_of_isCyclic {Z : Subgroup G} (hZ : IsCyclic Z) {x z : G}
    (hxZ : x ∈ Z) (hzZ : z ∈ Z) (hx1 : x ≠ 1) (hx3 : x ^ 3 = 1) (hz3 : z ^ 3 = 1) :
    z ∈ zpowers x := by
  by_cases hz1 : z = 1
  · rw [hz1]
    exact one_mem _
  have hxo : orderOf x = 3 := orderOf_eq_prime hx3 hx1
  have hzo : orderOf z = 3 := orderOf_eq_prime hz3 hz1
  have h := (IsCyclic.subgroup_eq_iff_card_eq (G := Z) (H := zpowers (⟨x, hxZ⟩ : Z))
    (K := zpowers (⟨z, hzZ⟩ : Z))).2 (by
      rw [Nat.card_zpowers, Nat.card_zpowers, Subgroup.orderOf_mk, Subgroup.orderOf_mk, hxo, hzo])
  have hz' : (⟨z, hzZ⟩ : Z) ∈ zpowers (⟨x, hxZ⟩ : Z) := by
    rw [h]
    exact mem_zpowers _
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hz'
  exact mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩

end

section

open Subgroup
variable {P : Type*} [Group P]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem ker_conjNormal (B : Subgroup P) [B.Normal] :
    (MulAut.conjNormal (G := P) (H := B)).ker = centralizer (B : Set P) := by
  ext x
  simp only [MonoidHom.mem_ker, mem_centralizer_iff]
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · have h2 := congrArg (fun f => (f (⟨a, ha⟩ : ↥B) : P)) h
    simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h2
    nth_rewrite 1 [← h2]; group
  · ext a
    rw [MulAut.conjNormal_apply]
    simp only [MulAut.one_apply]
    rw [← h a a.2]; group

end

section

open Subgroup
variable {P : Type*} [Group P] [Finite P]

end

section

open Subgroup
variable {P : Type} [Group P]

theorem eq_of_mem_zpowers_of_mul_self_eq_one [Finite P] {a s t : P} (hs : s ∈ zpowers a) (ht : t ∈ zpowers a)
    (hs2 : s * s = 1) (ht2 : t * t = 1) (hs1 : s ≠ 1) (ht1 : t ≠ 1) : s = t := by
  classical
  by_contra hst
  let _ : Fintype (zpowers a) := Fintype.ofFinite _
  have hle := IsCyclic.card_pow_eq_one_le (α := zpowers a) (n := 2) (by norm_num)
  have hsub : ({1, ⟨s, hs⟩, ⟨t, ht⟩} : Finset (zpowers a)) ⊆ Finset.univ.filter (fun x : zpowers a => x ^ 2 = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · simp
    · exact Subtype.ext (by simpa [sq] using hs2)
    · exact Subtype.ext (by simpa [sq] using ht2)
  have h3 : ({1, ⟨s, hs⟩, ⟨t, ht⟩} : Finset (zpowers a)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      intro h
      exact hst (congrArg Subtype.val h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hs1 ?_, fun h => ht1 ?_⟩
      · exact (congrArg Subtype.val h).symm
      · exact (congrArg Subtype.val h).symm
  have := Finset.card_le_card hsub
  omega

end

section

open Subgroup
variable {X : Type} [Group X] {L : Subgroup X} [L.Normal]

theorem inv_mul_mem_centralizer_of_conjNormal_eq {g : X} {l : ↥L}
    (h : (MulAut.conjNormal g : MulAut ↥L) = MulAut.conj l) :
    (l : X)⁻¹ * g ∈ centralizer (L : Set X) := by
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have h1 := congrArg (fun α : MulAut ↥L => ((α ⟨y, hy⟩ : ↥L) : X)) h
  simp only [MulAut.conjNormal_apply, MulAut.conj_apply] at h1
  change g * y * g⁻¹ = (l : X) * y * (l : X)⁻¹ at h1
  calc y * ((l : X)⁻¹ * g) = (l : X)⁻¹ * ((l : X) * y * (l : X)⁻¹) * g := by group
    _ = (l : X)⁻¹ * (g * y * g⁻¹) * g := by rw [h1]
    _ = (l : X)⁻¹ * g * y := by group

end

section

open Subgroup
variable {Γ : Type} [Group Γ] {V : Subgroup Γ} [V.Normal]

theorem conjNormal_eq_one_iff (g : Γ) :
    (MulAut.conjNormal : Γ →* MulAut ↥V) g = 1 ↔ g ∈ centralizer (V : Set Γ) := by
  rw [mem_centralizer_iff]
  constructor
  · intro h v hv
    have h1 := congrArg (fun φ : MulAut ↥V => ((φ ⟨v, hv⟩ : ↥V) : Γ)) h
    simp only [MulAut.one_apply, MulAut.conjNormal_apply] at h1
    calc v * g = g * v * g⁻¹ * g := by rw [h1]
      _ = g * v := by group
  · intro h
    refine MulEquiv.ext fun v => Subtype.ext ?_
    rw [MulAut.conjNormal_apply, MulAut.one_apply, ← h v v.2, mul_inv_cancel_right]

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

theorem exists_maximal_centralizer {V M U : Subgroup G} (hUV : U ≤ V)
    (hCU : ¬ Subgroup.centralizer (U : Set G) ≤ M) :
    ∃ U₂ : Subgroup G, U ≤ U₂ ∧ U₂ ≤ V ∧ ¬ Subgroup.centralizer (U₂ : Set G) ≤ M ∧
      ∀ W : Subgroup G, U₂ ≤ W → W ≤ V → ¬ Subgroup.centralizer (W : Set G) ≤ M → W = U₂ := by
  classical
  let P : ℕ → Prop := fun n => ∃ W : Subgroup G, U ≤ W ∧ W ≤ V ∧
    ¬ Subgroup.centralizer (W : Set G) ≤ M ∧ Nat.card W = n
  obtain ⟨U₂, hUU₂, hU₂V, hCU₂, hc⟩ :=
    Nat.findGreatest_spec (P := P) (Subgroup.card_le_card_group U) ⟨U, le_rfl, hUV, hCU, rfl⟩
  refine ⟨U₂, hUU₂, hU₂V, hCU₂, fun W hW hWV hCW => ?_⟩
  have h1 : Nat.card W ≤ Nat.findGreatest P (Nat.card G) :=
    Nat.le_findGreatest (Subgroup.card_le_card_group W) ⟨W, hUU₂.trans hW, hWV, hCW, rfl⟩
  exact (Subgroup.eq_of_le_of_card_ge hW (by rw [hc]; exact h1)).symm

end

section

open scoped Matrix
variable {X : Type} [Group X] {K : Subgroup X} [K.Normal]

theorem coe_conjNormal (t : X) (k : K) : ((MulAut.conjNormal t k : K) : X) = t * k * t⁻¹ :=
  MulAut.conjNormal_apply t k

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem uc611_zpowers_eq_of_mem {e z : G} (he3 : e ^ 3 = 1) (he1 : e ≠ 1) (hz : z ∈ zpowers e)
    (hz1 : z ≠ 1) : zpowers z = zpowers e := by
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hz
  have hz3 : (e ^ m) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he3, one_zpow]
  have hzo : orderOf (e ^ m) = 3 := orderOf_eq_prime hz3 hz1
  have heo : orderOf e = 3 := orderOf_eq_prime he3 he1
  refine Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hz) ?_
  rw [Nat.card_zpowers, Nat.card_zpowers, hzo, heo]

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

theorem mem_normalizer_of_mem_centralizer {T : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.centralizer (T : Set G)) : g ∈ Subgroup.normalizer (T : Set G) := by
  refine Subgroup.mem_normalizer_fintype fun t ht => ?_
  have h := Subgroup.mem_centralizer_iff.mp hg t ht
  rw [← h, mul_inv_cancel_right]
  exact ht

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem exists_pow_eq_of_mem_zpowers [Finite G] {a z : G} (hz : z ∈ zpowers a) : ∃ k : ℕ, a ^ k = z :=
  (Submonoid.mem_powers_iff z a).mp (mem_powers_iff_mem_zpowers.mpr hz)

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

set_option linter.unusedSectionVars false in
theorem mem_zpowers_of_mul_self {g : G} (hg : g * g = 1) {a : G} (ha : a ∈ zpowers g) :
    a = 1 ∨ a = g := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 ha
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rw [zpow_mul, zpow_two, hg, one_zpow]
  · right
    rw [zpow_add_one, zpow_mul, zpow_two, hg, one_zpow, one_mul]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem mem_centralizer_of_conjNormal_eq_one {P : Subgroup G} [P.Normal] {x : G}
    (h : (MulAut.conjNormal x : MulAut ↥P) = 1) : x ∈ centralizer (P : Set G) := by
  rw [mem_centralizer_iff]
  intro y hy
  have h1 := congrArg (fun φ : MulAut ↥P => ((φ ⟨y, hy⟩ : ↥P) : G)) h
  simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h1
  calc y * x = x * y * x⁻¹ * x := by rw [h1]
    _ = x * y := by group

theorem mul_comm_of_inf_centralizer_eq_bot [Finite G] {A : Subgroup G} {x : G}
    (hx : x ∈ normalizer (A : Set G)) (hx2 : x * x = 1)
    (hC : A ⊓ centralizer ({x} : Set G) = ⊥) : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
  have hconj : ∀ b ∈ A, x * b * x⁻¹ ∈ A := fun b hb => (mem_normalizer_iff.1 hx b).1 hb
  let φ : A → A := fun b => ⟨(b : G)⁻¹ * (x * b * x⁻¹), mul_mem (inv_mem b.2) (hconj b b.2)⟩
  have hinj : Function.Injective φ := by
    intro b b' hbb
    have e : (b : G)⁻¹ * (x * b * x⁻¹) = (b' : G)⁻¹ * (x * b' * x⁻¹) := congrArg Subtype.val hbb
    have e1 : (b' : G) * (b : G)⁻¹ * x = x * ((b' : G) * (b : G)⁻¹) := by
      calc (b' : G) * (b : G)⁻¹ * x = b' * ((b : G)⁻¹ * (x * b * x⁻¹)) * x * (b : G)⁻¹ := by
            group
        _ = b' * ((b' : G)⁻¹ * (x * b' * x⁻¹)) * x * (b : G)⁻¹ := by rw [e]
        _ = x * ((b' : G) * (b : G)⁻¹) := by group
    have hc : (b' : G) * (b : G)⁻¹ ∈ A ⊓ centralizer ({x} : Set G) :=
      mem_inf.2 ⟨mul_mem b'.2 (inv_mem b.2), mem_centralizer_singleton_iff.2 e1⟩
    rw [hC, mem_bot, mul_inv_eq_one] at hc
    exact Subtype.ext hc.symm
  have hsurj := Finite.injective_iff_surjective.1 hinj
  have hinv : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹ := by
    intro a ha
    obtain ⟨b, hb⟩ := hsurj ⟨a, ha⟩
    have e : a = (b : G)⁻¹ * (x * b * x⁻¹) := (congrArg Subtype.val hb).symm
    rw [e, hxinv]
    calc x * ((b : G)⁻¹ * (x * b * x)) * x = x * (b : G)⁻¹ * x * b * (x * x) := by group
      _ = x⁻¹ * (b : G)⁻¹ * x⁻¹ * b := by rw [hx2, mul_one, hxinv]
      _ = ((b : G)⁻¹ * (x * b * x))⁻¹ := by group
  intro a ha b hb
  have h1 := hinv (a * b) (mul_mem ha hb)
  rw [show x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) by group, hinv a ha, hinv b hb,
    mul_inv_rev] at h1
  calc a * b = (b⁻¹ * a⁻¹)⁻¹ := by group
    _ = (a⁻¹ * b⁻¹)⁻¹ := by rw [h1]
    _ = b * a := by group

theorem zpowers_le_normalizer [Finite G] {E : Subgroup G} {u : G}
    (hEu : ∀ e ∈ E, u * e * u⁻¹ ∈ E) : zpowers u ≤ normalizer (E : Set G) := by
  rw [zpowers_le, mem_normalizer_iff]
  have hle : E.map (MulAut.conj u).toMonoidHom ≤ E := by
    rintro _ ⟨e, he, rfl⟩
    exact hEu e he
  have heq : E.map (MulAut.conj u).toMonoidHom = E :=
    eq_of_le_of_card_ge hle (by rw [card_map_of_injective (MulAut.conj u).injective])
  intro h
  refine ⟨hEu h, fun hh => ?_⟩
  rw [← heq] at hh
  obtain ⟨e, he, hee⟩ := hh
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hee
  rwa [← mul_left_cancel (mul_right_cancel hee)]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G] {X : Subgroup G} [X.Normal]

omit [Finite G] in
theorem conjNormal_mem_center (g : G) {x : ↥X} (hx : x ∈ Subgroup.center ↥X) :
    MulAut.conjNormal g x ∈ Subgroup.center ↥X :=
  (Subgroup.characteristic_iff_map_le.1 Subgroup.centerCharacteristic (MulAut.conjNormal g))
    ⟨x, hx, rfl⟩

end

section

open scoped commutatorElement
open scoped commutatorElement
open Subgroup Subgroup
variable {X : Type} [Group X] [Finite X] {L : Subgroup X}

omit [Finite X] in
theorem conjNormal_injective_of_cent_trivial [L.Normal]
    (hcent : ∀ n : X, (∀ l ∈ L, n * l = l * n) → n = 1) :
    Function.Injective (MulAut.conjNormal : X →* MulAut ↥L) := by
  rw [injective_iff_map_eq_one]
  intro n hn
  apply hcent n
  intro l hl
  have h1 := congrArg (fun a : MulAut ↥L => ((a ⟨l, hl⟩ : ↥L) : X)) hn
  simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h1
  calc n * l = n * l * n⁻¹ * n := by group
    _ = l * n := by rw [h1]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

set_option autoImplicit false in
set_option linter.unusedSectionVars false in
theorem centralizer_eq_of_central {z t : G} (hc : t⁻¹ * z ∈ Subgroup.center G) :
    Subgroup.centralizer ({t} : Set G) = Subgroup.centralizer ({z} : Set G) := by
  have hcc : ∀ g : G, g * (t⁻¹ * z) = (t⁻¹ * z) * g := fun g => Subgroup.mem_center_iff.mp hc g
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc g * z = g * t * (t⁻¹ * z) := by group
      _ = t * g * (t⁻¹ * z) := by rw [h]
      _ = t * (g * (t⁻¹ * z)) := by group
      _ = t * ((t⁻¹ * z) * g) := by rw [hcc g]
      _ = z * g := by group
  · intro h
    have h1 : g * t * (t⁻¹ * z) = t * g * (t⁻¹ * z) := by
      calc g * t * (t⁻¹ * z) = g * z := by group
        _ = z * g := h
        _ = t * ((t⁻¹ * z) * g) := by group
        _ = t * (g * (t⁻¹ * z)) := by rw [hcc g]
        _ = t * g * (t⁻¹ * z) := by group
    exact mul_right_cancel h1

theorem centralizer_le_normalizer' (W : Subgroup G) :
    Subgroup.centralizer (W : Set G) ≤ Subgroup.normalizer (W : Set G) := fun z hz =>
  Subgroup.mem_normalizer_fintype fun w hw => by
    rw [(Subgroup.mem_centralizer_iff.mp hz w hw).symm, mul_inv_cancel_right]
    exact hw

theorem mem_normalizer_zpowers_uc6b {c x : G}
    (hx : x ∈ Subgroup.centralizer ({c} : Set G)) :
    x ∈ Subgroup.normalizer (Subgroup.zpowers c : Set G) := by
  refine Subgroup.mem_normalizer_fintype fun y hy => ?_
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [SetLike.mem_coe, ← conj_zpow,
    show x * c * x⁻¹ = c by rw [Subgroup.mem_centralizer_singleton_iff.mp hx, mul_inv_cancel_right]]
  exact Subgroup.zpow_mem_zpowers c k

theorem mem_zpowers_of_ne_one {b c : G} (hb3 : b ^ 3 = 1) (hc : c ∈ Subgroup.zpowers b)
    (hc1 : c ≠ 1) : b ∈ Subgroup.zpowers c := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
  have hc3 : (b ^ k) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hb3, one_zpow]
  have hb1 : b ≠ 1 := fun h => hc1 (by rw [h, one_zpow])
  have hcard : Nat.card ↥(Subgroup.zpowers b) ≤ Nat.card ↥(Subgroup.zpowers (b ^ k)) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_eq_prime hb3 hb1, orderOf_eq_prime hc3 hc1]
  rw [Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hc) hcard]
  exact Subgroup.mem_zpowers b

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {b : G}

theorem mem_normalizer_zpowers_of_central {g b : G} (h : g * b = b * g) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers b : Set G) :=
  Subgroup.mem_normalizer_fintype fun x hx => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have : g * b ^ k * g⁻¹ = b ^ k := by
      have h1 : g * b ^ k = b ^ k * g := (Commute.zpow_right (show Commute g b from h) k).eq
      rw [h1]
      group
    rw [this]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers b) k

end

section

open scoped commutatorElement
variable {M : Type*} [Group M] {E : Subgroup M} [E.Normal]

theorem conjNormal_conjNormal {t : M} (htt : t * t = 1) (e : E) :
    MulAut.conjNormal t (MulAut.conjNormal t e) = e := by
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply]
  calc t * (t * (e : M) * t⁻¹) * t⁻¹ = (t * t) * (e : M) * (t * t)⁻¹ := by group
    _ = e := by rw [htt]; group

end

section

open scoped commutatorElement
variable {Mg : Type*} [Group Mg] (P : Subgroup Mg) (V : Subgroup Mg) [P.Normal] [V.Normal]

theorem map_conjNormal_subgroupOf (m : Mg) :
    (V.subgroupOf P).map ((MulAut.conjNormal (H := P) m : ↥P ≃* ↥P) : ↥P →* ↥P) =
      V.subgroupOf P := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    intro x hx
    have hx' : (x : Mg) ∈ V := hx
    exact (inferInstance : V.Normal).conj_mem _ hx' m
  · intro y hy
    have hy' : (y : Mg) ∈ V := hy
    refine Subgroup.mem_map.mpr ⟨(MulAut.conjNormal m)⁻¹ y, ?_, ?_⟩
    · exact (inferInstance : V.Normal).conj_mem _ hy' m⁻¹
    · simp

end

section

open scoped commutatorElement
variable {Q : Type*} [Group Q]

theorem mem_normalizer_inf_centralizer [Finite Q] {R : Subgroup Q} {g : Q}
    (hg : g ∈ Subgroup.normalizer (R : Set Q)) :
    g ∈ Subgroup.normalizer ((R ⊓ Subgroup.centralizer (R : Set Q) : Subgroup Q) : Set Q) := by
  refine Subgroup.mem_normalizer_fintype fun z hz => ?_
  obtain ⟨hzR, hzC⟩ := hz
  have hzC' : z ∈ Subgroup.centralizer (R : Set Q) := hzC
  refine ⟨(Subgroup.mem_normalizer_iff.1 hg z).1 hzR, ?_⟩
  show g * z * g⁻¹ ∈ Subgroup.centralizer (R : Set Q)
  rw [Subgroup.mem_centralizer_iff]
  intro r hr
  have hr' : g⁻¹ * r * g⁻¹⁻¹ ∈ R :=
    (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hg) r).1 hr
  have hcomm : g⁻¹ * r * g * z = z * (g⁻¹ * r * g) := by
    have := Subgroup.mem_centralizer_iff.1 hzC' (g⁻¹ * r * g⁻¹⁻¹) hr'
    simpa using this
  calc r * (g * z * g⁻¹) = g * (g⁻¹ * r * g * z) * g⁻¹ := by group
    _ = g * (z * (g⁻¹ * r * g)) * g⁻¹ := by rw [hcomm]
    _ = g * z * g⁻¹ * r := by group

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem mem_normalizer_centralizer_of {K : Subgroup G} {g : G}
    (hg : g ∈ normalizer (K : Set G)) : g ∈ normalizer (centralizer (K : Set G) : Set G) := by
  refine mem_normalizer_fintype fun c hc => ?_
  rw [SetLike.mem_coe, mem_centralizer_iff] at hc ⊢
  intro y hy
  have hy' : g⁻¹ * y * g ∈ K := by
    have := (mem_normalizer_iff.1 (inv_mem hg) y).1 hy
    rwa [inv_inv] at this
  have := hc _ hy'
  calc y * (g * c * g⁻¹) = g * ((g⁻¹ * y * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * y * g)) * g⁻¹ := by rw [this]
    _ = g * c * g⁻¹ * y := by group

end

section

variable {A : Type} [Group A] {L : Subgroup A}

theorem map_conjNormal_subgroupOf' {B : Subgroup A} [L.Normal] {t : A}
    (ht : t ∈ Subgroup.normalizer (B : Set A)) :
    (B.subgroupOf L).map (MulAut.conjNormal t).toMonoidHom = B.subgroupOf L := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  have h : (((MulAut.conjNormal t).symm x : L) : A) = t⁻¹ * x * t := by
    have : (MulAut.conjNormal t).symm x = MulAut.conjNormal t⁻¹ x := by
      rw [map_inv]
      rfl
    rw [this, MulAut.conjNormal_apply, inv_inv]
  rw [h]
  exact ((Subgroup.mem_normalizer_iff''.1 ht) x).symm

end

section

variable {G : Type*} [Group G]

theorem inv_of_inf_centralizer_eq_bot [Finite G] {u : G} (hu : u * u = 1) {K : Subgroup G}
    (huK : u ∈ Subgroup.normalizer (K : Set G))
    (hfix : K ⊓ Subgroup.centralizer ({u} : Set G) = ⊥) :
    ∀ x ∈ K, u * x * u⁻¹ = x⁻¹ := by
  classical
  have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  have hconjK : ∀ x ∈ K, u * x * u⁻¹ ∈ K := fun x hx =>
    (Subgroup.mem_normalizer_iff.mp huK x).mp hx
  let φ : K → K := fun k => ⟨k⁻¹ * (u * k * u⁻¹), K.mul_mem (K.inv_mem k.2) (hconjK _ k.2)⟩
  have hφ : Function.Injective φ := by
    intro k l hkl
    have h : (k : G)⁻¹ * (u * k * u⁻¹) = (l : G)⁻¹ * (u * l * u⁻¹) := congrArg Subtype.val hkl
    have hm : (l : G) * (k : G)⁻¹ ∈ K ⊓ Subgroup.centralizer ({u} : Set G) := by
      refine ⟨K.mul_mem l.2 (K.inv_mem k.2), Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      have h' : u * ((l : G) * (k : G)⁻¹) * u⁻¹ = (l : G) * (k : G)⁻¹ := by
        calc u * ((l : G) * (k : G)⁻¹) * u⁻¹ = (u * l * u⁻¹) * (u * k * u⁻¹)⁻¹ := by group
          _ = (l : G) * (k : G)⁻¹ := by
            have : u * (l : G) * u⁻¹ = l * ((k : G)⁻¹ * (u * k * u⁻¹)) := by
              rw [h]; group
            rw [this]; group
      calc ((l : G) * (k : G)⁻¹) * u = u * ((l : G) * (k : G)⁻¹) * u⁻¹ * u := by rw [h']
        _ = u * ((l : G) * (k : G)⁻¹) := by group
    rw [hfix, Subgroup.mem_bot, mul_inv_eq_one] at hm
    exact Subtype.ext hm.symm
  have hφs : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ
  intro x hx
  obtain ⟨k, hk⟩ := hφs ⟨x, hx⟩
  have hk' : (k : G)⁻¹ * (u * k * u⁻¹) = x := congrArg Subtype.val hk
  rw [← hk']
  rw [huinv, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, huinv]
  simp only [mul_assoc, hu, mul_one]

end

section

variable {G : Type} [Group G] [Finite G]

set_option linter.unusedSectionVars false in
set_option autoImplicit false in
theorem eq_one_or_eq_of_mem_zpowers {z x : G} (hz2 : z * z = 1) (hx : x ∈ Subgroup.zpowers z) :
    x = 1 ∨ x = z := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rcases Int.even_or_odd' k with ⟨k', hk | hk⟩
  · left
    rw [hk, zpow_mul, zpow_two, hz2, one_zpow]
  · right
    rw [hk, zpow_add_one, zpow_mul, zpow_two, hz2, one_zpow, one_mul]

end

section

variable {G : Type} [Group G] [Finite G] {z : G} {t : G}

set_option linter.unusedSectionVars false in
theorem zt_zt_mem (z t : G) : z * t ∈ Subgroup.centralizer ({z * t} : Set G) :=
  Subgroup.mem_centralizer_singleton_iff.mpr rfl

end

section

variable {X : Type} [Group X] [Finite X]

set_option linter.unusedSectionVars false in
theorem exists_induced_aut_free {G : Type} [Group G] (f : X →* G) (hf : Function.Surjective f)
    (hNc : f.ker ≤ Subgroup.center X) (hZ : Subgroup.center G = ⊥) (α : MulAut X) :
    ∃ β : MulAut G, ∀ x : X, β (f x) = f (α x) := by
  have hle : f.ker.map α.toMonoidHom ≤ f.ker := by
    rintro _ ⟨n, hn, rfl⟩
    have hcen : α n ∈ Subgroup.center X := by
      rw [Subgroup.mem_center_iff]
      intro g
      have h1 := Subgroup.mem_center_iff.mp (hNc hn) (α.symm g)
      calc g * α n = α (α.symm g * n) := by simp
        _ = α (n * α.symm g) := by rw [h1]
        _ = α n * g := by simp
    have hc2 : f (α n) ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g'
      obtain ⟨g, rfl⟩ := hf g'
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hcen g]
    rw [hZ, Subgroup.mem_bot] at hc2
    exact hc2
  have heq : f.ker.map α.toMonoidHom = f.ker :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [Subgroup.card_map_of_injective α.injective])
  have heq' : f.ker.map (α : X →* X) = f.ker := heq
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  refine ⟨e.symm.trans ((QuotientGroup.congr f.ker f.ker α heq').trans e), fun x => ?_⟩
  have h1 : e.symm (f x) = (x : X ⧸ f.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  have h2 := QuotientGroup.congr_mk f.ker f.ker α heq' x
  calc (e.symm.trans ((QuotientGroup.congr f.ker f.ker α heq').trans e)) (f x)
      = e (QuotientGroup.congr f.ker f.ker α heq' (e.symm (f x))) := rfl
    _ = e (QuotientGroup.congr f.ker f.ker α heq' (x : X ⧸ f.ker)) := by rw [h1]
    _ = e (((α x : X)) : X ⧸ f.ker) := by rw [h2]
    _ = f (α x) := rfl

end

section

variable {X : Type} [Group X] {Y : Subgroup X} [Y.Normal]

theorem conjNormal_coe (s : ↥Y) : (MulAut.conjNormal (s : X) : MulAut ↥Y) = MulAut.conj s := by
  ext y
  simp [MulAut.conjNormal_apply]

end

section

variable {Y : Type} [Group Y] [Finite Y]

set_option linter.unusedSectionVars false in
theorem le_cent_mul {L : Subgroup Y} {a b : Y} (ha : L ≤ Subgroup.centralizer ({a} : Set Y))
    (hb : L ≤ Subgroup.centralizer ({b} : Set Y)) :
    L ≤ Subgroup.centralizer ({a * b} : Set Y) := by
  intro x hx
  rw [Subgroup.mem_centralizer_singleton_iff]
  have h1 := Subgroup.mem_centralizer_singleton_iff.mp (ha hx)
  have h2 := Subgroup.mem_centralizer_singleton_iff.mp (hb hx)
  calc x * (a * b) = (x * a) * b := by group
    _ = a * (x * b) := by rw [h1]; group
    _ = a * (b * x) := by rw [h2]
    _ = a * b * x := by group

end

section

variable {Y : Type} [Group Y] [Finite Y] {L : Subgroup Y}

theorem le_normalizer_centralizer_twistedA (L : Subgroup Y) :
    L ≤ Subgroup.normalizer (Subgroup.centralizer (L : Set Y) : Set Y) := by
  intro l hl
  refine Subgroup.mem_normalizer_fintype fun c hc => ?_
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at hc ⊢
  intro x hx
  have h1 := hc (l⁻¹ * x * l) (L.mul_mem (L.mul_mem (L.inv_mem hl) hx) hl)
  calc x * (l * c * l⁻¹) = l * ((l⁻¹ * x * l) * c) * l⁻¹ := by group
    _ = l * (c * (l⁻¹ * x * l)) * l⁻¹ := by rw [h1]
    _ = l * c * l⁻¹ * x := by group

end

section

theorem b_not_mem_zpowers_a {G : Type} [Group G] [Finite G] {a b : G}
    (ha : a ^ 3 = 1) (ha1 : a ≠ 1) (hba : ∀ j < 3, b ≠ a ^ j) :
    b ∉ Subgroup.zpowers a := by
  classical
  have hao : orderOf a = 3 := orderOf_eq_prime ha ha1
  intro hbA
  rw [mem_zpowers_iff_mem_range_orderOf] at hbA
  simp only [Finset.mem_image, Finset.mem_range] at hbA
  obtain ⟨j, hj, hbj⟩ := hbA
  exact hba j (by rw [hao] at hj; exact hj) hbj.symm

lemma conjNormal_congr_apply_coe {G : Type*} [Group G] {M A : Subgroup G}
    [(A.subgroupOf M).Normal] (hAM : A ≤ M) (m : ↥M) (a : ↥A) :
    (((MulAut.congr (Subgroup.subgroupOfEquivOfLe hAM))
        (MulAut.conjNormal (H := A.subgroupOf M) m)) a : G) =
      (m : G) * (a : G) * (m : G)⁻¹ := by
  rw [MulAut.congr_apply]
  change ((Subgroup.subgroupOfEquivOfLe hAM)
    (MulAut.conjNormal (H := A.subgroupOf M) m
      ((Subgroup.subgroupOfEquivOfLe hAM).symm a)) : G) = _
  have hcoe : ∀ x : A.subgroupOf M,
      ((Subgroup.subgroupOfEquivOfLe hAM x : ↥A) : G) = ((x : ↥M) : G) := fun x => rfl
  rw [hcoe]
  rw [MulAut.conjNormal_apply]
  rfl

theorem conjugation_kernel_eq_centralizer
    (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :
    (MulAut.conjNormal (H := N)).ker = Subgroup.centralizer (N : Set G) := by
  ext g
  constructor
  · intro hg
    change MulAut.conjNormal (H := N) g = 1 at hg
    apply Subgroup.mem_centralizer_iff.mpr
    intro n hn
    have hconj := congrArg (fun e : MulAut N => ((e ⟨n, hn⟩ : N) : G)) hg
    simp only [MulAut.conjNormal_apply, MulAut.one_apply] at hconj
    exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
  · intro hg
    change MulAut.conjNormal (H := N) g = 1
    apply MulEquiv.ext
    intro n
    apply Subtype.ext
    simp only [MulAut.conjNormal_apply, MulAut.one_apply]
    apply mul_inv_eq_iff_eq_mul.mpr
    exact (Subgroup.mem_centralizer_iff.mp hg (n : G) n.property).symm

theorem map_conj_zpowers_eq_of_mem {H : Type*} [Group H] [Finite H] (a g : H)
    (h : g * a * g⁻¹ ∈ Subgroup.zpowers a) :
    (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers a := by
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · rw [MonoidHom.map_zpowers, Subgroup.zpowers_le]
    simpa using h
  · rw [Subgroup.card_map_of_injective (MulAut.conj _).injective]

open scoped commutatorElement in
open Subgroup in
theorem uc22s13d_conjNormal_eq_one_iff {Q : Type*} [Group Q] {J : Subgroup Q} [J.Normal]
    {q : Q} : MulAut.conjNormal (H := J) q = 1 ↔ q ∈ centralizer (J : Set Q) := by
  constructor
  · intro h
    rw [mem_centralizer_iff]
    intro j hj
    have h1 : q * j * q⁻¹ = j := by
      simpa using congrArg (fun f : MulAut ↥J => (f ⟨j, hj⟩ : Q)) h
    calc j * q = q * j * q⁻¹ * q := by rw [h1]
      _ = q * j := inv_mul_cancel_right _ _
  · intro h
    refine MulEquiv.ext fun j => Subtype.ext ?_
    rw [MulAut.conjNormal_apply, MulAut.one_apply]
    have h1 : (j : Q) * q = q * j := mem_centralizer_iff.1 h j j.2
    calc q * j * q⁻¹ = j * q * q⁻¹ := by rw [h1]
      _ = j := mul_inv_cancel_right _ _

section

open Equiv
variable {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype β] in
lemma p9uN7QN_comap_normal {T : Finset β} {M : Subgroup (Perm β)}
    (hnorm : ∀ g : Perm β, (∀ i, i ∉ T → g i = i) → ∀ m ∈ M, g * m * g⁻¹ ∈ M) :
    (M.comap (Equiv.Perm.ofSubtype (p := (· ∈ T)))).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_comap] at hn ⊢
  rw [map_mul, map_mul, map_inv]
  exact hnorm _ (fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ∈ T)) g hi) _ hn

lemma p9uN7QN_eq_bot_of_comap_eq_bot {T : Finset β} {M : Subgroup (Perm β)}
    (hMT : ∀ m ∈ M, ∀ i, i ∉ T → m i = i)
    (hbot : M.comap (Equiv.Perm.ofSubtype (p := (· ∈ T))) = ⊥) : M = ⊥ := by
  rw [eq_bot_iff]
  intro m hm
  rw [Subgroup.mem_bot]
  have hsupp : (m.supportFinset : Set β) ⊆ (T : Set β) := by
    intro i hi
    by_contra hTi
    have hi' : i ∈ m.supportFinset := hi
    rw [Equiv.Perm.mem_supportFinset_iff] at hi'
    exact hi' (hMT m hm i hTi)
  have hrange : m ∈ (Equiv.Perm.ofSubtype (p := (· ∈ T)) :
      Perm {x // x ∈ T} →* Perm β).range :=
    Equiv.Perm.mem_range_ofSubtype_iff.2 hsupp
  obtain ⟨u, hu⟩ := hrange
  have huM' : u ∈ M.comap (Equiv.Perm.ofSubtype (p := (· ∈ T))) := by
    rw [Subgroup.mem_comap]
    rw [hu]
    exact hm
  have hu1 : u = 1 := by
    rw [hbot, Subgroup.mem_bot] at huM'
    exact huM'
  rw [← hu, hu1, map_one]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

lemma inf_zpowers_eq_bot_of_notMem {W : Subgroup G} {v : G} (hv2 : v ^ 2 = 1)
    (hvW : v ∉ W) : W ⊓ Subgroup.zpowers v = ⊥ := by
  have hv1 : v ≠ 1 := fun h => hvW (h ▸ W.one_mem)
  have hvorder : orderOf v = 2 := orderOf_eq_prime hv2 hv1
  rw [Subgroup.eq_bot_iff_card]
  have hdvd : Nat.card ↥(W ⊓ Subgroup.zpowers v) ∣ 2 := by
    have h := Subgroup.card_dvd_of_le (H := W ⊓ Subgroup.zpowers v)
      (K := Subgroup.zpowers v) inf_le_right
    rwa [Nat.card_zpowers, hvorder] at h
  have hne : Nat.card ↥(W ⊓ Subgroup.zpowers v) ≠ 2 := by
    intro h2
    have heq : W ⊓ Subgroup.zpowers v = Subgroup.zpowers v := by
      refine Subgroup.eq_of_le_of_card_ge inf_le_right ?_
      rw [h2, Nat.card_zpowers, hvorder]
    have : v ∈ W ⊓ Subgroup.zpowers v := by
      rw [heq]; exact Subgroup.mem_zpowers v
    exact hvW this.1
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact h1
  · exact absurd h2 hne

theorem le_normalizer_inf_centralizer {K X : Subgroup G}
    (hX : K ≤ normalizer (X : Set G)) :
    K ≤ normalizer ((K ⊓ centralizer (X : Set G) : Subgroup G) : Set G) := by
  intro g hg
  refine Subgroup.mem_normalizer_fintype fun y hy => ?_
  obtain ⟨hyK, hyC⟩ := Subgroup.mem_inf.mp hy
  refine Subgroup.mem_inf.mpr ⟨K.mul_mem (K.mul_mem hg hyK) (K.inv_mem hg), ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  have hz' : g⁻¹ * z * g ∈ X := by
    have h1 := (Subgroup.mem_normalizer_iff.mp (hX (K.inv_mem hg)) z).1 hz
    simpa using h1
  have hcomm := Subgroup.mem_centralizer_iff.mp hyC _ hz'
  calc z * (g * y * g⁻¹) = g * ((g⁻¹ * z * g) * y) * g⁻¹ := by group
    _ = g * (y * (g⁻¹ * z * g)) * g⁻¹ := by rw [hcomm]
    _ = (g * y * g⁻¹) * z := by group

end

section

open scoped Matrix
open Subgroup
variable {G : Type*} [Group G]

theorem exists_lt_three_of_mem_zpowers [Finite G] {g y : G} (hg : g ^ 3 = 1) (hy : y ∈ zpowers g) :
    ∃ i < 3, y = g ^ i := by
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hy)
  exact ⟨n % 3, Nat.mod_lt _ (by norm_num), pow_eq_pow_mod n hg⟩

end

section

open scoped Pointwise commutatorElement
variable {G : Type u} [Group G]

theorem normalizer_le_normalizer_centralizer' [Finite G] (T : Subgroup G) :
    Subgroup.normalizer (T : Set G) ≤
      Subgroup.normalizer (Subgroup.centralizer (T : Set G) : Set G) := by
  intro g hg
  refine Subgroup.mem_normalizer_fintype fun c hc => ?_
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at hc ⊢
  intro t ht
  have ht' : g⁻¹ * t * g ∈ T := by
    have h := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) t).mp ht
    simpa using h
  have h := hc _ ht'
  calc t * (g * c * g⁻¹) = g * ((g⁻¹ * t * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * t * g)) * g⁻¹ := by rw [h]
    _ = g * c * g⁻¹ * t := by group

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

theorem e6QTwoSixNormalizesBs {Bs : Subgroup G} {x g : G}
    (hx : x ∈ Bs) (hgB : ∀ y ∈ Bs, g * y * g⁻¹ * y⁻¹ ∈ Subgroup.zpowers x) :
    g ∈ Subgroup.normalizer (Bs : Set G) := by
  have hxBs : Subgroup.zpowers x ≤ Bs := Subgroup.zpowers_le.mpr hx
  have hmap_le : Bs.map (MulAut.conj g).toMonoidHom ≤ Bs := by
    rintro _ ⟨y, hy, rfl⟩
    change g * y * g⁻¹ ∈ Bs
    have h := hxBs (hgB y hy)
    have heq : g * y * g⁻¹ = (g * y * g⁻¹ * y⁻¹) * y := by group
    rw [heq]
    exact Bs.mul_mem h hy
  have hmap_eq : Bs.map (MulAut.conj g).toMonoidHom = Bs := by
    refine Subgroup.eq_of_le_of_card_ge hmap_le ?_
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
  rwa [Subgroup.mem_normalizer_iff_map_conj_eq]

theorem mem_normalizer_of_forall_commutator_mem {L : Subgroup G} {z : G}
    (h : ∀ l ∈ L, ⁅z, l⁆ ∈ L) : z ∈ Subgroup.normalizer (L : Set G) := by
  refine Subgroup.mem_normalizer_fintype fun l hl => ?_
  rw [show z * l * z⁻¹ = ⁅z, l⁆ * l by rw [commutatorElement_def]; group]
  exact mul_mem (h l hl) hl

end

section

open scoped commutatorElement
variable {Ω : Type} [Group Ω]

theorem mem_ker_conjNormal {S : Subgroup Ω} [S.Normal] {x : Ω} :
    x ∈ (MulAut.conjNormal : Ω →* MulAut ↥S).ker ↔ x ∈ Subgroup.centralizer (S : Set Ω) := by
  rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
  constructor
  · intro h s hs
    have h1 := congrArg Subtype.val (DFunLike.congr_fun h ⟨s, hs⟩)
    simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h1
    calc s * x = x * s * x⁻¹ * x := by rw [h1]
      _ = x * s := by group
  · intro h
    ext ⟨s, hs⟩
    simp only [MulAut.conjNormal_apply, MulAut.one_apply]
    rw [← h s hs]
    group

end

section

variable {A : Type} [Group A] {K : Subgroup A} [K.Normal]

theorem mem_normalizer_of_map_conjNormal {X : Subgroup K} {t : A}
    (h : X.map (MulAut.conjNormal t).toMonoidHom = X) :
    t ∈ Subgroup.normalizer (X.map K.subtype : Set A) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨MulAut.conjNormal t x, h ▸ ⟨x, hx, rfl⟩, ?_⟩
    rw [Subgroup.coe_subtype, MulAut.conjNormal_apply]
  · rintro ⟨x, hx, hxy⟩
    rw [← h] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨z, hz, ?_⟩
    have h1 : (MulAut.conjNormal t z : A) = t * y * t⁻¹ := hxy
    rw [MulAut.conjNormal_apply] at h1
    have h2 : (z : A) = y := by
      have := congrArg (fun a => t⁻¹ * a * t) h1
      simpa [mul_assoc] using this
    exact h2

end

section

variable {X : Type} [Group X] [Finite X]

set_option linter.unusedSectionVars false in
theorem centralizer_conj_mem {K : Subgroup X} [K.Normal] {c : X}
    (hc : c ∈ Subgroup.centralizer (K : Set X)) (g : X) :
    g * c * g⁻¹ ∈ Subgroup.centralizer (K : Set X) := by
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro k hk
  have hk' : g⁻¹ * k * g ∈ K := by
    simpa using ‹K.Normal›.conj_mem k hk g⁻¹
  have h := hc _ hk'
  calc k * (g * c * g⁻¹) = g * ((g⁻¹ * k * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * k * g)) * g⁻¹ := by rw [h]
    _ = g * c * g⁻¹ * k := by group

end

end

end CFSG
