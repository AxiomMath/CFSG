module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith.Frontend
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.List.Basic
public import Init.Data.List.BasicAux
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Gcd
public import Init.Data.Zero
public import Init.GetElem
public import Init.SimpLemmas
public import Init.SizeOf

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Subgroup.Defs`

Lemmas about notions from `Mathlib.Algebra.Group.Subgroup.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

theorem abelian_of_sq {G : Type} [Group G] {A : Subgroup G} (h : ∀ a ∈ A, a * a = 1) :
    ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  intro a ha b hb
  have hab := h (a * b) (A.mul_mem ha hb)
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (h a ha)
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (h b hb)
  have := (inv_eq_of_mul_eq_one_right hab).symm
  rwa [mul_inv_rev, ha', hb'] at this

theorem burnsideA315x_cyclic_of_le {X : Type} [Group X] {S H : Subgroup X} (hSH : S ≤ H)
    (hH : IsCyclic ↥H) : IsCyclic ↥S :=
  isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hSH).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe hSH).surjective

theorem burnsideC2h_normalizer_le_normalizer_normalizer {G : Type} [Group G] (S : Subgroup G) :
    Subgroup.normalizer (S : Set G) ≤
      Subgroup.normalizer ((Subgroup.normalizer (S : Set G) : Subgroup G) : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have key : ∀ g ∈ Subgroup.normalizer (S : Set G), ∀ x ∈ Subgroup.normalizer (S : Set G),
      g * x * g⁻¹ ∈ Subgroup.normalizer (S : Set G) := fun g hg x hx =>
    (Subgroup.normalizer (S : Set G)).mul_mem
      ((Subgroup.normalizer (S : Set G)).mul_mem hg hx) ((Subgroup.normalizer (S : Set G)).inv_mem hg)
  refine ⟨key g hg x, fun hx => ?_⟩
  have := key g⁻¹ ((Subgroup.normalizer (S : Set G)).inv_mem hg) _ hx
  simpa [mul_assoc] using this

open Subgroup in
theorem comm_mem_mul {G : Type*} [Group G] {T₁ A₁ : Subgroup G} {a b : G}
    (haA : a ∈ normalizer (A₁ : Set G))
    (ha : ∀ y ∈ T₁, a * y * a⁻¹ * y⁻¹ ∈ A₁) (hb : ∀ y ∈ T₁, b * y * b⁻¹ * y⁻¹ ∈ A₁) :
    ∀ y ∈ T₁, (a * b) * y * (a * b)⁻¹ * y⁻¹ ∈ A₁ := by
  intro y hy
  have e : (a * b) * y * (a * b)⁻¹ * y⁻¹ =
      (a * (b * y * b⁻¹ * y⁻¹) * a⁻¹) * (a * y * a⁻¹ * y⁻¹) := by group
  rw [e]
  exact mul_mem ((mem_normalizer_iff.mp haA _).mp (hb y hy)) (ha y hy)

theorem comm_mem_symm {G : Type*} [Group G] {W : Subgroup G} {a b : G}
    (h : a * b * a⁻¹ * b⁻¹ ∈ W) : b * a * b⁻¹ * a⁻¹ ∈ W := by
  have e : b * a * b⁻¹ * a⁻¹ = (a * b * a⁻¹ * b⁻¹)⁻¹ := by group
  rw [e]; exact inv_mem h

theorem comm_of_mem_cyclic {K : Type*} [Group K] (Z : Subgroup K) [IsCyclic Z] {u v : K}
    (hu : u ∈ Z) (hv : v ∈ Z) : u * v = v * u := by
  let : CommGroup Z := IsCyclic.commGroup
  exact congrArg Subtype.val (mul_comm (⟨u, hu⟩ : Z) ⟨v, hv⟩)

theorem comm_of_sq {G : Type*} [Group G] {A : Subgroup G} (hA : ∀ y ∈ A, y * y = 1)
    {y y' : G} (hy : y ∈ A) (hy' : y' ∈ A) : y * y' = y' * y := by
  rw [(inv_eq_of_mul_eq_one_right (hA _ (mul_mem hy hy'))).symm, mul_inv_rev,
    inv_eq_of_mul_eq_one_right (hA _ hy), inv_eq_of_mul_eq_one_right (hA _ hy')]

theorem comm_of_sq_eq_one_mem {G : Type} [Group G] (P : Subgroup G)
    (hsq : ∀ z ∈ P, z ^ 2 = 1) : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x := by
  have hinv : ∀ z ∈ P, z⁻¹ = z := fun z hz =>
    inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hsq z hz)
  intro x hx y hy
  have hxy : x * y ∈ P := P.mul_mem hx hy
  calc x * y = (x * y)⁻¹ := (hinv _ hxy).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hinv y hy, hinv x hx]

theorem comm_of_sq_one {G : Type*} [Group G] {Q : Subgroup G} (hq : ∀ a ∈ Q, a * a = 1) :
    ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a := by
  intro a ha b hb
  have h1 := hq (a * b) (Q.mul_mem ha hb)
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (hq a ha)
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (hq b hb)
  have : a * b = (a * b)⁻¹ := (inv_eq_of_mul_eq_one_right h1).symm
  rw [this, mul_inv_rev, ha', hb']

open scoped commutatorElement Pointwise in
open Subgroup in
theorem commutator_mem_of_mul_self_mem_PA {G : Type*} [Group G] {X N : Subgroup G}
    (hN : X ≤ normalizer (N : Set G)) (hX : ∀ x ∈ X, x * x ∈ N) {a b : G} (ha : a ∈ X)
    (hb : b ∈ X) : a * b * a⁻¹ * b⁻¹ ∈ N := by
  have e : a * b * a⁻¹ * b⁻¹ = (a * b * (a * b)) * (b⁻¹ * (a * a)⁻¹ * b⁻¹⁻¹) * (b * b)⁻¹ := by
    group
  rw [e]
  refine mul_mem (mul_mem (hX _ (mul_mem ha hb)) ?_) (inv_mem (hX b hb))
  exact (mem_normalizer_iff.1 (hN (inv_mem hb)) _).1 (inv_mem (hX a ha))

theorem commute_of_forall_sq {G : Type*} [Group G] (H : Subgroup G) (hH : ∀ h ∈ H, h * h = 1)
    {a b : G} (ha : a ∈ H) (hb : b ∈ H) : a * b = b * a := by
  have hinv : ∀ h ∈ H, h⁻¹ = h := fun h hh => inv_eq_of_mul_eq_one_right (hH h hh)
  calc a * b = (a * b)⁻¹ := (hinv _ (H.mul_mem ha hb)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [hinv b hb, hinv a ha]

theorem commute_of_isCyclic {L : Type*} [Group L] {X : Subgroup L} (hX : IsCyclic X) :
    ∀ a ∈ X, ∀ b ∈ X, a * b = b * a := fun a ha b hb =>
  congrArg Subtype.val (hX.commGroup.mul_comm ⟨a, ha⟩ ⟨b, hb⟩)

theorem commute_of_val {H : Type*} [Group H] {S : Subgroup H} {a b : S}
    (h : Commute (a : H) (b : H)) : Commute a b :=
  Subtype.ext h.eq

theorem conj_mem_iff_of_mem {G : Type*} [Group G] {S : Subgroup G} {t : G} (ht : t ∈ S)
    (h : G) : h ∈ S ↔ t * h * t⁻¹ ∈ S := by
  constructor
  · intro hh
    exact S.mul_mem (S.mul_mem ht hh) (S.inv_mem ht)
  · intro hh
    have := S.mul_mem (S.mul_mem (S.inv_mem ht) hh) ht
    simpa [mul_assoc] using this

theorem conj_pow_mem {G : Type*} [Group G] {V : Subgroup G} {x : G}
    (h : ∀ v ∈ V, x * v * x⁻¹ ∈ V) : ∀ n : ℕ, ∀ v ∈ V, x ^ n * v * (x ^ n)⁻¹ ∈ V
  | 0, v, hv => by simpa using hv
  | n + 1, v, hv => by
    have := conj_pow_mem h n _ (h v hv)
    have e : x ^ n * (x * v * x⁻¹) * (x ^ n)⁻¹ = x ^ (n + 1) * v * (x ^ (n + 1))⁻¹ := by
      rw [pow_succ']
      group
    rwa [e] at this

theorem conj_pow_mem_of_mem_normalizer {Y : Type*} [Group Y] {V : Subgroup Y} {y v : Y}
    (hy : y ∈ Subgroup.normalizer (V : Set Y)) (hv : v ∈ V) (i : ℕ) :
    y ^ i * v * (y ^ i)⁻¹ ∈ V := by
  induction i with
  | zero => simpa using hv
  | succ i ih =>
    have := (Subgroup.mem_normalizer_iff.1 hy _).1 ih
    have e : y * (y ^ i * v * (y ^ i)⁻¹) * y⁻¹ = y ^ (i + 1) * v * (y ^ (i + 1))⁻¹ := by
      rw [pow_succ']
      group
    rwa [e] at this

theorem d391nf_mem_normalizer {G : Type*} [Group G] {X K : Subgroup G}
    (h : ∀ x ∈ X, ∀ k ∈ K, x * k * x⁻¹ ∈ K) {x : G} (hx : x ∈ X) :
    x ∈ Subgroup.normalizer (K : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro k
  refine ⟨fun hk => h x hx k hk, fun hk => ?_⟩
  have h2 := h x⁻¹ (X.inv_mem hx) _ hk
  simpa [mul_assoc] using h2

theorem eq_of_comm_eq {G : Type*} [Group G] {X : Subgroup G}
    (hX : ∀ a ∈ X, ∀ b ∈ X, a * b = b * a) {δ : G} (hδ : ∀ z ∈ X, δ * z * δ⁻¹ ∈ X)
    (hfix : ∀ z ∈ X, δ * z * δ⁻¹ = z → z = 1) {a b : G} (ha : a ∈ X) (hb : b ∈ X)
    (h1 : δ * a * δ⁻¹ * a⁻¹ = δ * b * δ⁻¹ * b⁻¹) : a = b := by
  have hcX : δ * a * δ⁻¹ * a⁻¹ ∈ X := X.mul_mem (hδ a ha) (X.inv_mem ha)
  have hw : a * b⁻¹ ∈ X := X.mul_mem ha (X.inv_mem hb)
  set c : G := δ * a * δ⁻¹ * a⁻¹ with hc
  have e1 : δ * a * δ⁻¹ = c * a := by rw [hc]; group
  have e2 : δ * b * δ⁻¹ = c * b := by rw [h1]; group
  have h2 : δ * (a * b⁻¹) * δ⁻¹ = a * b⁻¹ := by
    calc δ * (a * b⁻¹) * δ⁻¹ = (δ * a * δ⁻¹) * (δ * b * δ⁻¹)⁻¹ := by group
      _ = (c * a) * (c * b)⁻¹ := by rw [e1, e2]
      _ = c * (a * b⁻¹) * c⁻¹ := by group
      _ = (a * b⁻¹) * c * c⁻¹ := by rw [hX c hcX _ hw]
      _ = a * b⁻¹ := by group
  exact mul_inv_eq_one.1 (hfix _ hw h2)

theorem eq_of_map_eq_of_injOn {M X : Type*} [Group M] [Group X] (ψ : M →* X)
    {T : Subgroup M}
    (hinj : ∀ x ∈ T, ψ x = 1 → x = 1) {x y : M} (hx : x ∈ T) (hy : y ∈ T) (h : ψ x = ψ y) :
    x = y := by
  have : x⁻¹ * y = 1 := hinj _ (T.mul_mem (T.inv_mem hx) hy) (by simp [map_mul, map_inv, h])
  exact inv_mul_eq_one.mp this

theorem exists_mem_not_mem_two {G : Type} [Group G] {B A M : Subgroup G} (hA : ¬ B ≤ A)
    (hM : ¬ B ≤ M) : ∃ g ∈ B, g ∉ A ∧ g ∉ M := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, haB, haA⟩ := not_le_iff_exists_mem_notMem.mp hA
  obtain ⟨m, hmB, hmM⟩ := not_le_iff_exists_mem_notMem.mp hM
  have haM : a ∈ M := hcon a haB haA
  have hmA : m ∈ A := by
    by_contra h
    exact hmM (hcon m hmB h)
  have hamA : a * m ∉ A := fun h => haA (by simpa using A.mul_mem h (A.inv_mem hmA))
  have hamM : a * m ∈ M := hcon _ (B.mul_mem haB hmB) hamA
  exact hmM (by simpa using M.mul_mem (M.inv_mem haM) hamM)

theorem four_comm {G : Type} [Group G] {A : Subgroup G}
    (hA2 : ∀ x ∈ A, x * x = 1) {x y : G} (hx : x ∈ A) (hy : y ∈ A) : x * y = y * x := by
  have h1 := inv_eq_of_mul_eq_one_right (hA2 (x * y) (A.mul_mem hx hy))
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (hA2 x hx),
    inv_eq_of_mul_eq_one_right (hA2 y hy)] at h1
  exact h1.symm

theorem getD_mem_of_mem {G : Type*} [Group G] {H : Subgroup G} {l : List G}
    (h : ∀ g ∈ l, g ∈ H) (i : ℕ) : l.getD i 1 ∈ H := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact H.one_mem
  | some g => exact h g (List.mem_of_getElem? hi)

theorem isMulCommutative_of_comm {Γ : Type*} [Group Γ] {X : Subgroup Γ}
    (h : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x) : IsMulCommutative ↥X :=
  ⟨⟨fun a b => Subtype.ext (h a a.2 b b.2)⟩⟩

theorem isMulCommutative_of_sq_eq_one {H : Type*} [Group H] {E : Subgroup H}
    (h : ∀ x ∈ E, x ^ 2 = 1) : IsMulCommutative E := by
  have inv : ∀ x ∈ E, x⁻¹ = x := fun x hx =>
    inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact h x hx)
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  change (a : H) * b = b * a
  have := inv _ (E.mul_mem a.2 b.2)
  rw [mul_inv_rev, inv _ a.2, inv _ b.2] at this
  exact this.symm

theorem kaL3_isCyclic_of_le {K : Type} [Group K] {A B : Subgroup K} [IsCyclic ↥B] (h : A ≤ B) :
    IsCyclic ↥A := by
  have : IsCyclic ↥(A.subgroupOf B) := inferInstance
  exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
    fun a => ⟨(Subgroup.subgroupOfEquivOfLe h).symm a,
      (Subgroup.subgroupOfEquivOfLe h).apply_symm_apply a⟩

theorem ksm_sig_mem {Y : Type} [Group Y] {A' L' : Subgroup Y}
    (hAL : A' ≤ Subgroup.normalizer (L' : Set Y)) {a : Y} (ha : a ∈ A') {n : Y} (hn : n ∈ L') :
    a * n * a⁻¹ ∈ L' :=
  (Subgroup.mem_normalizer_iff.mp (hAL ha) n).mp hn

open scoped commutatorElement in
open Subgroup in
theorem le_normalizer_of_forall_comm {X : Type*} [Group X] {H K : Subgroup X}
    (h : ∀ g ∈ K, ∀ x ∈ H, g * x = x * g) : K ≤ normalizer (H : Set X) := by
  intro g hg
  rw [mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [h g hg x hx, mul_inv_cancel_right]
    exact hx
  · intro hx
    have h2 := h g⁻¹ (inv_mem hg) _ hx
    have hx' : x = g⁻¹ * (g * x * g⁻¹) * g := by group
    rw [hx', h2, inv_mul_cancel_right]
    exact hx

theorem le_normalizer_of_forall_commute {G : Type*} [Group G] {H K : Subgroup G}
    (h : ∀ x ∈ H, ∀ y ∈ K, Commute x y) : H ≤ Subgroup.normalizer (K : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    have e : x * y * x⁻¹ = y := by
      rw [(h x hx y hy).eq, mul_assoc, mul_inv_cancel, mul_one]
    rw [e]
    exact hy
  · intro hy
    have h2 := (h x⁻¹ (H.inv_mem hx) _ hy).eq
    have e : y = x * y * x⁻¹ := by
      calc y = x⁻¹ * (x * y * x⁻¹) * x := by group
        _ = (x * y * x⁻¹) * x⁻¹ * x := by rw [h2]
        _ = x * y * x⁻¹ := by group
    rw [e]
    exact hy

theorem le_normalizer_of_forward {G : Type*} [Group G] (X Q : Subgroup G)
    (h : ∀ x ∈ X, ∀ y ∈ Q, x * y * x⁻¹ ∈ Q) : X ≤ Subgroup.normalizer (Q : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨fun hy => h x hx y hy, fun hy => ?_⟩
  have := h x⁻¹ (X.inv_mem hx) _ hy
  simpa [mul_assoc] using this

theorem le_normalizer_of_normal_coe {L : Type*} [Group L] (N : Subgroup L) [N.Normal]
    (A : Subgroup L) : A ≤ Subgroup.normalizer (N : Set L) := by
  intro x _
  rw [Subgroup.mem_normalizer_iff]
  intro n
  exact ⟨fun hn => by simpa using ‹N.Normal›.conj_mem n hn x,
    fun hn => by simpa [mul_assoc] using ‹N.Normal›.conj_mem _ hn x⁻¹⟩

theorem le_normalizer_self {G : Type*} [Group G] (A : Subgroup G) :
    A ≤ Subgroup.normalizer (A : Set G) := by
  intro h hh
  rw [Subgroup.mem_normalizer_iff]
  intro g
  refine ⟨fun hg => A.mul_mem (A.mul_mem hh hg) (A.inv_mem hh), fun hg => ?_⟩
  have := A.mul_mem (A.mul_mem (A.inv_mem hh) hg) hh
  convert this using 1
  group

theorem le_or_le_of_forall_mem {G : Type*} [Group G] {A B E : Subgroup G}
    (hE : ∀ x ∈ E, x ∈ A ∨ x ∈ B) : E ≤ A ∨ E ≤ B := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨x, hxE, hxA⟩ := Set.not_subset.1 hne.1
  obtain ⟨y, hyE, hyB⟩ := Set.not_subset.1 hne.2
  have hxB := (hE x hxE).resolve_left hxA
  have hyA := (hE y hyE).resolve_right hyB
  rcases hE (x * y) (mul_mem hxE hyE) with hxy | hxy
  · exact hxA (by simpa using mul_mem hxy (inv_mem hyA))
  · exact hyB (by simpa using mul_mem (inv_mem hxB) hxy)

theorem le_or_le_of_forall_mem_or {G : Type*} [Group G] {K A B : Subgroup G}
    (h : ∀ x ∈ K, x ∈ A ∨ x ∈ B) : K ≤ A ∨ K ≤ B := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨x, hxK, hxA⟩ := not_le_iff_exists_mem_notMem.mp hc.1
  obtain ⟨y, hyK, hyB⟩ := not_le_iff_exists_mem_notMem.mp hc.2
  have hxB := (h x hxK).resolve_left hxA
  have hyA := (h y hyK).resolve_right hyB
  rcases h (x * y) (K.mul_mem hxK hyK) with hA | hB
  · exact hxA (by simpa using A.mul_mem hA (A.inv_mem hyA))
  · exact hyB (by simpa using B.mul_mem (B.inv_mem hxB) hB)

theorem lf_conj_mem_iff {X : Type} [Group X] {K : Subgroup X} {s : X} (hs : s ∈ K) (x : X) :
    x ∈ K ↔ s * x * s⁻¹ ∈ K := by
  constructor
  · intro h
    exact K.mul_mem (K.mul_mem hs h) (K.inv_mem hs)
  · intro h
    have := K.mul_mem (K.mul_mem (K.inv_mem hs) h) hs
    simpa [mul_assoc] using this

theorem mem_normalizer_four {N : Type*} [Group N] {K : Subgroup N} {p q : N} (hp : p ∈ K)
    (hq : q ∈ K) (hK : ∀ y ∈ K, y = 1 ∨ y = p ∨ y = q ∨ y = p * q) {x : N} :
    x ∈ Subgroup.normalizer (K : Set N) ↔
      x * p * x⁻¹ ∈ K ∧ x * q * x⁻¹ ∈ K ∧ x⁻¹ * p * x ∈ K ∧ x⁻¹ * q * x ∈ K := by
  have key : ∀ z : N, z * p * z⁻¹ ∈ K → z * q * z⁻¹ ∈ K → ∀ y ∈ K, z * y * z⁻¹ ∈ K := by
    intro z h1 h2 y hy
    rcases hK y hy with rfl | rfl | rfl | rfl
    · simp
    · exact h1
    · exact h2
    · have : z * (p * q) * z⁻¹ = (z * p * z⁻¹) * (z * q * z⁻¹) := by group
      rw [this]
      exact K.mul_mem h1 h2
  constructor
  · intro hx
    have hx' : x⁻¹ ∈ Subgroup.normalizer (K : Set N) := (Subgroup.normalizer (K : Set N)).inv_mem hx
    refine ⟨(Subgroup.mem_normalizer_iff.1 hx p).1 hp, (Subgroup.mem_normalizer_iff.1 hx q).1 hq,
      ?_, ?_⟩
    · simpa using (Subgroup.mem_normalizer_iff.1 hx' p).1 hp
    · simpa using (Subgroup.mem_normalizer_iff.1 hx' q).1 hq
  · rintro ⟨h1, h2, h3, h4⟩
    rw [Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · exact key x h1 h2 y
    · intro hy
      have := key x⁻¹ (by simpa using h3) (by simpa using h4) _ hy
      simpa [mul_assoc] using this

theorem mem_normalizer_of_both {Γ : Type*} [Group Γ] {S : Subgroup Γ} {a : Γ}
    (h1 : ∀ x ∈ S, a * x * a⁻¹ ∈ S) (h2 : ∀ x ∈ S, a⁻¹ * x * a ∈ S) :
    a ∈ Subgroup.normalizer (S : Set Γ) :=
  Subgroup.mem_normalizer_iff.mpr fun x => ⟨h1 x, fun hx => by simpa [mul_assoc] using h2 _ hx⟩

open scoped commutatorElement in
open Subgroup in
theorem mem_normalizer_of_commute_all {G : Type*} [Group G] {H : Subgroup G} {a : G}
    (h : ∀ x ∈ H, x * a = a * x) : a ∈ normalizer (H : Set G) := by
  rw [mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [← h x hx, mul_inv_cancel_right]
    exact hx
  · intro hx
    have h1 := h _ hx
    rw [inv_mul_cancel_right] at h1
    rw [mul_left_cancel h1]
    exact hx

theorem mem_normalizer_of_forall_conj_eq {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (h : ∀ z ∈ H, g * z * g⁻¹ = z) : g ∈ Subgroup.normalizer (H : Set G) :=
  Subgroup.centralizer_le_normalizer _
    ((Subgroup.mem_centralizer_iff).2 fun z hz => by
      have hz' := h z hz
      have hcomm : g * z = z * g := by
        have := congrArg (· * g) hz'
        simpa [mul_assoc] using this
      exact hcomm.symm)

theorem mem_normalizer_of_inverts {Q : Type} [Group Q] {Ē : Subgroup Q} {g : Q}
    (h : ∀ e ∈ Ē, g * e * g⁻¹ = e⁻¹) : g ∈ Subgroup.normalizer (Ē : Set Q) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [h x hx]
    exact Ē.inv_mem hx
  · intro hs
    have h1 : g * (g * x * g⁻¹)⁻¹ * g⁻¹ = g * x * g⁻¹ := by
      rw [h _ (Ē.inv_mem hs), inv_inv]
    have h2 : (g * x * g⁻¹)⁻¹ = x := mul_left_cancel (mul_right_cancel h1)
    rw [← h2]
    exact Ē.inv_mem hs

theorem mem_normalizer_of_involution {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (hg : g * g = 1) (h : ∀ x ∈ H, g * x * g⁻¹ ∈ H) : g ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨h x, fun hx => ?_⟩
  have hgi : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg
  have := h _ hx
  rwa [hgi, show g * (g * x * g) * g = (g * g) * x * (g * g) by group, hg, one_mul,
    mul_one] at this

open Subgroup in
theorem mem_normalizer_of_mul_self_eq_one {G : Type*} [Group G] {g : G} (hgg : g * g = 1)
    {A : Subgroup G} (h : ∀ x ∈ A, g * x * g⁻¹ ∈ A) : g ∈ normalizer (A : Set G) := by
  have hg : g⁻¹ = g := inv_eq_of_mul_eq_one_right hgg
  rw [mem_normalizer_iff]
  intro x
  refine ⟨h x, fun hx => ?_⟩
  have e : g * (g * x * g⁻¹) * g⁻¹ = x := by
    rw [hg]
    calc g * (g * x * g) * g = (g * g) * x * (g * g) := by group
      _ = x := by rw [hgg, one_mul, mul_one]
  rw [← e]
  exact h _ hx

theorem mem_normalizer_of_pow_three {G : Type*} [Group G] {A : Subgroup G} {ξ : G} (hc : ξ ^ 3 = 1)
    (hcl : ∀ n ∈ A, ξ * n * ξ⁻¹ ∈ A) : ξ ∈ Subgroup.normalizer (A : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨hcl h, fun hm => ?_⟩
  have h3 := hcl _ (hcl _ hm)
  have e : ξ * (ξ * (ξ * h * ξ⁻¹) * ξ⁻¹) * ξ⁻¹ = h := by
    calc _ = ξ ^ 3 * h * (ξ ^ 3)⁻¹ := by simp only [pow_three, mul_assoc, mul_inv_rev]
      _ = h := by rw [hc, one_mul, inv_one, mul_one]
  rwa [e] at h3

theorem mem_of_pow_eq_one_of_pow_mem {G : Type*} [Group G] (N : Subgroup G) {x : G} {p m : ℕ}
    (hcop : Nat.Coprime p m) (hxp : x ^ p = 1) (hxm : x ^ m ∈ N) : x ∈ N := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * p + b * m = 1 := by
    have := Nat.isCoprime_iff_coprime.2 hcop
    obtain ⟨a, b, h⟩ := this
    exact ⟨a, b, h⟩
  have h1 : (x ^ p) ^ a * (x ^ m) ^ b = x := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
    rw [show (p : ℤ) * a + (m : ℤ) * b = 1 by linarith, zpow_one]
  rw [hxp, one_zpow, one_mul] at h1
  rw [← h1]
  exact zpow_mem hxm b

theorem mem_of_pow_mem_of_pow_mem {G : Type*} [Group G] {H : Subgroup G} {m : G} {a b : ℕ}
    (hab : Nat.Coprime a b) (h1 : m ^ a ∈ H) (h2 : m ^ b ∈ H) : m ∈ H := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
  have : m = (m ^ a) ^ u * (m ^ b) ^ v := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ u,
      mul_comm _ v, huv, zpow_one]
  rw [this]
  exact H.mul_mem (H.zpow_mem h1 u) (H.zpow_mem h2 v)

theorem mk_mul_ne {G : Type*} [Group G] {H : Subgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (h : a * b ≠ b * a) : (⟨a, ha⟩ : ↥H) * ⟨b, hb⟩ ≠ ⟨b, hb⟩ * ⟨a, ha⟩ := fun h' =>
  h (congrArg Subtype.val h')

theorem mt113_conj_mem {G : Type*} [Group G] {T D : Subgroup G}
    (h : T ≤ Subgroup.normalizer (D : Set G)) {t : G} (ht : t ∈ T) {x : G} (hx : x ∈ D) :
    t * x * t⁻¹ ∈ D :=
  (Subgroup.mem_set_normalizer_iff.1 (h ht) x).1 hx

theorem mul_pow_mem_of_normalizes {G : Type*} [Group G] {U : Subgroup G} {u h : G} (hu : u ∈ U)
    (hh : h ∈ Subgroup.normalizer (U : Set G)) (n : ℕ) : ∃ u' ∈ U, (u * h) ^ n = u' * h ^ n := by
  induction n with
  | zero => exact ⟨1, one_mem _, by rw [pow_zero, pow_zero, one_mul]⟩
  | succ n ih =>
    obtain ⟨u', hu', e⟩ := ih
    refine ⟨u' * (h ^ n * u * (h ^ n)⁻¹), mul_mem hu'
      ((Subgroup.mem_normalizer_iff.1 (pow_mem hh n) u).1 hu), ?_⟩
    rw [pow_succ (u * h) n, e]
    group

open scoped commutatorElement in
open Subgroup in
set_option linter.unusedSectionVars false in
theorem mul_pow_mul_inv_pow_mem {G : Type*} [Group G] {N H : Subgroup G}
    (hHN : H ≤ normalizer (N : Set G)) {n h : G} (hn : n ∈ N) (hh : h ∈ H) (m : ℕ) :
    (n * h) ^ m * (h ^ m)⁻¹ ∈ N := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hconj : h ^ m * n * (h ^ m)⁻¹ ∈ N :=
      (mem_normalizer_iff.1 (hHN (pow_mem hh m)) n).1 hn
    have e : (n * h) ^ (m + 1) * (h ^ (m + 1))⁻¹ =
        ((n * h) ^ m * (h ^ m)⁻¹) * (h ^ m * n * (h ^ m)⁻¹) := by
      rw [pow_succ, pow_succ]
      group
    rw [e]
    exact mul_mem ih hconj

open Subgroup in
theorem normal_le_normalizer' {Γ : Type*} [Group Γ] {B : Subgroup Γ} (hB : B.Normal)
    (Q : Subgroup Γ) : Q ≤ normalizer (B : Set Γ) := by
  intro q _
  rw [mem_normalizer_iff]
  intro y
  constructor
  · exact fun hy => hB.conj_mem y hy q
  · intro hy
    have := hB.conj_mem _ hy q⁻¹
    simpa [mul_assoc] using this

theorem normal_of_comm_group {G : Type} [Group G] (hG : ∀ x y : G, x * y = y * x)
    (N : Subgroup G) : N.Normal :=
  ⟨fun n hn g => by
    have h : g * n * g⁻¹ = n := by rw [hG g n, mul_inv_cancel_right]
    rw [h]
    exact hn⟩

theorem normalizer_of_conj_mem {Γ : Type} [Group Γ] {H : Subgroup Γ} {x : Γ} (hx3 : x ^ 3 = 1)
    (hH : ∀ n ∈ H, x * n * x⁻¹ ∈ H) : x ∈ Subgroup.normalizer (H : Set Γ) := by
  rw [Subgroup.mem_normalizer_iff]
  intro n
  refine ⟨hH n, fun hn => ?_⟩
  have h1 := hH _ (hH _ hn)
  have e : x * (x * (x * n * x⁻¹) * x⁻¹) * x⁻¹ = x ^ 3 * n * (x ^ 3)⁻¹ := by
    simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
  rw [e, hx3, one_mul, inv_one, mul_one] at h1
  exact h1

open scoped commutatorElement in
open Subgroup in
theorem normalizer_of_normal {X : Type} [Group X] {H : Subgroup X} (hH : H.Normal) (g : X) :
    g ∈ normalizer (H : Set X) := by
  rw [Subgroup.normalizer_eq_top_iff.mpr hH]
  exact mem_top g

theorem normalizer_of_stable {G : Type} [Group G] {T : Subgroup G} {w : G} (hw : w * w = 1)
    (h : ∀ x ∈ T, w * x * w⁻¹ ∈ T) : w ∈ Subgroup.normalizer (T : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨h x, fun hx => ?_⟩
  have hwinv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw
  have := h _ hx
  rwa [hwinv, show w * (w * x * w) * w = (w * w) * x * (w * w) by group, hw, one_mul,
    mul_one] at this

theorem opx3_pow_cent {Q : Type} [Group Q] {D : Subgroup Q} {g : Q}
    (h : ∀ x ∈ D, g * x * g⁻¹ = x) (n : ℕ) : ∀ x ∈ D, g ^ n * x * (g ^ n)⁻¹ = x := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    calc g ^ (n + 1) * x * (g ^ (n + 1))⁻¹ = g * (g ^ n * x * (g ^ n)⁻¹) * g⁻¹ := by
          rw [pow_succ']; group
      _ = x := by rw [ih x hx]; exact h x hx

theorem otg2_isMulCommutative {G : Type} [Group G] {H : Subgroup G}
    (h : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsMulCommutative H :=
  ⟨⟨fun a b => Subtype.ext (h a a.2 b b.2)⟩⟩

theorem pow_mul_inv_mem_13820b {G : Type} [Group G] {K : Subgroup G} {t k : G}
    (ht : t ∈ Subgroup.normalizer (K : Set G)) (hk : k ∈ K) (n : ℕ) :
    (t * k) ^ n * (t ^ n)⁻¹ ∈ K := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : t ^ (n + 1) * k * (t ^ (n + 1))⁻¹ ∈ K :=
      (Subgroup.mem_normalizer_iff.mp (Subgroup.pow_mem _ ht (n + 1)) k).mp hk
    have e : (t * k) ^ (n + 1) * (t ^ (n + 1))⁻¹ =
        ((t * k) ^ n * (t ^ n)⁻¹) * (t ^ (n + 1) * k * (t ^ (n + 1))⁻¹) := by
      rw [pow_succ, pow_succ]
      group
    rw [e]
    exact K.mul_mem ih h1

theorem pow_mul_mul_inv_pow_mem {G : Type*} [Group G] {N : Subgroup G} {s : G}
    (hs : ∀ c ∈ N, s * c * s⁻¹ ∈ N) (m : ℕ) {c : G} (hc : c ∈ N) :
    s ^ m * c * (s ^ m)⁻¹ ∈ N := by
  induction m generalizing c with
  | zero => simpa using hc
  | succ m ih =>
    have e : s ^ (m + 1) * c * (s ^ (m + 1))⁻¹ = s ^ m * (s * c * s⁻¹) * (s ^ m)⁻¹ := by
      rw [pow_succ]
      group
    rw [e]
    exact ih (hs c hc)

theorem rconj_pow_mem {R : Type*} [Group R] (W : Subgroup R) (g : R)
    (hg : ∀ w ∈ W, g * w * g⁻¹ ∈ W) :
    ∀ (k : ℕ) (w : R), w ∈ W → g ^ k * w * (g ^ k)⁻¹ ∈ W := by
  intro k
  induction k with
  | zero => intro w hw; simpa using hw
  | succ k ih =>
    intro w hw
    have := hg _ (ih w hw)
    have e : g ^ (k + 1) * w * (g ^ (k + 1))⁻¹ = g * (g ^ k * w * (g ^ k)⁻¹) * g⁻¹ := by
      rw [pow_succ', _root_.mul_inv_rev]; group
    rw [e]; exact this

theorem sixH_mem_normalizer_of_comm {G : Type} [Group G] {U : Subgroup G} {k : G}
    (hcomm : ∀ x ∈ U, x * k = k * x) : k ∈ Subgroup.normalizer (U : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have e : k * x * k⁻¹ = x := by rw [← hcomm x hx, mul_inv_cancel_right]
    rw [e]
    exact hx
  · intro hx
    have h : k * x * k⁻¹ * k = k * (k * x * k⁻¹) := hcomm _ hx
    have h1 : k * x = k * (k * x * k⁻¹) := by rw [← h]; group
    have e : x = k * x * k⁻¹ := mul_left_cancel h1
    rw [e]
    exact hx

theorem szh1c_pow_mul_mem_of_conj_mem {Y : Type*} [Group Y] {N : Subgroup Y} {a : Y}
    (ha : ∀ n ∈ N, a⁻¹ * n * a ∈ N) (n : Y) (hn : n ∈ N) (m : ℕ) :
    ∃ n' ∈ N, (a * n) ^ m = a ^ m * n' := by
  induction m with
  | zero => exact ⟨1, N.one_mem, by simp⟩
  | succ m ih =>
    obtain ⟨n', hn', h⟩ := ih
    refine ⟨a⁻¹ * n' * a * n, N.mul_mem (ha n' hn') hn, ?_⟩
    rw [pow_succ, h, pow_succ]
    group

theorem t6_pow_cf {G : Type} [Group G] {C₁ F : Subgroup G} (hFn : ∀ f ∈ F, ∀ c ∈ C₁, f * c * f⁻¹ ∈ C₁)
    {c f : G} (hc : c ∈ C₁) (hf : f ∈ F) (n : ℕ) : ∃ c' ∈ C₁, (c * f) ^ n = c' * f ^ n := by
  induction n with
  | zero => exact ⟨1, C₁.one_mem, by simp⟩
  | succ n ih =>
    obtain ⟨c', hc', h⟩ := ih
    refine ⟨c' * (f ^ n * c * (f ^ n)⁻¹), C₁.mul_mem hc' (hFn _ (F.pow_mem hf n) c hc), ?_⟩
    rw [pow_succ, h]
    group

theorem three_dvd_of_pow_mem {G : Type*} [Group G] {N : Subgroup G} {χ : G}
    (hχ3 : χ ^ 3 = 1) (hχN : χ ∉ N) {m : ℕ} (hm : χ ^ m ∈ N) : 3 ∣ m := by
  rw [pow_eq_pow_mod m hχ3] at hm
  have hχ : χ = (χ ^ 2) ^ 2 := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_succ, hχ3, one_mul]
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
  · omega
  · rw [h, pow_one] at hm
    exact absurd hm hχN
  · rw [h] at hm
    exact (hχN (by rw [hχ]; exact N.pow_mem hm 2)).elim

theorem v_comm {M : Type} [Group M] {H : Subgroup M}
    (hH : IsMulCommutative ↥H) {a b : M} (ha : a ∈ H) (hb : b ∈ H) : a * b = b * a :=
  congrArg Subtype.val (hH.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

section

open Subgroup
variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem le_normalizer_of_forall_conj {U A : Subgroup G}
    (hU : ∀ u ∈ U, ∀ a ∈ A, u * a * u⁻¹ ∈ A) : U ≤ normalizer (A : Set G) :=
  fun u hu => mem_normalizer_iff.2 fun a =>
    ⟨hU u hu a, fun ha => by simpa [mul_assoc] using hU u⁻¹ (inv_mem hu) _ ha⟩

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem le_normalizer_of_le_of_isMulCommutative {A N : Subgroup G} [IsMulCommutative ↥A]
    (hNA : N ≤ A) : A ≤ Subgroup.normalizer (N : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro n
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have hcomm : x * n * x⁻¹ = n := by rw [setLike_mul_comm hx (hNA hn)]; group
    rwa [hcomm]
  · have hnA : n ∈ A := by
      have hrw : n = x⁻¹ * (x * n * x⁻¹) * x := by group
      rw [hrw]
      exact A.mul_mem (A.mul_mem (A.inv_mem hx) (hNA hn)) hx
    have hcomm : x * n * x⁻¹ = n := by rw [setLike_mul_comm hx hnA]; group
    rwa [← hcomm]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem normalizer_diff_one (Q : Subgroup G) :
    Subgroup.normalizer ((Q : Set G) \ {1}) = Subgroup.normalizer (Q : Set G) := by
  ext g
  simp only [Subgroup.mem_set_normalizer_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    SetLike.mem_coe]
  refine ⟨fun hg u => ?_, fun hg u =>
    ⟨fun hu => ⟨(hg u).1 hu.1, by simpa [conj_eq_one_iff] using hu.2⟩,
      fun hu => ⟨(hg u).2 hu.1, by simpa [conj_eq_one_iff] using hu.2⟩⟩⟩
  by_cases hu1 : u = 1
  · subst hu1; simp
  · exact ⟨fun hu => ((hg u).1 ⟨hu, hu1⟩).1,
      fun hu => ((hg u).2 ⟨hu, by simpa [conj_eq_one_iff] using hu1⟩).1⟩

theorem pow_mul_mem_of_mem_normalizer {O : Subgroup G} {t o : G} (ht : t ∈ normalizer (O : Set G))
    (ho : o ∈ O) (m : ℕ) : ∃ o' ∈ O, (t * o) ^ m = t ^ m * o' := by
  induction m with
  | zero => exact ⟨1, O.one_mem, by simp⟩
  | succ m ih =>
    obtain ⟨o', ho', h⟩ := ih
    refine ⟨t⁻¹ * o' * t * o, O.mul_mem ((mem_normalizer_iff''.mp ht o').mp ho') ho, ?_⟩
    rw [pow_succ, h, pow_succ]
    group

end

section

open Subgroup
variable {G : Type} [Group G]

theorem le_normalizer_of_le_comm {A X Y : Subgroup G} (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hX : X ≤ A) (hY : Y ≤ A) : X ≤ normalizer (Y : Set G) := fun x hx =>
  Subgroup.mem_normalizer_iff.mpr fun y => by
    constructor
    · intro hy
      rwa [hA x (hX hx) y (hY hy), mul_inv_cancel_right]
    · intro hy
      have h1 : x * y * x⁻¹ * x = x * (x * y * x⁻¹) := hA _ (hY hy) x (hX hx)
      rw [inv_mul_cancel_right, mul_left_cancel_iff] at h1
      rwa [h1]

theorem sec35_mem_normalizer_of_comm {g : G} {N : Subgroup G} (h : ∀ n ∈ N, g * n = n * g) :
    g ∈ Subgroup.normalizer (N : Set G) :=
  Subgroup.centralizer_le_normalizer _
    (Subgroup.mem_centralizer_iff.mpr fun n hn => (h n hn).symm)

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem conj_comm_of_mem_normalizer {F : Subgroup G} {l b : G}
    (hl : l ∈ normalizer (F : Set G)) (hb : ∀ f ∈ F, f * b = b * f) :
    ∀ f ∈ F, f * (l * b * l⁻¹) = (l * b * l⁻¹) * f := by
  intro f hf
  have hf' : l⁻¹ * f * l ∈ F := (Subgroup.mem_normalizer_iff''.mp hl f).mp hf
  have h1 := hb _ hf'
  calc f * (l * b * l⁻¹) = l * ((l⁻¹ * f * l) * b) * l⁻¹ := by group
    _ = l * (b * (l⁻¹ * f * l)) * l⁻¹ := by rw [h1]
    _ = (l * b * l⁻¹) * f := by group

omit [Finite G] in
theorem inv_conj_mem_of_mem_normalizer {V : Subgroup G} {g : G} (hg : g ∈ normalizer (V : Set G)) {h : G}
    (hh : h ∈ V) : g⁻¹ * h * g ∈ V := by
  simpa using (mem_normalizer_iff.mp (inv_mem hg) h).mp hh

omit [Finite G] in
theorem mul_pow_mul_inv_mem {L : Subgroup G} {l p : G} (hl : l ∈ L)
    (hp : p ∈ normalizer (L : Set G)) (m : ℕ) : (l * p) ^ m * (p ^ m)⁻¹ ∈ L := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (l * p) ^ (m + 1) * (p ^ (m + 1))⁻¹ =
        ((l * p) ^ m * (p ^ m)⁻¹) * (p ^ m * l * (p ^ m)⁻¹) := by
      rw [pow_succ, pow_succ]
      group
    rw [h1]
    exact L.mul_mem ih ((mem_normalizer_iff.mp (pow_mem hp m) l).mp hl)

omit [Finite G] in
theorem pow_mul_mem_coset {K : Subgroup G} {o : G} (ho : o ∈ normalizer (K : Set G)) {k : G}
    (hk : k ∈ K) (m : ℕ) : ∃ k' ∈ K, (k * o) ^ m = k' * o ^ m := by
  induction m with
  | zero => exact ⟨1, K.one_mem, by simp⟩
  | succ m ih =>
    obtain ⟨k', hk', h⟩ := ih
    refine ⟨k' * (o ^ m * k * (o ^ m)⁻¹), K.mul_mem hk' ?_, ?_⟩
    · exact (mem_normalizer_iff.mp (pow_mem ho m) k).mp hk
    · rw [pow_succ, h]
      group

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {P : Subgroup G}

omit [Finite G] in
theorem mem_normalizer_of_conj' {P : Subgroup G} {l : G}
    (h : ∀ p ∈ P, l * p * l⁻¹ ∈ P) (h' : ∀ p ∈ P, l⁻¹ * p * l ∈ P) :
    l ∈ normalizer (P : Set G) := mem_normalizer_iff.mpr fun p =>
  ⟨h p, fun hp => by simpa [mul_assoc] using h' _ hp⟩

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {X : Subgroup G}

omit [Finite G] in
theorem comm_mem_of_mem {x d : G} (hx : x ∈ X) (hd : d ∈ normalizer (X : Set G)) :
    x * d * x⁻¹ * d⁻¹ ∈ X := by
  have h := X.mul_mem hx ((mem_normalizer_iff.mp hd _).mp (X.inv_mem hx))
  rwa [show x * (d * x⁻¹ * d⁻¹) = x * d * x⁻¹ * d⁻¹ by group] at h

end

section

open Subgroup
variable {G : Type} [Group G] {K : Subgroup G}

theorem conj_mem_of_normalizer {s : G} (hs : s ∈ normalizer (K : Set G)) {k : G} (hk : k ∈ K) :
    s * k * s⁻¹ ∈ K := (mem_normalizer_iff.mp hs k).mp hk

end

section

open Subgroup
variable {G : Type} [Group G] {L : Subgroup G} {Q : Type} [Group Q] {π : L →* Q}

theorem sz32_psi_conj (π : L →* Q) {l y : G} (hl : l ∈ L) (hy : y ∈ L) :
    π ⟨l * y * l⁻¹, L.mul_mem (L.mul_mem hl hy) (L.inv_mem hl)⟩ =
      π ⟨l, hl⟩ * π ⟨y, hy⟩ * (π ⟨l, hl⟩)⁻¹ := by
  rw [← map_inv, ← map_mul, ← map_mul]
  rfl

end

section

open Subgroup
variable {H : Type} [Group H]

theorem normalizer_of_both {g : H} {L : Subgroup H} (h1 : ∀ x ∈ L, g * x * g⁻¹ ∈ L)
    (h2 : ∀ x ∈ L, g⁻¹ * x * g ∈ L) : g ∈ normalizer (L : Set H) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨h1 x, fun hx => ?_⟩
  have := h2 _ hx
  simpa [mul_assoc] using this

end

section

open Subgroup
variable {O : Type*} [Group O] [Finite O] {L : Subgroup O}

omit [Finite O] in
theorem inv_conj_mem_L {k y : O} (hk : k ∈ normalizer (L : Set O)) (hy : y ∈ L) :
    k⁻¹ * y * k ∈ L := by
  have := (mem_normalizer_iff.mp (inv_mem hk) y).mp hy
  simpa using this

end

section

open Subgroup
variable {P : Type*} [Group P] [Finite P]

omit [Finite P] in
theorem isCyclic_of_le_isCyclic {H Y : Subgroup P} (hH : IsCyclic H) (hYH : Y ≤ H) :
    IsCyclic Y :=
  (Subgroup.subgroupOfEquivOfLe hYH).isCyclic.1 inferInstance

end

section

open Subgroup
variable {Q : Type*} [Group Q] [Finite Q] {A : Subgroup Q} {A' : Subgroup Q}

end

section

open Subgroup
variable {X : Type} [Group X]

theorem exists_pow_mul_mem {H K : Subgroup X} (hKn : ∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K)
    {m k : X} (hm : m ∈ H) (hk : k ∈ K) (i : ℕ) : ∃ k' ∈ K, (m * k) ^ i = m ^ i * k' := by
  induction i with
  | zero => exact ⟨1, K.one_mem, by simp⟩
  | succ i ih =>
    obtain ⟨k', hk', h⟩ := ih
    refine ⟨(m⁻¹ * k' * m) * k, K.mul_mem ?_ hk, ?_⟩
    · have := hKn m⁻¹ (H.inv_mem hm) k' hk'
      simpa using this
    · rw [pow_succ, h]
      group

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem pow_mul_mem_of_normalizes {U : Subgroup X} {y : X} (hy : y ∈ normalizer (U : Set X)) {u : X}
    (hu : u ∈ U) (m : ℕ) : ∃ u' ∈ U, (y * u) ^ m = y ^ m * u' := by
  induction m with
  | zero => exact ⟨1, U.one_mem, by simp⟩
  | succ m ih =>
    obtain ⟨u', hu', h⟩ := ih
    have hc : y⁻¹ * u' * y ∈ U := by
      simpa using (mem_normalizer_iff.1 (inv_mem hy) u').1 hu'
    refine ⟨y⁻¹ * u' * y * u, U.mul_mem hc hu, ?_⟩
    rw [pow_succ, h, pow_succ]
    group

omit [Finite X] in
theorem uc22pws_isMulCommutative_of_le {E H : Subgroup X} (hEab : IsMulCommutative E) (h : H ≤ E) :
    IsMulCommutative H := by
  have := hEab
  exact IsMulCommutative.of_comm fun a b =>
    Subtype.ext (setLike_mul_comm (h a.2) (h b.2))

omit [Finite X] in
theorem uc22pws_le_normalizer {E H K : Subgroup X} (hEab : IsMulCommutative E) (hH : H ≤ E)
    (hK : K ≤ E) : H ≤ normalizer (K : Set X) := by
  have := hEab
  exact fun h hh => Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.2 fun k hk =>
    setLike_mul_comm (hK hk) (hH hh))

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
theorem case2ab_mem_normalizer_of_pow_coprime {H : Subgroup Y} {y : Y} {n : ℕ}
    (hy : y ^ n = 1) {m : ℕ} (hm : Nat.Coprime m n) (hym : y ^ m ∈ normalizer (H : Set Y)) :
    y ∈ normalizer (H : Set Y) := by
  rcases Nat.lt_or_ge 1 n with hn | hn
  · obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hm hn
    have h1 : y = (y ^ m) ^ k := by
      rw [← pow_mul, pow_eq_pow_mod (m * k) hy, hk, pow_one]
    rw [h1]
    exact pow_mem hym k
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · have hm1 : m = 1 := by simpa using hm
      subst hm1
      simpa using hym
    · have hy1 : y = 1 := by simpa using hy
      subst hy1
      exact one_mem _

end

section

open scoped BigOperators Classical Pointwise
variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
theorem mem_normalizer_Q {P Q : Subgroup G} {g : G} (hQ : ∀ x, x ∈ Q ↔ g⁻¹ * x * g ∈ P)
    {n : G} : n ∈ Subgroup.normalizer (Q : Set G) ↔
      g⁻¹ * n * g ∈ Subgroup.normalizer (P : Set G) := by
  simp only [Subgroup.mem_normalizer_iff, hQ]
  constructor
  · intro h y
    have := h (g * y * g⁻¹)
    rwa [show g⁻¹ * (g * y * g⁻¹) * g = y by group,
      show g⁻¹ * (n * (g * y * g⁻¹) * n⁻¹) * g = g⁻¹ * n * g * y * (g⁻¹ * n * g)⁻¹ by group]
      at this
  · intro h y
    have := h (g⁻¹ * y * g)
    rwa [show g⁻¹ * n * g * (g⁻¹ * y * g) * (g⁻¹ * n * g)⁻¹ = g⁻¹ * (n * y * n⁻¹) * g by group]
      at this

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G]

theorem isMulCommutative_of_le' {U W : Subgroup G} [IsMulCommutative ↥W] (hUW : U ≤ W) :
    IsMulCommutative ↥U :=
  IsMulCommutative.of_comm fun a b => Subtype.ext (show (a : G) * b = b * a from
    congrArg Subtype.val (mul_comm (⟨a, hUW a.2⟩ : ↥W) ⟨b, hUW b.2⟩))

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem mem_of_pow_mem_of_coprime_GB1 {Q : Subgroup G} {d : G} {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : d ^ a ∈ Q) (hb : d ^ b ∈ Q) : d ∈ Q := by
  have h1 : d = d ^ ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by
    rw [← Nat.gcd_eq_gcd_ab, Nat.Coprime.gcd_eq_one hab]
    simp
  rw [h1, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  exact Q.mul_mem (Q.zpow_mem ha _) (Q.zpow_mem hb _)

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G] {V : Subgroup G} [IsMulCommutative ↥V]

theorem comm_of_mem_M₁ {a b : G} (ha : a ∈ V) (hb : b ∈ V) : a * b = b * a :=
  congrArg Subtype.val (mul_comm (⟨a, ha⟩ : ↥V) ⟨b, hb⟩)

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G] {V : Subgroup G} {M : Type} [AddCommGroup M] {f : ↥V → M}

theorem map_one_of_add (hmul : ∀ u u' : ↥V, f (u * u') = f u + f u') : f 1 = 0 := by
  have h := hmul 1 1
  rw [mul_one] at h
  exact (add_eq_left.mp h.symm)

end

section

open scoped IsMulCommutative Pointwise commutatorElement
variable {G : Type*} [Group G]

theorem le_normalizer_of_le_of_commute {V A B : Subgroup G}
    (hVc : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x) (hAV : A ≤ V) (hBV : B ≤ V) :
    A ≤ Subgroup.normalizer (B : Set G) := by
  intro a ha
  rw [Subgroup.mem_normalizer_iff]
  intro b
  constructor
  · intro hb
    rw [hVc a (hAV ha) b (hBV hb), mul_assoc, mul_inv_cancel, mul_one]
    exact hb
  · intro hb
    have hb' : b = a⁻¹ * (a * b * a⁻¹) * a := by group
    rw [hb']
    have hx : a * b * a⁻¹ ∈ V := hBV hb
    rw [hVc a⁻¹ (V.inv_mem (hAV ha)) _ hx, mul_assoc, inv_mul_cancel, mul_one]
    exact hb

end

section

open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G]

theorem commK_mem {Z : Subgroup G} {g z : G} (hg : g ∈ normalizer (Z : Set G))
    (hz : z ∈ Z) : g * z * g⁻¹ * z⁻¹ ∈ Z :=
  mul_mem ((mem_normalizer_iff.mp hg z).mp hz) (inv_mem hz)

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem mem_normalizer_normalizer_of {X : Subgroup G} {n : G} (hn : n ∈ normalizer (X : Set G)) :
    n ∈ normalizer ((normalizer (X : Set G) : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff]
  intro w
  refine ⟨fun h => mul_mem (mul_mem hn h) (inv_mem hn), fun h => ?_⟩
  have h1 := mul_mem (mul_mem (inv_mem hn) h) hn
  simpa [mul_assoc] using h1

end

section

open scoped Pointwise
variable {G : Type u} [Group G] [Finite G] {E : Subgroup G}

omit [Finite G] in
theorem ne_one_of_not_mem_sup {b : G} (hbE : b ∉ E) : b ≠ 1 := fun h => hbE (h ▸ one_mem E)

end

section

open scoped Pointwise
variable {G : Type*} [Group G]

theorem exists_mul_eq_of_two_cells (B U : Subgroup G) (hUB : U ≤ B) (c₀ : G)
    (hcell : ∀ g : G, g ∈ B ∨ ∃ b ∈ B, ∃ u ∈ U, g = b * c₀ * u) (A : Subgroup G) [A.Normal]
    {a : G} (haA : a ∈ A) (haB : a ∉ B) (g : G) : ∃ x ∈ A, ∃ y ∈ B, g = x * y := by
  by_cases hg : g ∈ B
  · exact ⟨1, A.one_mem, g, hg, (one_mul g).symm⟩
  obtain ⟨b₁, hb₁, u₁, hu₁, rfl⟩ := (hcell a).resolve_left haB
  obtain ⟨b₂, hb₂, u₂, hu₂, rfl⟩ := (hcell g).resolve_left hg
  refine ⟨(b₂ * b₁⁻¹) * (b₁ * c₀ * u₁) * (b₂ * b₁⁻¹)⁻¹, ‹A.Normal›.conj_mem _ haA _,
    (b₂ * b₁⁻¹) * (u₁⁻¹ * u₂), B.mul_mem (B.mul_mem hb₂ (B.inv_mem hb₁))
      (hUB (U.mul_mem (U.inv_mem hu₁) hu₂)), ?_⟩
  group

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem commute_of_forall_mul_self {V : Subgroup G} (hV : ∀ u ∈ V, u * u = 1) {a b : G}
    (ha : a ∈ V) (hb : b ∈ V) : Commute a b := by
  have hab := hV _ (mul_mem ha hb)
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (hV a ha)
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (hV b hb)
  show a * b = b * a
  calc a * b = (a * b)⁻¹ := (inv_eq_of_mul_eq_one_right hab).symm
    _ = b * a := by rw [mul_inv_rev, ha', hb']

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem exists_pow_mul_eq_pow_mul {N : Subgroup G} {s o : G} (hs : s ∈ Subgroup.normalizer (N : Set G))
    (ho : o ∈ N) (n : ℕ) : ∃ o' ∈ N, (s * o) ^ n = s ^ n * o' := by
  induction n with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨o', ho', he⟩ := ih
    refine ⟨(s⁻¹ * o' * s) * o, mul_mem ?_ ho, ?_⟩
    · have := (Subgroup.mem_normalizer_iff.mp (inv_mem hs) o').mp ho'
      simpa using this
    · rw [pow_succ, he, pow_succ]
      group

omit [Finite G] in
theorem inv_pow_mul_pow_mem {N : Subgroup G} {a n : G} (ha : a ∈ Subgroup.normalizer (N : Set G))
    (hn : n ∈ N) (m : ℕ) : (a ^ m)⁻¹ * (a * n) ^ m ∈ N := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (a ^ (m + 1))⁻¹ * (a * n) ^ (m + 1) =
        a⁻¹ * ((a ^ m)⁻¹ * (a * n) ^ m) * a⁻¹⁻¹ * n := by
      rw [pow_succ, pow_succ]
      group
    rw [e]
    exact N.mul_mem ((Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ ha) _).mp ih) hn

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
theorem exists_pow_eq_mul {L : Subgroup G} {l t : G} (hl : l ∈ L)
    (ht : t ∈ Subgroup.normalizer (L : Set G)) (n : ℕ) : ∃ l' ∈ L, (l * t) ^ n = l' * t ^ n := by
  induction n with
  | zero => exact ⟨1, L.one_mem, by simp⟩
  | succ n ih =>
    obtain ⟨l', hl', he⟩ := ih
    refine ⟨l' * (t ^ n * l * (t ^ n)⁻¹), L.mul_mem hl' ?_, ?_⟩
    · exact (Subgroup.mem_normalizer_iff.mp (Subgroup.pow_mem _ ht n) l).mp hl
    · rw [pow_succ, he]
      group

end

section

open scoped Pointwise
variable {S : Type} [Group S]

theorem mul_comm_of_isCyclic {D : Subgroup S} (hD : IsCyclic D) {a b : S} (ha : a ∈ D)
    (hb : b ∈ D) : a * b = b * a := by
  have := hD
  exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : D) ⟨b, hb⟩)

end

section

open scoped Pointwise
variable {X : Type*} [Group X]

end

section

open scoped Pointwise IsMulCommutative
open Subgroup
variable {Γ : Type*} [Group Γ] [Finite Γ]

omit [Finite Γ] in
theorem exists_pow_eq_mul_pow {L₀ : Subgroup Γ} {s : Γ} (hs : s ∈ normalizer (L₀ : Set Γ))
    {l : Γ} (hl : l ∈ L₀) (k : ℕ) : ∃ l' ∈ L₀, (l * s) ^ k = l' * s ^ k := by
  induction k with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨l', hl', he⟩ := ih
    have hk : s ^ k ∈ normalizer (L₀ : Set Γ) := pow_mem hs k
    refine ⟨l' * (s ^ k * l * (s ^ k)⁻¹), mul_mem hl' ((mem_normalizer_iff.mp hk l).mp hl), ?_⟩
    rw [pow_succ, he, pow_succ]
    group

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem isMulCommutative_of_forall_sq_eq_one {T : Subgroup G} (h : ∀ x ∈ T, x ^ 2 = 1) :
    IsMulCommutative T := by
  have hinv : ∀ x ∈ T, x⁻¹ = x := fun x hx =>
    inv_eq_of_mul_eq_one_left (by rw [← sq]; exact h x hx)
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  simp only [coe_mul]
  have hab := hinv _ (mul_mem a.2 b.2)
  rw [mul_inv_rev, hinv _ a.2, hinv _ b.2] at hab
  exact hab.symm

end

section

open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_mem_swap {P : Subgroup G} {b q : G} (h : b * q * b⁻¹ * q⁻¹ ∈ P) :
    q * b * q⁻¹ * b⁻¹ ∈ P := by
  have := P.inv_mem h
  simpa [mul_assoc] using this

end

section

open scoped commutatorElement
open Subgroup
variable {D : Type} [Group D]

theorem commutator_mem_of_sq_mem {W A : Subgroup D} (hWA : ∀ r ∈ W, ∀ a ∈ A, r * a = a * r)
    (hsq : ∀ x ∈ W, x * x ∈ A) {x z : D} (hx : x ∈ W) (hz : z ∈ W) :
    x * z * x⁻¹ * z⁻¹ ∈ A := by
  have e1 : x * z * x⁻¹ * z⁻¹ = (x * z * (x * z)) * (z⁻¹ * (x * x)⁻¹ * z) * (z * z)⁻¹ := by group
  have h1 : z⁻¹ * (x * x)⁻¹ * z = (x * x)⁻¹ := by
    rw [mul_assoc, ← hWA z hz _ (inv_mem (hsq x hx)), ← mul_assoc, inv_mul_cancel, one_mul]
  rw [e1, h1]
  exact mul_mem (mul_mem (hsq _ (mul_mem hx hz)) (inv_mem (hsq x hx))) (inv_mem (hsq z hz))

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem conj_mem_center_of_mem_normalizer {R : Subgroup G} {n z : G}
    (hn : n ∈ normalizer (R : Set G)) (hz : z ∈ R) (hzc : ∀ r ∈ R, z * r = r * z) :
    n * z * n⁻¹ ∈ R ∧ ∀ r ∈ R, n * z * n⁻¹ * r = r * (n * z * n⁻¹) := by
  refine ⟨(mem_normalizer_iff.1 hn z).1 hz, fun r hr => ?_⟩
  have hr' : n⁻¹ * r * n ∈ R := by
    have := (mem_normalizer_iff.1 (inv_mem hn) r).1 hr
    simpa using this
  have h1 := hzc _ hr'
  calc n * z * n⁻¹ * r = n * (z * (n⁻¹ * r * n)) * n⁻¹ := by group
    _ = n * ((n⁻¹ * r * n) * z) * n⁻¹ := by rw [h1]
    _ = r * (n * z * n⁻¹) := by group

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] {U : Subgroup G}

theorem conj_mem_of_norm {g : G} (hg : g ∈ normalizer (U : Set G)) {u : G} (hu : u ∈ U) :
    g * u * g⁻¹ ∈ U := (mem_normalizer_iff.mp hg u).mp hu

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem conj_mem_of_mem_normalizer' {H : Subgroup G} {c h : G} (hc : c ∈ normalizer (H : Set G))
    (hh : h ∈ H) : c * h * c⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.mp hc h).mp hh

theorem normalizer_conj_mem {X : Subgroup G} {g : G} (hg : g ∈ normalizer (X : Set G)) :
    (∀ x ∈ X, g * x * g⁻¹ ∈ X) ∧ ∀ x ∈ X, g⁻¹ * x * g ∈ X := by
  rw [Subgroup.mem_normalizer_iff] at hg
  refine ⟨fun x hx => (hg x).1 hx, fun x hx => ?_⟩
  rw [hg]
  simpa [mul_assoc] using hx

theorem normalizes_of_sq_one {y : G} (hy : y * y = 1) {N : Subgroup G}
    (h : ∀ g ∈ N, y * g * y⁻¹ ∈ N) : y ∈ normalizer (N : Set G) := by
  rw [mem_normalizer_iff]
  intro g
  refine ⟨h g, fun hg => ?_⟩
  have := h _ hg
  have e : y * (y * g * y⁻¹) * y⁻¹ = g := by
    have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
    rw [hyi]
    calc y * (y * g * y) * y = (y * y) * g * (y * y) := by group
      _ = g := by rw [hy]; group
  rwa [e] at this

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem keyRR_mem_normalizer_of {N : Subgroup G} {g : G} (h : ∀ x ∈ N, g * x * g⁻¹ ∈ N)
    (h' : ∀ x ∈ N, g⁻¹ * x * g⁻¹⁻¹ ∈ N) : g ∈ normalizer (N : Set G) := by
  rw [mem_normalizer_iff]
  intro x
  exact ⟨fun hx => h x hx, fun hx => by simpa [mul_assoc] using h' _ hx⟩

omit [Finite G] in
theorem sec38v_mem_normalizer_of_centralizes {J : Subgroup G} {b : G} (hc : ∀ a ∈ J, b * a * b⁻¹ = a) :
    b ∈ normalizer (J : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    rw [hc h hh]
    exact hh
  · intro hh
    have e : b * (b * h * b⁻¹) * b⁻¹ = b * h * b⁻¹ := hc _ hh
    have e2 : b * h * b⁻¹ = h := by
      have := congrArg (fun x => b⁻¹ * x * b) e
      group at this ⊢
      exact this
    rw [← e2]
    exact hh

end

section

open scoped commutatorElement
open Subgroup
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem conclC_conj_mem {H : Subgroup K} {g : K} (hg : g ∈ normalizer (H : Set K)) (x : K) :
    x ∈ H ↔ g * x * g⁻¹ ∈ H :=
  Subgroup.mem_normalizer_iff.mp hg x

end

section

open scoped commutatorElement
open Subgroup
variable {W : Type} [Group W] [Finite W]

omit [Finite W] in
theorem i2_le_normalizer_of_comm {K₁ K₂ : Subgroup W} (hcomm : ∀ a ∈ K₁, ∀ b ∈ K₂, Commute a b) :
    K₂ ≤ normalizer (K₁ : Set W) := by
  intro b hb
  have h : ∀ c ∈ K₂, ∀ a ∈ K₁, c * a * c⁻¹ = a := fun c hc a ha => by
    have := (hcomm a ha c hc).eq
    calc c * a * c⁻¹ = (a * c) * c⁻¹ := by rw [← this]
      _ = a := by group
  rw [mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [h b hb x hx]
    exact hx
  · intro hx
    have h1 := h b⁻¹ (K₂.inv_mem hb) (b * x * b⁻¹) hx
    have e : b⁻¹ * (b * x * b⁻¹) * b⁻¹⁻¹ = x := by group
    rw [e] at h1
    rw [h1]
    exact hx

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem exists_mem_notMem_notMem {V H K : Subgroup G} (hH : ¬ V ≤ H) (hK : ¬ V ≤ K) :
    ∃ x ∈ V, x ∉ H ∧ x ∉ K := by
  obtain ⟨h, hhV, hhH⟩ := not_le_iff_exists_mem_notMem.1 hH
  obtain ⟨k, hkV, hkK⟩ := not_le_iff_exists_mem_notMem.1 hK
  by_cases h1 : h ∈ K
  · by_cases h2 : k ∈ H
    · refine ⟨h * k, V.mul_mem hhV hkV, fun hm => hhH ?_, fun hm => hkK ?_⟩
      · simpa using H.mul_mem hm (H.inv_mem h2)
      · simpa using K.mul_mem (K.inv_mem h1) hm
    · exact ⟨k, hkV, h2, hkK⟩
  · exact ⟨h, hhV, hhH, h1⟩

theorem modelB_mem_normalizer_of_comm {g : G} {K : Subgroup G} (hg : ∀ k ∈ K, g * k = k * g) :
    g ∈ Subgroup.normalizer (K : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    rw [hg y hy, mul_inv_cancel_right]
    exact hy
  · intro hy
    have e : g * (g * y * g⁻¹) = g * y := by rw [hg _ hy]; group
    rw [mul_left_cancel e] at hy
    exact hy

theorem pow_mul_mem_mul_pow {I K : Subgroup G} (hK : K ≤ Subgroup.normalizer (I : Set G)) {i s : G}
    (hi : i ∈ I) (hs : s ∈ K) (n : ℕ) : ∃ i' ∈ I, (i * s) ^ n = i' * s ^ n := by
  induction n with
  | zero => exact ⟨1, I.one_mem, by simp⟩
  | succ n ih =>
    obtain ⟨i', hi', h⟩ := ih
    refine ⟨i' * (s ^ n * i * (s ^ n)⁻¹), I.mul_mem hi' ?_, ?_⟩
    · exact (Subgroup.mem_normalizer_iff.mp (hK (K.pow_mem hs n)) i).mp hi
    · rw [pow_succ, h]; group

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem comm_mem_self {K : Subgroup G} {b c : G} (hb : b ∈ K) (hc : c ∈ K) :
    b * c * b⁻¹ * c⁻¹ ∈ K :=
  K.mul_mem (K.mul_mem (K.mul_mem hb hc) (K.inv_mem hb)) (K.inv_mem hc)

theorem conj_inv_mem_of_le_normalizer {X S : Subgroup G} (h : X ≤ Subgroup.normalizer (S : Set G)) {g s : G}
    (hg : g ∈ X) (hs : s ∈ S) : g⁻¹ * s * g ∈ S := by
  have := (Subgroup.mem_normalizer_iff.mp (h (X.inv_mem hg)) s).mp hs
  simpa using this

theorem conj_mem_of_normalizes {X S : Subgroup G} (h : X ≤ Subgroup.normalizer (S : Set G)) {g s : G}
    (hg : g ∈ X) (hs : s ∈ S) : g * s * g⁻¹ ∈ S :=
  (Subgroup.mem_normalizer_iff.mp (h hg) s).mp hs

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem isCyclic_of_le' {H K : Subgroup G} (hK : IsCyclic K) (hHK : H ≤ K) : IsCyclic H := by
  have : IsCyclic (H.subgroupOf K) := Subgroup.isCyclic _
  exact (Subgroup.subgroupOfEquivOfLe hHK).isCyclic.mp this

omit [Finite G] in
theorem normalizer_of_comm {L N : Subgroup G} (hLN : L ≤ N)
    (hc : ∀ x ∈ N, ∀ y ∈ N, x * y * x⁻¹ * y⁻¹ ∈ L) : N ≤ Subgroup.normalizer (L : Set G) := by
  intro w hw
  rw [Subgroup.mem_normalizer_iff]
  intro v
  have key : ∀ w ∈ N, ∀ v ∈ L, w * v * w⁻¹ ∈ L := by
    intro w hw v hv
    have e : w * v * w⁻¹ = (w * v * w⁻¹ * v⁻¹) * v := by group
    rw [e]
    exact L.mul_mem (hc w hw v (hLN hv)) hv
  refine ⟨fun hv => key w hw v hv, fun hv => ?_⟩
  have := key w⁻¹ (N.inv_mem hw) _ hv
  rwa [inv_inv, show w⁻¹ * (w * v * w⁻¹) * w = v by group] at this

omit [Finite G] in
theorem sec53_commutator_mul_left {U : Subgroup G} (hUc : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a) {s : G}
    (hs : s ∈ Subgroup.normalizer (U : Set G)) {u u' : G} (hu : u ∈ U) (hu' : u' ∈ U) :
    u * u' * s * (u * u')⁻¹ * s⁻¹ = (u * s * u⁻¹ * s⁻¹) * (u' * s * u'⁻¹ * s⁻¹) := by
  have h1 : s * u⁻¹ * s⁻¹ ∈ U := (Subgroup.mem_normalizer_iff.mp hs _).mp (inv_mem hu)
  have h2 : s * u'⁻¹ * s⁻¹ ∈ U := (Subgroup.mem_normalizer_iff.mp hs _).mp (inv_mem hu')
  have e : u' * (s * u'⁻¹ * s⁻¹) * (s * u⁻¹ * s⁻¹) = (s * u⁻¹ * s⁻¹) * (u' * (s * u'⁻¹ * s⁻¹)) :=
    hUc _ (mul_mem hu' h2) _ h1
  calc u * u' * s * (u * u')⁻¹ * s⁻¹ = u * (u' * (s * u'⁻¹ * s⁻¹) * (s * u⁻¹ * s⁻¹)) := by group
    _ = u * ((s * u⁻¹ * s⁻¹) * (u' * (s * u'⁻¹ * s⁻¹))) := by rw [e]
    _ = (u * s * u⁻¹ * s⁻¹) * (u' * s * u'⁻¹ * s⁻¹) := by group

end

section

open scoped commutatorElement
variable {H : Type*} [Group H] (L : Subgroup H) [L.Normal]

end

section

open scoped commutatorElement
variable {Q : Type} [Group Q] {L : Subgroup Q}

theorem commute_conj_of_normalizer {g w : Q} (hg : g ∈ Subgroup.normalizer (L : Set Q))
    (hw : ∀ l ∈ L, w * l = l * w) : ∀ l ∈ L, g * w * g⁻¹ * l = l * (g * w * g⁻¹) := by
  intro l hl
  have hl' : g⁻¹ * l * g ∈ L := by
    refine (Subgroup.mem_normalizer_iff.mp hg _).mpr ?_
    rwa [show g * (g⁻¹ * l * g) * g⁻¹ = l by group]
  have h1 := hw _ hl'
  calc g * w * g⁻¹ * l = g * (w * (g⁻¹ * l * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * l * g) * w) * g⁻¹ := by rw [h1]
    _ = l * (g * w * g⁻¹) := by group

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

theorem commutator_prod {U V : Subgroup X} (hUV : ∀ u ∈ U, ∀ v ∈ V, u * v = v * u)
    {u u' v v' : X} (hu : u ∈ U) (hu' : u' ∈ U) (hv : v ∈ V) (hv' : v' ∈ V) :
    u * v * (u' * v') * (u * v)⁻¹ * (u' * v')⁻¹ =
      (u * u' * u⁻¹ * u'⁻¹) * (v * v' * v⁻¹ * v'⁻¹) := by
  let φ : U × V →* X := MonoidHom.noncommCoprod U.subtype V.subtype fun a b => hUV a a.2 b b.2
  have hφ : ∀ p : U × V, φ p = (p.1 : X) * p.2 := fun p => rfl
  have h := map_commutatorElement φ ((⟨u, hu⟩ : U), (⟨v, hv⟩ : V))
    ((⟨u', hu'⟩ : U), (⟨v', hv'⟩ : V))
  simp only [commutatorElement_def, Prod.mk_mul_mk, Prod.inv_mk, hφ, Subgroup.coe_mul,
    Subgroup.coe_inv] at h
  rw [← h]

end

section

open scoped commutatorElement
variable {Γ : Type} [Group Γ]

theorem sd_hBN {K : Subgroup Γ} (hK : K.Normal) (M : Subgroup Γ) :
    M ≤ Subgroup.normalizer (K : Set Γ) := by
  rw [Subgroup.normalizer_eq_top_iff.mpr hK]
  exact le_top

end

section

open scoped commutatorElement
variable {Ω : Type*} [Group Ω] {L : Subgroup Ω} {B : Subgroup Ω}

theorem pow_mul_eq (hBN : ∀ b ∈ B, ∀ l ∈ L, b * l * b⁻¹ ∈ L) {l b : Ω} (hl : l ∈ L)
    (hb : b ∈ B) (n : ℕ) : ∃ l' ∈ L, (l * b) ^ n = l' * b ^ n := by
  induction n with
  | zero => exact ⟨1, L.one_mem, by simp⟩
  | succ n ih =>
    obtain ⟨l', hl', he⟩ := ih
    refine ⟨l' * (b ^ n * l * (b ^ n)⁻¹), L.mul_mem hl' (hBN _ (B.pow_mem hb n) l hl), ?_⟩
    rw [pow_succ, he, pow_succ]
    group

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

theorem comm_mul_mem_of_comm_mem {Z : Subgroup G} {x a b : G} (ha : a ∈ Subgroup.normalizer (Z : Set G))
    (hxa : x * a * x⁻¹ * a⁻¹ ∈ Z) (hxb : x * b * x⁻¹ * b⁻¹ ∈ Z) :
    x * (a * b) * x⁻¹ * (a * b)⁻¹ ∈ Z := by
  have e : x * (a * b) * x⁻¹ * (a * b)⁻¹ =
      (x * a * x⁻¹ * a⁻¹) * (a * (x * b * x⁻¹ * b⁻¹) * a⁻¹) := by group
  rw [e]
  exact Z.mul_mem hxa ((Subgroup.mem_normalizer_iff.mp ha _).mp hxb)

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
theorem mul_pow_mem_of_normalizing {N L : Subgroup G} (hNL : L ≤ Subgroup.normalizer (N : Set G))
    {a b : G} (ha : a ∈ N) (hb : b ∈ L) (m : ℕ) : ∃ a' ∈ N, (a * b) ^ m = a' * b ^ m := by
  induction m with
  | zero => exact ⟨1, N.one_mem, by simp⟩
  | succ m ih =>
    obtain ⟨a', ha', h1⟩ := ih
    refine ⟨a' * (b ^ m * a * (b ^ m)⁻¹), N.mul_mem ha'
      ((Subgroup.mem_normalizer_iff.mp (hNL (L.pow_mem hb m)) a).mp ha), ?_⟩
    rw [pow_succ, h1]
    group

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G] {K : Subgroup G}

theorem mem_normalizer_conj {g : G} (hg : g ∈ Subgroup.normalizer (K : Set G)) (x : ↥K) :
    g * (x : G) * g⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.mp hg x).mp x.2

end

section

variable {A : Type} [Group A]

theorem burnsideAut_pow_mul_mem {I : Subgroup A} {φ : A}
    (hφ : φ ∈ Subgroup.normalizer (I : Set A)) {i : A} (hi : i ∈ I) (k : ℕ) :
    (i * φ) ^ k * (φ ^ k)⁻¹ ∈ I := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hφk : φ ^ k ∈ Subgroup.normalizer (I : Set A) := Subgroup.pow_mem _ hφ k
    have h1 : (i * φ) ^ (k + 1) * (φ ^ (k + 1))⁻¹ =
        ((i * φ) ^ k * (φ ^ k)⁻¹) * (φ ^ k * i * (φ ^ k)⁻¹) := by
      rw [pow_succ, pow_succ]
      group
    rw [h1]
    exact I.mul_mem ih ((Subgroup.mem_normalizer_iff.1 hφk i).1 hi)

end

section

variable {D : Type*} [Group D]

theorem mem_normalizer_of_cube {W : Subgroup D} {y : D} (hy : y * y * y = 1)
    (h : ∀ w ∈ W, y * w * y⁻¹ ∈ W) : y ∈ Subgroup.normalizer (W : Set D) := by
  rw [Subgroup.mem_normalizer_iff]
  intro w
  refine ⟨h w, fun hw => ?_⟩
  have h2 := h _ hw
  have h3 := h _ h2
  have e : y * (y * (y * w * y⁻¹) * y⁻¹) * y⁻¹ = w := by
    calc y * (y * (y * w * y⁻¹) * y⁻¹) * y⁻¹ = (y * y * y) * w * (y * y * y)⁻¹ := by group
      _ = w := by rw [hy]; group
  rwa [e] at h3

end

section

variable {D : Type} [Group D]

end

section

variable {E : Type} [Group E]

theorem ne_one_of_not_mem {R : Subgroup E} {fb : E} (hR : fb ∉ R) : fb ≠ 1 := by
  rintro rfl
  exact hR R.one_mem

end

section

variable {G : Type u} [Group G] {A : Subgroup G}

theorem commute_of_mem_comm {A : Subgroup G} (hA : IsMulCommutative A) {g a : G} (hg : g ∈ A)
    (ha : a ∈ A) : Commute g a :=
  congrArg Subtype.val (hA.is_comm.comm (⟨g, hg⟩ : A) ⟨a, ha⟩)

end

section

variable {G : Type*} [Group G]

set_option maxRecDepth 400000 in
theorem cls_comm_of {D : Subgroup G} (h : IsMulCommutative D) :
    ∀ x ∈ D, ∀ y ∈ D, x * y = y * x :=
  fun x hx y hy => congrArg Subtype.val (h.is_comm.comm (⟨x, hx⟩ : D) ⟨y, hy⟩)

theorem comm_mul_mem {V₁ : Subgroup G} {b v p : G} (hvN : v ∈ Subgroup.normalizer (V₁ : Set G))
    (h1 : b * v * b⁻¹ * v⁻¹ ∈ V₁) (h2 : b * p * b⁻¹ * p⁻¹ ∈ V₁) :
    b * (v * p) * b⁻¹ * (v * p)⁻¹ ∈ V₁ := by
  have h3 : v * (b * p * b⁻¹ * p⁻¹) * v⁻¹ ∈ V₁ := (Subgroup.mem_normalizer_iff.mp hvN _).mp h2
  have e : b * (v * p) * b⁻¹ * (v * p)⁻¹ =
      (b * v * b⁻¹ * v⁻¹) * (v * (b * p * b⁻¹ * p⁻¹) * v⁻¹) := by group
  rw [e]
  exact V₁.mul_mem h1 h3

theorem commute_of_mul_self {H : Subgroup G} (hsq : ∀ a ∈ H, a * a = 1) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) : Commute a b := by
  have hab : a * b = (a * b)⁻¹ := (inv_eq_of_mul_eq_one_right (hsq _ (H.mul_mem ha hb))).symm
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (hsq _ hb),
    inv_eq_of_mul_eq_one_right (hsq _ ha)] at hab
  exact hab

theorem isCyclic_of_le_of_isCyclic {H K : Subgroup G} (h : H ≤ K) (hK : IsCyclic K) :
    IsCyclic H :=
  (Subgroup.subgroupOfEquivOfLe h).isCyclic.mp inferInstance

theorem normal_of_commutator_mem {I : Subgroup G} (hcomm : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ I) :
    I.Normal :=
  ⟨fun i hi g => by simpa using I.mul_mem (hcomm g i) hi⟩

end

section

variable {G : Type} [Group G]

theorem commute_of_inverts_all {A : Subgroup G} {z : G} (h : ∀ x ∈ A, z * x * z⁻¹ = x⁻¹)
    {a b : G} (ha : a ∈ A) (hb : b ∈ A) : a * b = b * a := by
  have hab := h _ (A.mul_mem ha hb)
  have e : z * (a * b) * z⁻¹ = (z * a * z⁻¹) * (z * b * z⁻¹) := by group
  rw [e, h a ha, h b hb, mul_inv_rev] at hab
  have := congrArg (fun w => w⁻¹) hab
  simpa using this.symm

theorem conj_inv_mem_of_mem_normalizer {L : Subgroup G} {t l : G} (ht : t ∈ Subgroup.normalizer (L : Set G))
    (hl : l ∈ L) : t⁻¹ * l * t ∈ L := by
  have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ ht) l).mp hl
  simpa using this

theorem conj_pow_eq_of_forall {L : Subgroup G} {a l : G} (hl : l ∈ L)
    (hal : ∀ x ∈ L, a * x * a⁻¹ = l * x * l⁻¹) :
    ∀ (n : ℕ), ∀ x ∈ L, a ^ n * x * (a ^ n)⁻¹ = l ^ n * x * (l ^ n)⁻¹
  | 0, x, _ => by simp
  | n + 1, x, hx => by
    have hlx : l * x * l⁻¹ ∈ L := L.mul_mem (L.mul_mem hl hx) (L.inv_mem hl)
    calc a ^ (n + 1) * x * (a ^ (n + 1))⁻¹ = a ^ n * (a * x * a⁻¹) * (a ^ n)⁻¹ := by
          rw [pow_succ]; group
      _ = a ^ n * (l * x * l⁻¹) * (a ^ n)⁻¹ := by rw [hal x hx]
      _ = l ^ n * (l * x * l⁻¹) * (l ^ n)⁻¹ := conj_pow_eq_of_forall hl hal n _ hlx
      _ = l ^ (n + 1) * x * (l ^ (n + 1))⁻¹ := by rw [pow_succ]; group

theorem le_normalizer_of_le_of_comm {U W : Subgroup G} (hWU : W ≤ U)
    (hU : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a) : U ≤ Subgroup.normalizer (W : Set G) := fun a ha =>
  Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun x hx =>
    (hU a ha x (hWU hx)).symm)

end

section

variable {G : Type} [Group G] [Finite G]

theorem K3B_conj_mul {G : Type} [Group G] {T : Subgroup G} {g k : G}
    (h1 : ∀ t ∈ T, g * t * g⁻¹ ∈ T) (h2 : ∀ t ∈ T, k * t * k⁻¹ ∈ T) :
    ∀ t ∈ T, (g * k) * t * (g * k)⁻¹ ∈ T := by
  intro t ht
  have := h1 _ (h2 t ht)
  simpa [mul_assoc] using this

omit [Finite G] in
theorem abelian_of_inverts {Q : Subgroup G} {J : G} (hJQ : ∀ q ∈ Q, J * q * J⁻¹ = q⁻¹) :
    ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a := by
  intro a ha b hb
  have h1 := hJQ _ (Q.mul_mem ha hb)
  have h2 : J * (a * b) * J⁻¹ = (J * a * J⁻¹) * (J * b * J⁻¹) := by group
  rw [h2, hJQ a ha, hJQ b hb] at h1
  have h3 : (b * a)⁻¹ = (a * b)⁻¹ := by rw [mul_inv_rev, h1]
  exact (inv_injective h3).symm

omit [Finite G] in
theorem comm_hc {R₁ R₂ : Subgroup G} (hc : ∀ a ∈ R₁, ∀ c ∈ R₂, a * c = c * a)
    {a a' b b' : G} (ha : a ∈ R₁) (ha' : a' ∈ R₁) (hb : b ∈ R₂) (hb' : b' ∈ R₂) :
    a * b * (a' * b') * (a * b)⁻¹ * (a' * b')⁻¹ =
      (a * a' * a⁻¹ * a'⁻¹) * (b * b' * b⁻¹ * b'⁻¹) := by
  have hcomm : ∀ (m : R₁) (n : R₂), Commute (R₁.subtype m) (R₂.subtype n) :=
    fun m n => hc m m.2 n n.2
  let φ := MonoidHom.noncommCoprod R₁.subtype R₂.subtype hcomm
  have h := congrArg φ (show ((⟨a, ha⟩ : R₁), (⟨b, hb⟩ : R₂)) * (⟨a', ha'⟩, ⟨b', hb'⟩) *
      ((⟨a, ha⟩ : R₁), (⟨b, hb⟩ : R₂))⁻¹ * ((⟨a', ha'⟩ : R₁), (⟨b', hb'⟩ : R₂))⁻¹ =
      ((⟨a * a' * a⁻¹ * a'⁻¹, R₁.mul_mem (R₁.mul_mem (R₁.mul_mem ha ha') (R₁.inv_mem ha))
        (R₁.inv_mem ha')⟩ : R₁),
       (⟨b * b' * b⁻¹ * b'⁻¹, R₂.mul_mem (R₂.mul_mem (R₂.mul_mem hb hb') (R₂.inv_mem hb))
        (R₂.inv_mem hb')⟩ : R₂)) from Prod.ext rfl rfl)
  simpa only [φ, MonoidHom.noncommCoprod_apply, map_mul, map_inv, Subgroup.coe_subtype] using h

omit [Finite G] in
theorem forall_conj_pow_eq {W : Subgroup G} {n c : G} (hc : c ∈ Subgroup.normalizer (W : Set G))
    (h : ∀ w ∈ W, n * w * n⁻¹ = c * w * c⁻¹) :
    ∀ k : ℕ, ∀ w ∈ W, n ^ k * w * (n ^ k)⁻¹ = c ^ k * w * (c ^ k)⁻¹ := by
  intro k
  induction k with
  | zero => intro w _; simp
  | succ k ih =>
    intro w hw
    have hcw : c * w * c⁻¹ ∈ W := (Subgroup.mem_normalizer_iff.mp hc w).mp hw
    calc n ^ (k + 1) * w * (n ^ (k + 1))⁻¹ = n ^ k * (n * w * n⁻¹) * (n ^ k)⁻¹ := by group
      _ = n ^ k * (c * w * c⁻¹) * (n ^ k)⁻¹ := by rw [h w hw]
      _ = c ^ k * (c * w * c⁻¹) * (c ^ k)⁻¹ := ih _ hcw
      _ = c ^ (k + 1) * w * (c ^ (k + 1))⁻¹ := by group

omit [Finite G] in
theorem inv_mem_normalizer' {D : Subgroup G} {s : G} (hs : s ∈ Subgroup.normalizer (D : Set G)) :
    s⁻¹ ∈ Subgroup.normalizer (D : Set G) :=
  Subgroup.inv_mem _ hs

omit [Finite G] in
theorem normalizer_normalizer_fwd {T : Subgroup G} {g y : G}
    (hg : g ∈ Subgroup.normalizer (T : Set G)) (hy : y ∈ Subgroup.normalizer (T : Set G)) :
    g * y * g⁻¹ ∈ Subgroup.normalizer (T : Set G) := by
  have hg1 : ∀ x : G, x ∈ T ↔ g * x * g⁻¹ ∈ T := fun x => Subgroup.mem_normalizer_iff.1 hg x
  have hy1 : ∀ x : G, x ∈ T ↔ y * x * y⁻¹ ∈ T := fun x => Subgroup.mem_normalizer_iff.1 hy x
  rw [Subgroup.mem_normalizer_iff]
  intro t
  have e1 : (g * y * g⁻¹) * t * (g * y * g⁻¹)⁻¹ = g * (y * (g⁻¹ * t * g) * y⁻¹) * g⁻¹ := by
    group
  have e3 : g * (g⁻¹ * t * g) * g⁻¹ = t := by group
  rw [e1, ← hg1, ← hy1, hg1 (g⁻¹ * t * g), e3]

omit [Finite G] in
theorem pow_conj_mul_inv_mem {K N : Subgroup G} {b : G}
    (hbK : b ∈ Subgroup.normalizer (K : Set G)) (h : ∀ k ∈ K, b * k * b⁻¹ * k⁻¹ ∈ N) :
    ∀ n : ℕ, ∀ k ∈ K, b ^ n * k * (b ^ n)⁻¹ * k⁻¹ ∈ N := by
  intro n
  induction n with
  | zero => intro k _; simp
  | succ n ih =>
    intro k hk
    have hk' : b ^ n * k * (b ^ n)⁻¹ ∈ K := by
      have hpow : b ^ n ∈ Subgroup.normalizer (K : Set G) := pow_mem hbK n
      exact (Subgroup.mem_normalizer_iff.mp hpow k).mp hk
    have h1 := h _ hk'
    have e : b ^ (n + 1) * k * (b ^ (n + 1))⁻¹ * k⁻¹ =
        (b * (b ^ n * k * (b ^ n)⁻¹) * b⁻¹ * (b ^ n * k * (b ^ n)⁻¹)⁻¹) *
          (b ^ n * k * (b ^ n)⁻¹ * k⁻¹) := by
      rw [pow_succ']
      group
    rw [e]
    exact N.mul_mem h1 (ih k hk)

omit [Finite G] in
theorem zpow_mem_eq_one {V : Subgroup G} {a : G} (ha3 : a ^ 3 = 1) (haV : a ∉ V) {i : ℤ}
    (h : a ^ i ∈ V) : a ^ i = 1 := by
  have hk : a ^ i = a ^ (i % 3) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv i 3, zpow_add, zpow_mul]
    rw [show ((3 : ℤ)) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast, ha3, one_zpow, mul_one]
  rw [hk] at h ⊢
  obtain h0 | h1 | h2 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  · rw [h0, zpow_zero]
  · rw [h1, zpow_one] at h
    exact absurd h haV
  · rw [h2] at h
    refine absurd ?_ haV
    have e : a = (a ^ (2 : ℤ)) ^ (2 : ℤ) * (a ^ 3)⁻¹ := by group
    rw [e, ha3, inv_one, mul_one]
    exact V.zpow_mem h 2

end

section

variable {K : Type*} [Group K]

theorem commute_of_sq_eq_one_of_mem {V : Subgroup K} (hV2 : ∀ v ∈ V, v ^ 2 = 1) {v w : K}
    (hv : v ∈ V) (hw : w ∈ V) : Commute v w := by
  have key : ∀ x ∈ V, x⁻¹ = x := fun x hx =>
    inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hV2 x hx)
  change v * w = w * v
  rw [← key _ (V.mul_mem hv hw), mul_inv_rev, key v hv, key w hw]

end

section

variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
theorem pow_mul_inv_pow_mem {J : Subgroup Q} {y s : Q} (hy : y ∈ Subgroup.normalizer (J : Set Q))
    (hs : s ∈ J) (m : ℕ) : (s * y) ^ m * (y ^ m)⁻¹ ∈ J := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hym : y ^ m ∈ Subgroup.normalizer (J : Set Q) := Subgroup.pow_mem _ hy m
    have e : (s * y) ^ (m + 1) * (y ^ (m + 1))⁻¹ =
        ((s * y) ^ m * (y ^ m)⁻¹) * (y ^ m * s * (y ^ m)⁻¹) := by
      rw [pow_succ, pow_succ]
      group
    rw [e]
    exact J.mul_mem ih ((Subgroup.mem_normalizer_iff.mp hym s).mp hs)

end

section

variable {Q : Type} [Group Q] {M : Subgroup Q}

theorem a_mem_norm_of_mem {m : Q} (hm : m ∈ M) : m ∈ Subgroup.normalizer (M : Set Q) :=
  Subgroup.le_normalizer hm

end

section

variable {X : Type*} [Group X]

theorem i116t_pow {L : Subgroup X} {a b : X}
    (hbN : b ∈ Subgroup.normalizer (L : Set X))
    (hab : ∀ l ∈ L, a * l * a⁻¹ = b * l * b⁻¹) (n : ℕ) :
    ∀ l ∈ L, a ^ n * l * (a ^ n)⁻¹ = b ^ n * l * (b ^ n)⁻¹ := by
  induction n with
  | zero => intro l _; simp
  | succ n ih =>
    intro l hl
    have h1 : b ^ n * l * (b ^ n)⁻¹ ∈ L :=
      (Subgroup.mem_normalizer_iff.1 (Subgroup.pow_mem _ hbN n) l).1 hl
    calc a ^ (n + 1) * l * (a ^ (n + 1))⁻¹
        = a * (a ^ n * l * (a ^ n)⁻¹) * a⁻¹ := by rw [pow_succ']; group
      _ = a * (b ^ n * l * (b ^ n)⁻¹) * a⁻¹ := by rw [ih l hl]
      _ = b * (b ^ n * l * (b ^ n)⁻¹) * b⁻¹ := hab _ h1
      _ = b ^ (n + 1) * l * (b ^ (n + 1))⁻¹ := by rw [pow_succ']; group

end

section

variable {X : Type} [Group X]

theorem mem_normalizer_of_mul_self {g : X} {P : Subgroup X} (hg : g * g = 1)
    (hgP : ∀ r ∈ P, g * r * g⁻¹ ∈ P) : g ∈ Subgroup.normalizer (P : Set X) := by
  have hinv : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg
  refine Subgroup.mem_normalizer_iff.2 fun r => ⟨hgP r, fun h => ?_⟩
  have h' := hgP _ h
  rwa [hinv, show g * (g * r * g) * g = g * g * r * (g * g) by group, hg, one_mul,
    mul_one] at h'

end

section

variable {Γ : Type} [Group Γ]

theorem le_or_le_of_forall {Y V0 V1 : Subgroup Γ} (h : ∀ g ∈ Y, g ∈ V0 ∨ g ∈ V1) :
    Y ≤ V0 ∨ Y ≤ V1 := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨a, haY, haV0⟩ := not_le_iff_exists_mem_notMem.mp hn.1
  obtain ⟨b, hbY, hbV1⟩ := not_le_iff_exists_mem_notMem.mp hn.2
  have haV1 : a ∈ V1 := (h a haY).resolve_left haV0
  have hbV0 : b ∈ V0 := (h b hbY).resolve_right hbV1
  rcases h (a * b) (Y.mul_mem haY hbY) with h0 | h1
  · exact haV0 (by simpa using V0.mul_mem h0 (V0.inv_mem hbV0))
  · exact hbV1 (by simpa using V1.mul_mem (V1.inv_mem haV1) h1)

end

section

universe v

theorem co1PC_mem_normalizer {X : Type*} [Group X] {Q : Subgroup X} {x : X}
    (hx : x ^ 5 = 1) (hxQ : ∀ q ∈ Q, x * q * x⁻¹ ∈ Q) :
    x ∈ Subgroup.normalizer (Q : Set X) := by
  have hx4 : x ^ 4 = x⁻¹ := by
    have h : x ^ 4 * x = 1 := by rw [← pow_succ, hx]
    exact eq_inv_of_mul_eq_one_left h
  have hxQinv : ∀ q ∈ Q, x⁻¹ * q * x ∈ Q := by
    intro q hq
    have hxpow : ∀ k : ℕ, x ^ k * q * (x ^ k)⁻¹ ∈ Q := by
      intro k
      induction k with
      | zero => simpa using hq
      | succ k ih =>
          have hstep : x ^ (k + 1) * q * (x ^ (k + 1))⁻¹ =
              x * (x ^ k * q * (x ^ k)⁻¹) * x⁻¹ := by
            rw [pow_succ]
            group
          rw [hstep]
          exact hxQ _ ih
    have h4 : x ^ 4 * q * (x ^ 4)⁻¹ ∈ Q := hxpow 4
    have h4' : (x ^ 4)⁻¹ = x := by rw [hx4, inv_inv]
    rw [h4', hx4] at h4
    exact h4
  rw [Subgroup.mem_normalizer_iff]
  intro q
  exact ⟨fun hq => hxQ q hq, fun hq => by
    have h := hxQinv (x * q * x⁻¹) hq
    have hq' : x⁻¹ * (x * q * x⁻¹) * x = q := by group
    rwa [hq'] at h⟩

theorem commute_subtype_coe_iff {M : Type*} [Group M] {H : Subgroup M} {a b : H} :
    Commute (a : M) b ↔ Commute a b :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

open Subgroup in
theorem conj_iff_aux' {X : Type*} [Group X] {T : Subgroup X} {c y b : X}
    (hd : c⁻¹ * y * b ∈ normalizer (T : Set X)) (t : X) :
    (y * b)⁻¹ * t * (y * b) ∈ T ↔ c⁻¹ * t * c ∈ T := by
  rw [mem_normalizer_iff''.mp hd (c⁻¹ * t * c)]
  have e : (c⁻¹ * y * b)⁻¹ * (c⁻¹ * t * c) * (c⁻¹ * y * b) = (y * b)⁻¹ * t * (y * b) := by group
  rw [e]

theorem conj_mem_iff_u4 {G : Type*} [Group G] {S : Subgroup G} {d : G} (hd : d ∈ S)
    (x : G) : d * x * d⁻¹ ∈ S ↔ x ∈ S := by
  rw [Subgroup.mul_mem_cancel_right S (S.inv_mem hd), Subgroup.mul_mem_cancel_left S hd]

open Subgroup in
theorem conj_normalizes_aux' {X : Type*} [Group X] {T : Subgroup X} {y b r : X}
    (hbN : b ∈ normalizer (T : Set X))
    (hr : ∀ t ∈ T, (y * b)⁻¹ * (r * (y * b * t * (y * b)⁻¹) * r⁻¹) * (y * b) ∈ T) :
    ∀ t ∈ T, y⁻¹ * r * y * t * (y⁻¹ * r * y)⁻¹ ∈ T := by
  intro t ht
  have h1 := hr _ ((mem_normalizer_iff''.mp hbN t).mp ht)
  refine (mem_normalizer_iff''.mp hbN _).mpr ?_
  have e : b⁻¹ * (y⁻¹ * r * y * t * (y⁻¹ * r * y)⁻¹) * b =
      (y * b)⁻¹ * (r * (y * b * (b⁻¹ * t * b) * (y * b)⁻¹) * r⁻¹) * (y * b) := by group
  rw [e]
  exact h1

theorem conj_pow_mul_eq {Y : Type*} [Group Y] {U : Subgroup Y}
    (hU : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a) {g v : Y}
    (hg : g ∈ Subgroup.normalizer (U : Set Y)) (hv : v ∈ U) (k : ℕ) :
    ∀ y ∈ U, (v * g) ^ k * y * ((v * g) ^ k)⁻¹ = g ^ k * y * (g ^ k)⁻¹ := by
  induction k with
  | zero => intro y _; simp
  | succ k ih =>
    intro y hy
    have h1 : g ^ k * y * (g ^ k)⁻¹ ∈ U :=
      (Subgroup.mem_normalizer_iff.mp (Subgroup.pow_mem _ hg k) y).mp hy
    have h2 : g * (g ^ k * y * (g ^ k)⁻¹) * g⁻¹ ∈ U :=
      (Subgroup.mem_normalizer_iff.mp hg _).mp h1
    calc (v * g) ^ (k + 1) * y * ((v * g) ^ (k + 1))⁻¹
        = v * (g * ((v * g) ^ k * y * ((v * g) ^ k)⁻¹) * g⁻¹) * v⁻¹ := by
          rw [pow_succ', mul_inv_rev, mul_inv_rev]; simp only [mul_assoc]
      _ = v * (g * (g ^ k * y * (g ^ k)⁻¹) * g⁻¹) * v⁻¹ := by rw [ih y hy]
      _ = g * (g ^ k * y * (g ^ k)⁻¹) * g⁻¹ := by
          rw [hU v hv _ h2, mul_assoc, mul_inv_cancel, mul_one]
      _ = g ^ (k + 1) * y * (g ^ (k + 1))⁻¹ := by
          rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]

theorem cyclic_le_unique_partition_family
    {G : Type*} [Group G]
    (Family : Subgroup G → Prop)
    (hpartition : ∀ x : G, x ≠ 1 →
      ∃! T : Subgroup G, x ∈ T ∧ Family T)
    {x : G} (hx : x ≠ 1)
    {T V : Subgroup G}
    (hxT : x ∈ T) (hTfamily : Family T)
    (hxV : x ∈ V) (hVcyclic : IsCyclic V) :
    V ≤ T := by
  let : IsCyclic V := hVcyclic
  rcases IsCyclic.exists_zpow_surjective (G := V) with ⟨v, hv⟩
  have hvne : (v : G) ≠ 1 := by
    intro hvone
    obtain ⟨n, hn⟩ := hv ⟨x, hxV⟩
    have hnval : (v : G) ^ n = x := congrArg Subtype.val hn
    simp [hvone] at hnval
    exact hx hnval.symm
  obtain ⟨Tv, hvTv, _hTvUnique⟩ := hpartition (v : G) hvne
  have hxTv : x ∈ Tv := by
    obtain ⟨n, hn⟩ := hv ⟨x, hxV⟩
    have hnval : (v : G) ^ n = x := congrArg Subtype.val hn
    have hvpow : (v : G) ^ n ∈ Tv := Tv.zpow_mem hvTv.1 n
    rwa [hnval] at hvpow
  have hTvT : Tv = T :=
    (hpartition x hx).unique ⟨hxTv, hvTv.2⟩ ⟨hxT, hTfamily⟩
  intro y hyV
  obtain ⟨n, hn⟩ := hv ⟨y, hyV⟩
  have hnval : (v : G) ^ n = y := congrArg Subtype.val hn
  have hypow : (v : G) ^ n ∈ Tv := Tv.zpow_mem hvTv.1 n
  rw [hTvT, hnval] at hypow
  exact hypow

lemma excPayS_conj_pow_eq {G : Type} [Group G] {X : Subgroup G} {b x : G}
    (hxX : x ∈ X) (hx : ∀ y ∈ X, x * y * x⁻¹ = b * y * b⁻¹) (n : ℕ) :
    ∀ y ∈ X, x ^ n * y * (x ^ n)⁻¹ = b ^ n * y * (b ^ n)⁻¹ := by
  induction n with
  | zero => intro y _; simp
  | succ n ih =>
    intro y hy
    have hby : b ^ n * y * (b ^ n)⁻¹ ∈ X := by
      rw [← ih y hy]
      exact X.mul_mem (X.mul_mem (X.pow_mem hxX n) hy) (X.inv_mem (X.pow_mem hxX n))
    calc x ^ (n + 1) * y * (x ^ (n + 1))⁻¹
        = x * (x ^ n * y * (x ^ n)⁻¹) * x⁻¹ := by rw [pow_succ', mul_inv_rev]; group
      _ = x * (b ^ n * y * (b ^ n)⁻¹) * x⁻¹ := by rw [ih y hy]
      _ = b * (b ^ n * y * (b ^ n)⁻¹) * b⁻¹ := hx _ hby
      _ = b ^ (n + 1) * y * (b ^ (n + 1))⁻¹ := by rw [pow_succ', mul_inv_rev]; group

theorem exists_mem_mul_ne_of_not_isMulCommutative {G : Type*} [Group G]
    {D : Subgroup G} (hDab : ¬ IsMulCommutative D) :
    ∃ x ∈ D, ∃ x' ∈ D, x * x' ≠ x' * x := by
  by_contra h
  apply hDab
  refine isMulCommutative_iff.mpr ?_
  intro a b
  apply Subtype.ext
  by_contra hne
  exact h ⟨a, a.2, b, b.2, hne⟩

theorem exists_mul_mul_of_two_cells {G : Type*} [Group G] (B U : Subgroup G) (c₀ : G)
    (hcell : ∀ g : G, g ∈ B ∨ ∃ b ∈ B, ∃ u ∈ U, g = b * c₀ * u) {a₁ a₂ : G} (h₁ : a₁ ∉ B)
    (h₂ : a₂ ∉ B) : ∃ b ∈ B, ∃ u ∈ U, a₂ = b * a₁ * u := by
  obtain ⟨b₁, hb₁, u₁, hu₁, rfl⟩ := (hcell a₁).resolve_left h₁
  obtain ⟨b₂, hb₂, u₂, hu₂, rfl⟩ := (hcell a₂).resolve_left h₂
  refine ⟨b₂ * b₁⁻¹, B.mul_mem hb₂ (B.inv_mem hb₁), u₁⁻¹ * u₂,
    U.mul_mem (U.inv_mem hu₁) hu₂, ?_⟩
  simp [mul_assoc]

theorem exists_not_mem_of_not_le {G : Type} [Group G] {A B : Subgroup G} (h : ¬ A ≤ B) :
    ∃ z ∈ A, z ∉ B := by
  by_contra hc
  push Not at hc
  exact h (fun z hz => hc z hz)

open Subgroup in
theorem exists_zpow_of_mem_normalizer {G : Type*} [Group G] {P : Subgroup G} (hcyc : IsCyclic P)
    {n : G} (hn : n ∈ normalizer (P : Set G)) : ∃ k : ℤ, ∀ g ∈ P, n * g * n⁻¹ = g ^ k := by
  let σ : P →* P :=
    { toFun := fun g => ⟨n * g * n⁻¹, (mem_normalizer_iff.mp hn g).mp g.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_assoc] }
  obtain ⟨k, hk⟩ := MonoidHom.map_cyclic σ
  refine ⟨k, fun g hg => ?_⟩
  have := congrArg Subtype.val (hk ⟨g, hg⟩)
  simpa [σ] using this

theorem isMulCommutative_of_sq {M : Type} [Group M] {N : Subgroup M} (hNsq : ∀ n ∈ N, n * n = 1) :
    IsMulCommutative ↥N := by
  refine isMulCommutative_iff.mpr fun a b => ?_
  have h1 := hNsq _ (N.mul_mem a.2 b.2)
  have ha : (a : M)⁻¹ = a := inv_eq_of_mul_eq_one_right (hNsq _ a.2)
  have hb : (b : M)⁻¹ = b := inv_eq_of_mul_eq_one_right (hNsq _ b.2)
  have hab : ((a : M) * b)⁻¹ = (a : M) * b := inv_eq_of_mul_eq_one_right h1
  rw [mul_inv_rev, ha, hb] at hab
  exact Subtype.ext hab.symm

open scoped commutatorElement in
open Subgroup in
theorem l55_le_normalizer_of_normal {G : Type*} [Group G] (N P : Subgroup G) [N.Normal] :
    P ≤ normalizer (N : Set G) := by
  rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]
  exact le_top

open Subgroup in
theorem linodd_conj_mem {G : Type*} [Group G] {j : G} {S : Subgroup G}
    (hj : j ∈ normalizer (S : Set G)) {s : G} (hs : s ∈ S) : j * s * j⁻¹ ∈ S :=
  (mem_normalizer_iff.1 hj s).1 hs

lemma list_prod_pointwise_mul {M : Type*} [Group M] {α : Type} {L : List α}
    {f g : α → M} {s : Subgroup M} (hs : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x)
    (hf : ∀ a ∈ L, f a ∈ s) (hg : ∀ a ∈ L, g a ∈ s) :
    (L.map fun a => f a * g a).prod = (L.map f).prod * (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, ih (fun (b : α) hb => hf b (List.mem_cons_of_mem a hb))
        (fun (b : α) hb => hg b (List.mem_cons_of_mem a hb))]
    have hfL : (L.map f).prod ∈ s :=
      Subgroup.list_prod_mem _ fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact hf b (List.mem_cons_of_mem a hb)
    have hga : g a ∈ s := hg a (by simp)
    calc (f a * g a) * ((L.map f).prod * (L.map g).prod)
        = f a * (g a * (L.map f).prod) * (L.map g).prod := by group
      _ = f a * ((L.map f).prod * g a) * (L.map g).prod := by
            rw [hs (g a) hga ((L.map f).prod) hfL]
      _ = (f a * (L.map f).prod) * (g a * (L.map g).prod) := by group

theorem mem_normalizer_iff_of_conj {G : Type} [Group G] {Q U : Subgroup G} {g : G}
    (hg : ∀ x : G, x ∈ Q ↔ g⁻¹ * x * g ∈ U) (d : G) :
    d ∈ Subgroup.normalizer (Q : Set G) ↔ g⁻¹ * d * g ∈ Subgroup.normalizer (U : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h y
    have h1 := h (g * y * g⁻¹)
    simp only [hg] at h1
    have e1 : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    have e2 : g⁻¹ * (d * (g * y * g⁻¹) * d⁻¹) * g = (g⁻¹ * d * g) * y * (g⁻¹ * d * g)⁻¹ := by
      group
    rwa [e1, e2] at h1
  · intro h x
    simp only [hg]
    have h1 := h (g⁻¹ * x * g)
    have e2 : g⁻¹ * (d * x * d⁻¹) * g =
        (g⁻¹ * d * g) * (g⁻¹ * x * g) * (g⁻¹ * d * g)⁻¹ := by group
    rwa [e2]

lemma mem_subgroup_iff_conj_mem
    {G : Type*} [Group G] (H : Subgroup G) [hH : H.Normal]
    (x g : G) :
    x * g * x⁻¹ ∈ H ↔ g ∈ H := by
  constructor
  · intro hx
    have hx' : x⁻¹ * (x * g * x⁻¹) * x ∈ H := by
      simpa [mul_assoc] using hH.conj_mem (x * g * x⁻¹) hx x⁻¹
    simpa [mul_assoc] using hx'
  · intro hg
    simpa using hH.conj_mem g hg x

theorem ndc_C_exists_zpow_of_mem_normalizer {H : Type*} [Group H] {C : Subgroup H}
    [IsCyclic C] {k : H} (hk : k ∈ Subgroup.normalizer (C : Set H)) :
    ∃ m : ℤ, ∀ c ∈ C, k * c * k⁻¹ = c ^ m := by
  obtain ⟨m, hm⟩ := MonoidHom.map_cyclic (C.normalizerMonoidHom ⟨k, hk⟩).toMonoidHom
  exact ⟨m, fun c hc => by simpa using congrArg Subtype.val (hm ⟨c, hc⟩)⟩

theorem normalizer_le_normalizer_normalizer {G : Type*} [Group G] (R : Subgroup G) :
    Subgroup.normalizer (R : Set G) ≤
      Subgroup.normalizer ((Subgroup.normalizer (R : Set G) : Subgroup G) : Set G) := by
  intro y hy
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact (Subgroup.normalizer (R : Set G)).mul_mem
      ((Subgroup.normalizer (R : Set G)).mul_mem hy hx)
      ((Subgroup.normalizer (R : Set G)).inv_mem hy)
  · intro hx
    have : y⁻¹ * (y * x * y⁻¹) * y ∈ Subgroup.normalizer (R : Set G) :=
      (Subgroup.normalizer (R : Set G)).mul_mem
        ((Subgroup.normalizer (R : Set G)).mul_mem
          ((Subgroup.normalizer (R : Set G)).inv_mem hy) hx) hy
    convert this using 1; group

theorem not_isMulCommutative_of_mem_mul_ne {G : Type*} [Group G]
    {D : Subgroup G} (hna : ∃ x ∈ D, ∃ x' ∈ D, x * x' ≠ x' * x) :
    ¬ IsMulCommutative D := by
  intro hab
  obtain ⟨x, hx, x', hx', hne⟩ := hna
  exact hne (congrArg Subtype.val (hab.is_comm.comm ⟨x, hx⟩ ⟨x', hx'⟩))

theorem ordP_le_normalizer {X : Type} [Group X] (L D : Subgroup X) [L.Normal] :
    D ≤ Subgroup.normalizer (L : Set X) := by
  rw [Subgroup.normalizer_eq_top]
  exact le_top

theorem p65r3_exists_hom_extension {Γ Λ Q : Type*} [Group Γ] [Group Λ] [Group Q]
    (D : Subgroup Γ) [D.Normal] (ι : Λ →* Γ) (ψ : Λ →* Q)
    (hdec : ∀ m : Γ, ∃ d ∈ D, ∃ n : Λ, m = d * ι n) (hψ : ∀ u : Λ, ι u ∈ D → ψ u = 1) :
    ∃ φ : Γ →* Q, ∀ n : Λ, φ (ι n) = ψ n := by
  let q : Λ →* Γ ⧸ D := (QuotientGroup.mk' D).comp ι
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨d, hd, n, rfl⟩ := hdec m
    refine ⟨n, ?_⟩
    have h1 : ((d : Γ) : Γ ⧸ D) = 1 := (QuotientGroup.eq_one_iff d).2 hd
    simp [q, QuotientGroup.mk_mul, h1]
  have hker : q.ker ≤ ψ.ker := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    exact hψ u ((QuotientGroup.eq_one_iff _).1 hu)
  refine ⟨(q.liftOfSurjective hq ⟨ψ, hker⟩).comp (QuotientGroup.mk' D), fun n => ?_⟩
  exact q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hq) ⟨ψ, hker⟩ n

lemma r891_R_normal_in_F {X : Type} [Group X] {C R : Subgroup X}
    (hRC : R ≤ C) (hc : ∀ a ∈ C, ∀ b ∈ C, a * b * a⁻¹ * b⁻¹ ∈ R) :
    ∀ c ∈ C, ∀ r ∈ R, c * r * c⁻¹ ∈ R := by
  intro c hcC r hr
  have h := hc c hcC r (hRC hr)
  have heq : c * r * c⁻¹ = (c * r * c⁻¹ * r⁻¹) * r := by group
  rw [heq]
  exact R.mul_mem h hr

lemma s16c11_v1_inv_mul_mem_iff {A : Type*} [CommGroup A] {K : Subgroup A} {a b : A} :
    a⁻¹ * b ∈ K ↔ a * b⁻¹ ∈ K := by
  have h : a * b⁻¹ = (a⁻¹ * b)⁻¹ := by
    rw [mul_inv_rev]
    simp only [inv_inv]
    exact mul_comm a b⁻¹
  rw [h]
  exact K.inv_mem_iff.symm

theorem section13_le_normalizer_inf
    {G : Type*} [Group G] {A H K : Subgroup G}
    (hAH : A ≤ Subgroup.normalizer (H : Set G))
    (hAK : A ≤ Subgroup.normalizer (K : Set G)) :
    A ≤ Subgroup.normalizer (H ⊓ K : Set G) := by
  intro a ha
  exact Subgroup.inf_normalizer_le_normalizer_inf ⟨hAH ha, hAK ha⟩

theorem theorem_8_16_le_normalizer_union
    {G : Type u} [Group G] {M : Subgroup G} {X Y : Set G}
    (hX : M ≤ Subgroup.normalizer X)
    (hY : M ≤ Subgroup.normalizer Y) :
    M ≤ Subgroup.normalizer (X ∪ Y) := by
  intro m hmM
  change ∀ z : G, z ∈ X ∪ Y ↔ m * z * m⁻¹ ∈ X ∪ Y
  intro z
  constructor
  · intro hz
    rcases hz with hzX | hzY
    · exact Or.inl ((hX hmM z).1 hzX)
    · exact Or.inr ((hY hmM z).1 hzY)
  · intro hz
    rcases hz with hzX | hzY
    · exact Or.inl ((hX hmM z).2 hzX)
    · exact Or.inr ((hY hmM z).2 hzY)

theorem tr_le_normalizer_of_commute {G : Type} [Group G] {H K : Subgroup G}
    (h : ∀ k ∈ K, ∀ x ∈ H, x * k = k * x) : K ≤ Subgroup.normalizer (H : Set G) := by
  intro k hk
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [← h k hk x hx, mul_inv_cancel_right]
    exact hx
  · intro hx
    have h1 := h k hk _ hx
    have h2 : x = k * x * k⁻¹ := by
      have e : k * x * k⁻¹ * k = k * x := by group
      rw [e] at h1
      exact mul_left_cancel h1
    rw [h2]
    exact hx

open scoped Pointwise in
open Subgroup in
theorem uc22s2112u_mem_normalizer_of_inv {Γ : Type*} [Group Γ] {B : Subgroup Γ} {t : Γ}
    (ht : ∀ b ∈ B, t * b * t⁻¹ = b⁻¹) : t ∈ normalizer (B : Set Γ) := by
  rw [mem_normalizer_iff]
  intro g
  constructor
  · intro hg
    rw [ht g hg]
    exact B.inv_mem hg
  · intro hg
    have h1 : t * (t * g * t⁻¹)⁻¹ * t⁻¹ = t * g * t⁻¹ := by
      rw [ht _ (B.inv_mem hg), inv_inv]
    have h2 : (t * g * t⁻¹)⁻¹ = g := mul_left_cancel (mul_right_cancel h1)
    rw [← h2]
    exact B.inv_mem hg

section

open Subgroup
variable {G : Type*} [Group G]

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem normal_iff_of_conj {T U : Subgroup G}
    (hUN : ∀ t ∈ T, ∀ u ∈ U, t * u * t⁻¹ ∈ U) {t : G} (ht : t ∈ T) (w : G) :
    t⁻¹ * w * t ∈ U ↔ w ∈ U := by
  constructor
  · intro h
    have h2 := hUN t ht (t⁻¹ * w * t) h
    simpa [mul_assoc] using h2
  · intro h
    have h2 := hUN t⁻¹ (T.inv_mem ht) w h
    simpa using h2

end

section

open Subgroup
variable {G : Type*} [Group G] {W : Subgroup G} {t : G}

theorem tcomm_mem (htW : t ∈ normalizer (W : Set G)) {w : G} (hw : w ∈ W) :
    t * w * t⁻¹ * w⁻¹ ∈ W :=
  W.mul_mem ((mem_normalizer_iff.1 htW w).1 hw) (W.inv_mem hw)

end

section

open Subgroup
variable {G : Type} [Group G]

theorem yo2_commute {A B : Subgroup G} (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    ∀ (m : A) (n : B), Commute (A.subtype m) (B.subtype n) := fun m n => h m m.2 n n.2

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma s16h_mb_conj_eq_self {K : Subgroup G} {g : G}
    (h : ∀ z ∈ K, g * z = z * g) {z : G} (hz : z ∈ K) :
    g * z * g⁻¹ = z := by
  rw [h z hz]
  group

omit [Finite G] in
theorem y10x_le_normalizer_of_comm {X Y : Subgroup G} (h : ∀ y ∈ Y, ∀ x ∈ X, y * x = x * y) :
    Y ≤ normalizer (X : Set G) := fun y hy =>
  centralizer_le_normalizer _ (mem_centralizer_iff.mpr fun x hx => (h y hy x hx).symm)

end

section

open Subgroup
variable {H : Type} [Group H] [Finite H] {L : Subgroup H} [L.Normal]

omit [Finite H] in
theorem le_normalizer_of_normal' (B : Subgroup H) : B ≤ normalizer (L : Set H) := by
  intro b _
  rw [mem_normalizer_iff]
  intro x
  refine ⟨fun hx => ‹L.Normal›.conj_mem x hx b, fun hx => ?_⟩
  have := ‹L.Normal›.conj_mem _ hx b⁻¹
  simpa [mul_assoc] using this

end

section

open Subgroup
variable {L : Type*} [Group L]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem comm_mem_of_isMulCommutative (U : Subgroup L) [IsMulCommutative ↥U] {a b : L} (ha : a ∈ U)
    (hb : b ∈ U) : a * b = b * a :=
  congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨a, ha⟩ : ↥U) ⟨b, hb⟩)

end

section

open Subgroup
variable {Γ : Type*} [Group Γ] {E : Subgroup Γ}

theorem mul_inv_mem_symm {x y : Γ} (h₁ : x * y⁻¹ ∈ E) : y * x⁻¹ ∈ E := by
  have := inv_mem h₁
  rwa [mul_inv_rev, inv_inv] at this

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G] {V₂ : Subgroup G}

omit [Finite G] in
theorem fzrAux_mul_mem_cancel {v w : G} (hv : v ∈ V₂) (hvw : v * w ∈ V₂) : w ∈ V₂ := by
  have := mul_mem (inv_mem hv) hvw
  rwa [inv_mul_cancel_left] at this

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem orbit_parity {E : Subgroup G} {E2 E4 : Set G} {P0 P1 : G → Prop} (hE2 : E2 ⊆ E)
    (hP01 : ∀ x ∈ E2, P0 x ∨ P1 x) (hP : ∀ x ∈ E2, P0 x → P1 x → False)
    (horb2 : ∀ x ∈ E2, ∀ y ∈ E2, P1 x → P1 y) (horb4 : ∀ x ∈ E4, ∀ y ∈ E4, P0 x → P0 y)
    (h11 : ∀ x ∈ E, ∀ y ∈ E, P1 x → P1 y → P0 (x * y))
    (h00 : ∀ x ∈ E, ∀ y ∈ E, P0 x → P0 y → P0 (x * y)) (hinv : ∀ x ∈ E, P0 x → P0 x⁻¹)
    {x y z : G} (hx : x ∈ E2) (hy : y ∈ E2) (hz : z ∈ E2) (hxy : x * y ∈ E4)
    (hxyz : x * y * z ∈ E4) : ∀ e ∈ E2, P0 e := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he, hne⟩ := hcon
  have h1e : P1 e := (hP01 e he).resolve_left hne
  have h1x := horb2 e he x hx h1e
  have h1y := horb2 e he y hy h1e
  have h1z := horb2 e he z hz h1e
  have hxE := hE2 hx
  have hyE := hE2 hy
  have hzE := hE2 hz
  have h0xy : P0 (x * y) := h11 x hxE y hyE h1x h1y
  have h0xyz : P0 (x * y * z) := horb4 _ hxy _ hxyz h0xy
  have hxyE : x * y ∈ E := mul_mem hxE hyE
  have h0z : P0 z := by
    have := h00 _ (inv_mem hxyE) _ (mul_mem hxyE hzE) (hinv _ hxyE h0xy) h0xyz
    rw [inv_mul_cancel_left] at this
    exact this
  exact hP z hz h0z h1z

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commute_of_mem_of_isMulCommutative {E : Subgroup G} (hE : IsMulCommutative E)
    {x y : G} (hx : x ∈ E) (hy : y ∈ E) : Commute x y :=
  congrArg Subtype.val (hE.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)

end

section

open scoped Pointwise
variable {Γ : Type*} [Group Γ]

end

section

open scoped Pointwise
variable {Γ : Type*} [Group Γ] [Finite Γ]

omit [Finite Γ] in
theorem isMulCommutative_subgroup_of_le {X Y : Subgroup Γ} [IsMulCommutative Y] (h : X ≤ Y) :
    IsMulCommutative X :=
  .of_setLike_mul_comm fun _ ha _ hb => setLike_mul_comm (h ha) (h hb)

end

section

open scoped Pointwise
variable {Γ : Type*} [Group Γ] {K : Subgroup Γ}

theorem altMod_mem_normalizer_of_conj_mem {A : Subgroup Γ} (hAK : ∀ a ∈ A, ∀ k ∈ K, a * k * a⁻¹ ∈ K)
    {a : Γ} (ha : a ∈ A) : a ∈ Subgroup.normalizer (K : Set Γ) := by
  rw [Subgroup.mem_normalizer_iff]
  intro k
  refine ⟨fun hk => hAK a ha k hk, fun hk => ?_⟩
  have := hAK a⁻¹ (A.inv_mem ha) _ hk
  simpa [mul_assoc] using this

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G] {x : G}

omit [Finite G] in
theorem nine3_pair_list_prod_mem {W : Subgroup G} (l : List G) (f : G → G)
    (h : ∀ x ∈ l, f x ∈ W) : (l.map f).prod ∈ W := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.map_cons, List.prod_cons]
      exact W.mul_mem (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem square_prod_of_commute {Q1 Q2 : Subgroup G}
    (hc : ∀ a ∈ Q1, ∀ b ∈ Q2, a * b = b * a)
    {a1 a2 : G} (ha1 : a1 ∈ Q1) (ha2 : a2 ∈ Q2) :
    (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := by
  calc (a1 * a2) * (a1 * a2) = a1 * (a2 * a1) * a2 := by group
    _ = a1 * (a1 * a2) * a2 := by rw [(hc a1 ha1 a2 ha2).symm]
    _ = (a1 * a1) * (a2 * a2) := by group

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma fzl_rho_nrm {Q : Subgroup G} {x : G}
    (hx : ∀ q ∈ Q, x * q * x⁻¹ ∈ Q) (hx3 : x ^ 3 = 1) :
    x ∈ Subgroup.normalizer (Q : Set G) := by
  rw [Subgroup.mem_set_normalizer_iff]
  intro q
  refine ⟨hx q, ?_⟩
  intro hq
  have h2 : x * (x * q * x⁻¹) * x⁻¹ ∈ Q := hx _ hq
  have h3 : x * (x * (x * q * x⁻¹) * x⁻¹) * x⁻¹ ∈ Q := hx _ h2
  have hx' : x * (x * (x * q * x⁻¹) * x⁻¹) * x⁻¹ = q := by
    have h : x * (x * (x * q * x⁻¹) * x⁻¹) * x⁻¹ = x * x * x * q * (x * x * x)⁻¹ := by
      group
    rw [h, ← pow_three', hx3]
    group
  rwa [hx'] at h3

omit [Finite G] in
theorem getD_one_mem {K : Subgroup G} {acc : List G} (h : ∀ x ∈ acc, x ∈ K) (i : ℕ) :
    acc.getD i 1 ∈ K := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : acc[i]? with
  | none => exact K.one_mem
  | some x => exact h x (List.mem_of_getElem? hx)

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] {N : Subgroup X} {E : Subgroup X} {Y : Type} [Group Y] {q : ↥N →* Y}

theorem lemma34_mk_eq_iff (hqE : ∀ n : ↥N, q n = 1 ↔ (n : X) ∈ E) (a b : ↥N) :
    q a = q b ↔ (a : X)⁻¹ * b ∈ E := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, hqE]
  rfl

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem mul_pow_mem_of_pow_eq_one {L : Subgroup G} {t : G}
    (ht : t ∈ Subgroup.normalizer (L : Set G)) {l : G} (hl : l ∈ L) {m : ℕ} (hm : t ^ m = 1) :
    (l * t) ^ m ∈ L := by
  have key : ∀ m : ℕ, ∃ l' ∈ L, (l * t) ^ m = l' * t ^ m := by
    intro m
    induction m with
    | zero => exact ⟨1, L.one_mem, by simp⟩
    | succ m ih =>
      obtain ⟨l', hl', he⟩ := ih
      have hc : t ^ m * l * (t ^ m)⁻¹ ∈ L :=
        (Subgroup.mem_normalizer_iff.1 (Subgroup.pow_mem _ ht m) l).1 hl
      refine ⟨l' * (t ^ m * l * (t ^ m)⁻¹), L.mul_mem hl' hc, ?_⟩
      rw [pow_succ, he, pow_succ]
      group
  obtain ⟨l', hl', he⟩ := key m
  rw [he, hm, mul_one]
  exact hl'

set_option linter.unusedSectionVars false in
omit [Finite G] in
theorem mul_rearrange6 {V : Subgroup G} (hV : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    {a b c d e f : G} (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (he : e ∈ V) :
    a * b * (c * d) * (e * f) = a * c * e * (b * d * f) := by
  calc a * b * (c * d) * (e * f) = a * (b * c) * d * (e * f) := by group
    _ = a * (c * b) * d * (e * f) := by rw [hV b hb c hc]
    _ = a * c * (b * d * e) * f := by group
    _ = a * c * (e * (b * d)) * f := by rw [hV (b * d) (Subgroup.mul_mem _ hb hd) e he]
    _ = a * c * e * (b * d * f) := by group

omit [Finite G] in
theorem y5x_le_normalizer_of_comm {B H : Subgroup G} (hB : ∀ b ∈ B, ∀ c ∈ B, b * c = c * b)
    (hHB : H ≤ B) : B ≤ Subgroup.normalizer (H : Set G) := by
  intro b hb
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have hcomm := hB b hb h (hHB hh)
    have e : b * h * b⁻¹ = h := by
      calc b * h * b⁻¹ = h * b * b⁻¹ := by rw [hcomm]
        _ = h := by group
    rw [e]
    exact hh
  · intro hh
    have hc : b * h * b⁻¹ ∈ B := hHB hh
    have e1 := hB b hb (b * h * b⁻¹) hc
    have e2 : b * h * b⁻¹ = h := by
      calc b * h * b⁻¹ = b⁻¹ * (b * (b * h * b⁻¹)) := by group
        _ = b⁻¹ * ((b * h * b⁻¹) * b) := by rw [e1]
        _ = h := by group
    rw [e2] at hh
    exact hh

end

section

open scoped commutatorElement
variable {H : Type*} [Group H]

theorem linodd_le_normalizer_of_comm {A S : Subgroup H}
    (h : ∀ a ∈ A, ∀ y ∈ S, y * a = a * y) : S ≤ Subgroup.normalizer (A : Set H) := by
  intro y hy
  rw [Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · intro hg
    have e : y * g * y⁻¹ = g := by
      have hyg := h g hg y hy
      calc y * g * y⁻¹ = g * y * y⁻¹ := by rw [hyg]
        _ = g := by group
    rw [e]
    exact hg
  · intro hg
    have hc := h (y * g * y⁻¹) hg y hy
    have e : y * g * y⁻¹ = g := by
      calc y * g * y⁻¹ = y⁻¹ * (y * (y * g * y⁻¹)) := by group
        _ = y⁻¹ * (y * g * y⁻¹ * y) := by rw [hc]
        _ = g := by group
    rw [e] at hg
    exact hg

end

section

open scoped commutatorElement
variable {H : Type*} [Group H] [Finite H] {N : Subgroup H} [N.Normal]

omit [Finite H] in
theorem conj_mem_normal {n : H} (hn : n ∈ N) (g : H) : g * n * g⁻¹ ∈ N :=
  Subgroup.Normal.conj_mem n hn g

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem inv_mul_conj_mem_of_conj_mul_mem {W : Subgroup G} {u x : G}
    (hu : u ∈ Subgroup.normalizer (W : Set G)) (h : x * u * x⁻¹ * u⁻¹ ∈ W) :
    u⁻¹ * (x * u * x⁻¹) ∈ W := by
  have heq : u⁻¹ * (x * u * x⁻¹) = u⁻¹ * (x * u * x⁻¹ * u⁻¹) * u := by group
  rw [heq]
  simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hu) _).mp h

end

section

variable {G : Type*} [Group G]

theorem isMulCommutative_of_forall (H : Subgroup G) (h : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) :
    IsMulCommutative H :=
  ⟨⟨fun a b => Subtype.ext (h a.1 a.2 b.1 b.2)⟩⟩

theorem mul_mul_inv_eq_of_commute {H K : Subgroup G} (hc : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h)
    {h k : G} (hh : h ∈ H) (hk : k ∈ K) : h * k * h⁻¹ = k := by
  rw [mul_inv_eq_iff_eq_mul]
  exact hc h hh k hk

end

section

variable {G : Type} [Group G]

lemma sec5b_mul_comm_prod {K₃ K₄ : Subgroup G}
    (hcomm : ∀ a ∈ K₃, ∀ b ∈ K₄, a * b = b * a)
    {a a' : G} (_ha : a ∈ K₃) (ha' : a' ∈ K₃) {b b' : G} (hb : b ∈ K₄) (_hb' : b' ∈ K₄) :
    (a * b) * (a' * b') = (a * a') * (b * b') := by
  rw [mul_assoc a b (a' * b'), ← mul_assoc b a' b', (hcomm a' ha' b hb).symm,
    mul_assoc a' b b', ← mul_assoc a a' (b * b')]

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_of_isCyclic_subgroup {W : Subgroup G} (hW : IsCyclic W) :
    ∀ a ∈ W, ∀ b ∈ W, a * b = b * a := by
  intro a ha b hb
  let _ : CommGroup W := IsCyclic.commGroup
  exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : W) ⟨b, hb⟩)

omit [Finite G] in
theorem z_mem_of_pow_mem {a : G} {H : Subgroup G} {N m : ℕ} (hN : a ^ N = 1)
    (hcop : Nat.Coprime m N) (h : a ^ m ∈ H) : a ∈ H := by
  have hd : orderOf a ∣ N := orderOf_dvd_of_pow_eq_one hN
  obtain ⟨s, hs⟩ := exists_pow_eq_self_of_coprime (hcop.coprime_dvd_right hd)
  rw [← hs]
  exact H.pow_mem h s

end

section

variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {X : Type*} [Group X]

theorem commute_of_forall_conj_eq_inv {L : Subgroup X} {a : X}
    (ha : ∀ l ∈ L, a * l * a⁻¹ = l⁻¹) {l l' : X} (hl : l ∈ L) (hl' : l' ∈ L) :
    Commute l l' := by
  have h1 := ha _ (L.mul_mem hl hl')
  have h2 : a * (l * l') * a⁻¹ = (a * l * a⁻¹) * (a * l' * a⁻¹) := by group
  rw [h2, ha l hl, ha l' hl', mul_inv_rev] at h1
  have h3 := congrArg (·⁻¹) h1
  simp only [mul_inv_rev, inv_inv] at h3
  exact h3.symm

end

section

variable {G : Type} [Group G] {Q : Subgroup G} {Z : Subgroup G}

theorem commutator_mem_of_sq (hZc : ∀ z ∈ Z, ∀ x ∈ Q, z * x = x * z)
    (hQ2 : ∀ x ∈ Q, x ^ 2 ∈ Z) {x y : G} (hx : x ∈ Q) (hy : y ∈ Q) :
    x * y * x⁻¹ * y⁻¹ ∈ Z := by
  have hx2 := hQ2 x hx
  have hy2 := hQ2 y hy
  have hxy2 := hQ2 (x * y) (Q.mul_mem hx hy)
  have hc : (x ^ 2)⁻¹ * y = y * (x ^ 2)⁻¹ := hZc _ (Z.inv_mem hx2) y hy
  have key : x * y * x⁻¹ * y⁻¹ = (x * y) ^ 2 * (x ^ 2)⁻¹ * (y ^ 2)⁻¹ := by
    calc x * y * x⁻¹ * y⁻¹ = x * y * x * ((x ^ 2)⁻¹ * y) * (y ^ 2)⁻¹ := by
          simp only [sq]; group
      _ = x * y * x * (y * (x ^ 2)⁻¹) * (y ^ 2)⁻¹ := by rw [hc]
      _ = (x * y) ^ 2 * (x ^ 2)⁻¹ * (y ^ 2)⁻¹ := by simp only [sq]; group
  rw [key]
  exact Z.mul_mem (Z.mul_mem hxy2 (Z.inv_mem hx2)) (Z.inv_mem hy2)

theorem commutator_mul_central_left' (hZc : ∀ z ∈ Z, ∀ x ∈ Q, z * x = x * z)
    {a b z : G} (hz : z ∈ Z) (hb : b ∈ Q) :
    (a * z) * b * (a * z)⁻¹ * b⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have h := hZc z hz b hb
  calc (a * z) * b * (a * z)⁻¹ * b⁻¹ = a * (z * b) * z⁻¹ * a⁻¹ * b⁻¹ := by group
    _ = a * (b * z) * z⁻¹ * a⁻¹ * b⁻¹ := by rw [h]
    _ = a * b * a⁻¹ * b⁻¹ := by group

theorem commutator_mul_central_right' (hZc : ∀ z ∈ Z, ∀ x ∈ Q, z * x = x * z)
    {a b z : G} (hz : z ∈ Z) (ha : a ∈ Q) :
    a * (b * z) * a⁻¹ * (b * z)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have h := hZc z hz a⁻¹ (Q.inv_mem ha)
  calc a * (b * z) * a⁻¹ * (b * z)⁻¹ = a * b * (z * a⁻¹) * z⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * z) * z⁻¹ * b⁻¹ := by rw [h]
    _ = a * b * a⁻¹ * b⁻¹ := by group

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux

public lemma pow_mul_mem_of_pow_eq_one {Y : Type*} [Group Y] {N : Subgroup Y} {a : Y}
    (ha : ∀ n ∈ N, a⁻¹ * n * a ∈ N) {m : ℕ} (hm : a ^ m = 1) (n : Y) (hn : n ∈ N) :
    (a * n) ^ m ∈ N := by
  obtain ⟨n', hn', h⟩ := szh1c_pow_mul_mem_of_conj_mem ha n hn m
  rw [h, hm, one_mul]
  exact hn'

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux

namespace CFSG.StandardType.TwE6MaxEleven
open Subgroup
open scoped commutatorElement Pointwise

public theorem maxElevenB_commutator_le_centralizer_of_isCyclic {G : Type*} [Group G]
    {C K : Subgroup G} [IsCyclic C] (hK : K ≤ Subgroup.normalizer (C : Set G)) :
    ⁅K, K⁆ ≤ Subgroup.centralizer (C : Set G) := by
  rw [Subgroup.commutator_le]
  intro k₁ hk₁ k₂ hk₂
  obtain ⟨m₁, h₁⟩ := ndc_C_exists_zpow_of_mem_normalizer (hK hk₁)
  obtain ⟨m₂, h₂⟩ := ndc_C_exists_zpow_of_mem_normalizer (hK hk₂)
  obtain ⟨n₁, h₁'⟩ := ndc_C_exists_zpow_of_mem_normalizer (Subgroup.inv_mem _ (hK hk₁))
  obtain ⟨n₂, h₂'⟩ := ndc_C_exists_zpow_of_mem_normalizer (Subgroup.inv_mem _ (hK hk₂))
  have e₁ : ∀ c ∈ C, (c ^ n₁) ^ m₁ = c := fun c hc => by
    rw [← h₁ _ (C.zpow_mem hc n₁), ← h₁' c hc]
    group
  have e₂ : ∀ c ∈ C, (c ^ n₂) ^ m₂ = c := fun c hc => by
    rw [← h₂ _ (C.zpow_mem hc n₂), ← h₂' c hc]
    group
  refine Subgroup.mem_centralizer_iff.mpr fun c hc => ?_
  have hc₂ := C.zpow_mem hc n₂
  have hc₂₁ := C.zpow_mem hc₂ n₁
  have hc₂₁₂ := C.zpow_mem hc₂₁ m₂
  have key : ⁅k₁, k₂⁆ * c * ⁅k₁, k₂⁆⁻¹ = c := by
    calc ⁅k₁, k₂⁆ * c * ⁅k₁, k₂⁆⁻¹
        = k₁ * (k₂ * (k₁⁻¹ * (k₂⁻¹ * c * k₂⁻¹⁻¹) * k₁⁻¹⁻¹) * k₂⁻¹) * k₁⁻¹ := by
          rw [commutatorElement_def]; group
      _ = (((c ^ n₂) ^ n₁) ^ m₂) ^ m₁ := by rw [h₂' c hc, h₁' _ hc₂, h₂ _ hc₂₁, h₁ _ hc₂₁₂]
      _ = c := by
          rw [← zpow_mul (c ^ n₂) n₁ m₂, mul_comm n₁ m₂, zpow_mul (c ^ n₂) m₂ n₁, e₂ c hc,
            e₁ c hc]
  calc c * ⁅k₁, k₂⁆ = ⁅k₁, k₂⁆ * c * ⁅k₁, k₂⁆⁻¹ * ⁅k₁, k₂⁆ := by rw [key]
    _ = ⁅k₁, k₂⁆ * c := by group

end CFSG.StandardType.TwE6MaxEleven

namespace CFSG.SignalizerFunctorTheorem.McBride
variable {G : Type*} [Group G]

public theorem conj_comm_aux {x a : G} (h : x * a = a * x) (y : G) :
    a * (x * y * x⁻¹) * a⁻¹ = x * (a * y * a⁻¹) * x⁻¹ := by
  have h' : a⁻¹ * x⁻¹ = x⁻¹ * a⁻¹ := by
    rw [← mul_inv_rev, h, mul_inv_rev]
  calc a * (x * y * x⁻¹) * a⁻¹ = (a * x) * y * (x⁻¹ * a⁻¹) := by group
    _ = (x * a) * y * (a⁻¹ * x⁻¹) := by rw [h, h']
    _ = x * (a * y * a⁻¹) * x⁻¹ := by group

end CFSG.SignalizerFunctorTheorem.McBride

namespace CFSG.ComponentClassification.SmallLocal
open Subgroup
variable {G : Type*} [Group G]

public theorem conj_mem_sup {A B M : Subgroup G} {g : G} (hA : ∀ a ∈ A, g * a * g⁻¹ ∈ M)
    (hB : ∀ b ∈ B, g * b * g⁻¹ ∈ M) : ∀ x ∈ A ⊔ B, g * x * g⁻¹ ∈ M := by
  have hle : (A ⊔ B).map (MulAut.conj g).toMonoidHom ≤ M := by
    rw [Subgroup.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact hA a ha
    · rintro _ ⟨b, hb, rfl⟩
      exact hB b hb
  exact fun x hx => hle ⟨x, hx, rfl⟩

end CFSG.ComponentClassification.SmallLocal

namespace CFSG.StandardType.NoOffPSLRest
variable {F : Type} [Field F] {p : ℕ}

public theorem pow_val_add [NeZero p] {ζ : Fˣ} (hord : orderOf ζ = p) (x y : ZMod p) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [← pow_add, pow_eq_pow_iff_modEq, hord, ZMod.val_add]
  exact Nat.mod_modEq _ p

end CFSG.StandardType.NoOffPSLRest

namespace CFSG.OddTranspositions.PartThree.Nine.IsTranslationSubgroup
variable {X : Type*} [Group X]

public theorem _root_.CFSG.Sporadic.SuzRecog.B0Twist.conj_mem_centralizer {s : Set X} {g x : X}
    (hg : g ∈ Subgroup.normalizer s) (hx : x ∈ Subgroup.centralizer s) :
    g * x * g⁻¹ ∈ Subgroup.centralizer s := by
  rw [Subgroup.mem_centralizer_iff] at hx ⊢
  intro h hh
  have h1 := hx _ ((Subgroup.mem_set_normalizer_iff''.mp hg h).mp hh)
  calc h * (g * x * g⁻¹) = g * ((g⁻¹ * h * g) * x) * g⁻¹ := by group
    _ = g * (x * (g⁻¹ * h * g)) * g⁻¹ := by rw [h1]
    _ = g * x * g⁻¹ * h := by group

end CFSG.OddTranspositions.PartThree.Nine.IsTranslationSubgroup
