module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Topology.Defs.Basic
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.Algebra.Group.Subgroup.Map
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic_2

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Commutator.Basic`

Lemmas about notions from `Mathlib.GroupTheory.Commutator.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

theorem ae8d_trivial_of_perfect {P : Type*} [Group P] (hP : commutator P = ⊤) {A : Type*} [CommGroup A]
    (f : P →* A) (p : P) : f p = 1 := by
  have hle : commutator P ≤ f.ker := by
    rw [commutator_def]
    refine Subgroup.commutator_le.mpr fun a _ b _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr
      (mul_comm _ _)]
  rw [hP] at hle
  exact (MonoidHom.mem_ker.mp (hle (Subgroup.mem_top p)))

theorem aut_eq_one {G : Type*} [Group G] (hG : commutator G = ⊤) {Z : Subgroup G}
    (hZ : Z ≤ Subgroup.center G) (α : MulAut G) (h : ∀ x : G, x⁻¹ * α x ∈ Z) : α = 1 := by
  have hc : ∀ x y : G, y * (x⁻¹ * α x) = (x⁻¹ * α x) * y := fun x y =>
    Subgroup.mem_center_iff.mp (hZ (h x)) y
  let f : G →* G :=
    { toFun := fun x => x⁻¹ * α x
      map_one' := by simp
      map_mul' := fun x y => by
        have := hc x y⁻¹
        simp only [mul_inv_rev, map_mul]
        calc y⁻¹ * x⁻¹ * (α x * α y) = y⁻¹ * (x⁻¹ * α x) * α y := by group
          _ = (x⁻¹ * α x) * y⁻¹ * α y := by rw [this]
          _ = _ := by group }
  have hker : commutator G ≤ f.ker := by
    show ⁅(⊤ : Subgroup G), ⊤⁆ ≤ f.ker
    refine Subgroup.commutator_le.mpr fun g₁ _ g₂ _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hc g₂ (f g₁)
  ext x
  have hx : x ∈ f.ker := hker (hG ▸ Subgroup.mem_top x)
  rw [MonoidHom.mem_ker] at hx
  simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, inv_mul_eq_one] at hx
  simpa using hx.symm

theorem burnsideF4h_ree_exists_quotEquiv {G : Type} [Group G] (hz : Subgroup.center G = ⊥) :
    ∃ e : G ≃* (G ⧸ Subgroup.center G), ∀ x : G, e x = (x : G ⧸ Subgroup.center G) := by
  refine ⟨MulEquiv.ofBijective (QuotientGroup.mk' (Subgroup.center G))
    ⟨(MonoidHom.ker_eq_bot_iff _).1 (by rw [QuotientGroup.ker_mk', hz]),
      QuotientGroup.mk'_surjective _⟩, fun x => rfl⟩

open Subgroup in
theorem centerQuotient_map_equiv {G H : Type} [Group G] [Group H] (e : G ≃* H) (N : Subgroup G) :
    Nonempty (N ⧸ center N ≃* (N.map e.toMonoidHom) ⧸ center (N.map e.toMonoidHom)) :=
  ⟨QuotientGroup.congr _ _ (N.equivMapOfInjective e.toMonoidHom e.injective)
    (Subgroup.map_center_eq _)⟩

theorem center_quot_center_eq_bot {G : Type*} [Group G]
    (h : Subgroup.center G = ⊥) : Subgroup.center (G ⧸ Subgroup.center G) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  induction z using QuotientGroup.induction_on with
  | H g =>
    have hg : g ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun k => by
      have hk := Subgroup.mem_center_iff.1 hz (k : G ⧸ Subgroup.center G)
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, h,
        Subgroup.mem_bot] at hk
      exact inv_mul_eq_one.1 hk
    rw [h, Subgroup.mem_bot] at hg
    rw [hg, QuotientGroup.mk_one]
    exact Subgroup.one_mem _

theorem center_quotient_center_eq_bot_of_commutator_eq_top {P : Type*} [Group P]
    (h : commutator (P ⧸ Subgroup.center P) = ⊤) :
    Subgroup.center (P ⧸ Subgroup.center P) = ⊥ := by
  set Z := Subgroup.center P with hZ
  set π : P →* P ⧸ Z := QuotientGroup.mk' Z with hπ
  set N : Subgroup P := (Subgroup.center (P ⧸ Z)).comap π with hN
  have hNZ : ⁅N, (⊤ : Subgroup P)⁆ ≤ Z := by
    rw [Subgroup.commutator_le]
    intro n hn g _
    rw [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact ((Subgroup.mem_center_iff.1 hn) (π g)).symm
  have h1 : ⁅⁅N, (⊤ : Subgroup P)⁆, (⊤ : Subgroup P)⁆ = ⊥ := by
    refine le_bot_iff.1 ((Subgroup.commutator_mono hNZ le_rfl).trans ?_)
    exact (Subgroup.commutator_eq_bot_iff_le_centralizer.2 (by
      rw [Subgroup.coe_top, Subgroup.centralizer_univ])).le
  have h2 : ⁅⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆, N⁆ = ⊥ :=
    Subgroup.commutator_commutator_eq_bot_of_rotate
      (by rw [Subgroup.commutator_comm (⊤ : Subgroup P) N]; exact h1) h1
  have hcomm : ∀ c ∈ commutator P, ∀ x ∈ N, c * x = x * c := by
    intro c hc x hx
    have := (Subgroup.commutator_eq_bot_iff_le_centralizer.1 h2) hc
    exact ((Subgroup.mem_centralizer_iff.1 this) x hx).symm
  have hdec : ∀ y : P, ∃ c ∈ commutator P, ∃ z ∈ Z, y = c * z := by
    intro y
    have hmem : π y ∈ (commutator P).map π := by
      have : (commutator P).map π = commutator (P ⧸ Z) := by
        rw [map_commutator_eq, MonoidHom.range_eq_top_of_surjective π
          (QuotientGroup.mk'_surjective Z), ← _root_.commutator_def]
      rw [this, h]
      exact Subgroup.mem_top _
    obtain ⟨c, hc, hcy⟩ := hmem
    have h3 : π (c⁻¹ * y) = 1 := by rw [map_mul, map_inv, hcy, inv_mul_cancel]
    exact ⟨c, hc, c⁻¹ * y, (QuotientGroup.eq_one_iff _).1 h3, by group⟩
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  have hxN : x ∈ N := hg
  have hxZ : x ∈ Z := by
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨c, hc, z, hz, rfl⟩ := hdec y
    calc c * z * x = c * (z * x) := mul_assoc _ _ _
      _ = c * (x * z) := by rw [(Subgroup.mem_center_iff.1 hz) x]
      _ = (c * x) * z := (mul_assoc _ _ _).symm
      _ = (x * c) * z := by rw [hcomm c hc x hxN]
      _ = x * (c * z) := mul_assoc _ _ _
  exact (QuotientGroup.eq_one_iff x).2 hxZ

open Subgroup in
theorem centralQuot_equiv {G : Type*} [Group G] {C L : Subgroup G}
    (hLC : L ≤ C) :
    Nonempty (↥(L.subgroupOf C) ⧸ center ↥(L.subgroupOf C) ≃* ↥L ⧸ center ↥L) :=
  let e : ↥(L.subgroupOf C) ≃* ↥L := Subgroup.subgroupOfEquivOfLe hLC
  ⟨QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)⟩

theorem comm_eq_of_commutator_eq_top {A : Type} [Group A] (S : Subgroup A)
    (h : commutator ↥S = ⊤) : ⁅S, S⁆ = S := by
  have hmapS : Subgroup.map S.subtype (⊤ : Subgroup ↥S) = S := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have h' : ⁅(⊤ : Subgroup ↥S), (⊤ : Subgroup ↥S)⁆ = ⊤ := h
  have h2 := congrArg (Subgroup.map S.subtype) h'
  rw [Subgroup.map_commutator, hmapS] at h2
  exact h2

theorem comm_of_bot {A : Type*} [Group A] {W V : Subgroup A} (h : ⁅W, V⁆ = ⊥) {w v : A}
    (hw : w ∈ W) (hv : v ∈ V) : v * w = w * v := by
  have h1 := Subgroup.commutator_mem_commutator hw hv
  rw [h, Subgroup.mem_bot, commutatorElement_def] at h1
  exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)).symm

theorem commutator_conj_mem {Y : Type*} [Group Y] {A : Subgroup Y} {p : Y}
    (hA : ∀ y ∈ A, p * y * p⁻¹ ∈ A) {x : Y} (hx : x ∈ ⁅A, A⁆) : p * x * p⁻¹ ∈ ⁅A, A⁆ := by
  have hle : A.map (MulAut.conj p).toMonoidHom ≤ A := by
    rintro _ ⟨y, hy, rfl⟩
    exact hA y hy
  have h1 : ⁅A, A⁆.map (MulAut.conj p).toMonoidHom ≤ ⁅A, A⁆ := by
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono hle hle
  exact h1 ⟨x, hx, rfl⟩

theorem commutator_eq_bot_iff_commute {G : Type*} [Group G] {H K : Subgroup G} :
    ⁅H, K⁆ = ⊥ ↔ ∀ h ∈ H, ∀ k ∈ K, h * k = k * h := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  constructor
  · intro hle h hh k hk
    exact (Subgroup.mem_centralizer_iff.1 (hle hh) k hk).symm
  · intro h x hx
    exact Subgroup.mem_centralizer_iff.2 fun k hk => (h x hx k hk).symm

theorem commutator_eq_bot_of_isMulCommutative {H : Type*} [Group H] {N : Subgroup H}
    (hN : IsMulCommutative N) : ⁅N, N⁆ = ⊥ := by
  rw [eq_bot_iff]
  refine Subgroup.commutator_le.2 fun a ha b hb => ?_
  rw [Subgroup.mem_bot]
  have h := hN.is_comm.comm (⟨a, ha⟩ : N) ⟨b, hb⟩
  exact commutatorElement_eq_one_iff_mul_comm.2 (congrArg Subtype.val h)

theorem commutator_eq_bot_of_perfect {G : Type*} [Group G] {A B : Subgroup G} (hA : ⁅A, A⁆ = A)
    (hAB : ⁅A, B⁆ ≤ Subgroup.center G) : ⁅A, B⁆ = ⊥ := by
  have hZ : ∀ H : Subgroup G, ⁅Subgroup.center G, H⁆ = ⊥ := fun H =>
    Subgroup.commutator_eq_bot_iff_le_centralizer.2 (Subgroup.center_le_centralizer _)
  have h1 : ⁅⁅A, B⁆, A⁆ = ⊥ :=
    eq_bot_iff.2 ((Subgroup.commutator_mono_left hAB).trans (hZ A).le)
  have h2 : ⁅⁅B, A⁆, A⁆ = ⊥ := by rw [Subgroup.commutator_comm B A]; exact h1
  have h3 := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := A) (H₂ := A) (H₃ := B) h1 h2
  rwa [hA] at h3

theorem commutator_eq_map {G : Type*} [Group G] (H : Subgroup G) :
    ⁅H, H⁆ = (commutator ↥H).map H.subtype := by
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem commutator_eq_top_of_equiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : commutator Y = ⊤) : commutator X = ⊤ := by
  have hsurj : Function.Surjective (e.symm : Y →* X) := e.symm.surjective
  have h1 := Subgroup.map_commutator (⊤ : Subgroup Y) ⊤ (e.symm : Y →* X)
  rw [Subgroup.map_top_of_surjective _ hsurj] at h1
  change ⁅(⊤ : Subgroup X), ⊤⁆ = ⊤
  rw [← h1]
  change (commutator Y).map (e.symm : Y →* X) = ⊤
  rw [h, Subgroup.map_top_of_surjective _ hsurj]

theorem commutator_eq_top_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : _root_.commutator A = ⊤) : _root_.commutator B = ⊤ := by
  have h1 : (_root_.commutator A).map e.toMonoidHom = _root_.commutator B := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective]
  rw [← h1, h, Subgroup.map_top_of_surjective _ e.surjective]

theorem commutator_eq_top_of_mulEquiv' {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : commutator H = ⊤) : commutator G = ⊤ := by
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  rw [Subgroup.map_top_of_surjective _ e.surjective, commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ e.surjective, ← commutator_def, h]

theorem commutator_eq_top_of_surjective {A B : Type*} [Group A] [Group B] {f : A →* B}
    (hf : Function.Surjective f) (h : commutator A = ⊤) : commutator B = ⊤ := by
  have h1 := map_commutator_eq f
  rw [h, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hf] at h1
  rw [_root_.commutator_def]
  exact h1.symm

open scoped commutatorElement IsMulCommutative in
theorem commutator_le_center_of_le {P : Type*} [Group P]
    (hclass : commutator P ≤ Subgroup.center P) (C : Subgroup P) :
    commutator C ≤ Subgroup.center C := by
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  rw [Subgroup.mem_center_iff]
  intro z
  apply Subtype.ext
  have hxy : ⁅(x : P), (y : P)⁆ ∈ Subgroup.center P := hclass (by
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hcoe : ((⁅x, y⁆ : C) : P) = ⁅(x : P), (y : P)⁆ := by
    simp [commutatorElement_def]
  rw [Subgroup.coe_mul, Subgroup.coe_mul, hcoe]
  exact Subgroup.mem_center_iff.mp hxy z

theorem commutator_le_centralizer_of_central {G : Type*} [Group G] {W : Subgroup G} {u : G}
    (hW : ∀ w ∈ W, w * u * w⁻¹ * u⁻¹ ∈ Subgroup.center G) :
    ⁅W, W⁆ ≤ Subgroup.centralizer ({u} : Set G) := by
  set f : G → G := fun w => w * u * w⁻¹ * u⁻¹ with hf
  have hc : ∀ c ∈ Subgroup.center G, ∀ g : G, g * c = c * g := fun c hc g =>
    Subgroup.mem_center_iff.mp hc g
  have hmul : ∀ a b, f b ∈ Subgroup.center G → f (a * b) = f b * f a := fun a b hb =>
    calc f (a * b) = a * f b * (u * a⁻¹ * u⁻¹) := by simp only [hf]; group
      _ = f b * a * (u * a⁻¹ * u⁻¹) := by rw [hc _ hb a]
      _ = f b * f a := by simp only [hf]; group
  have hinv : ∀ a, f a ∈ Subgroup.center G → f a⁻¹ = (f a)⁻¹ := fun a ha => by
    have h1 := hmul a⁻¹ a ha
    rw [inv_mul_cancel, show f 1 = 1 by simp only [hf]; group] at h1
    exact (eq_inv_of_mul_eq_one_right h1.symm)
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have hfa : f a ∈ Subgroup.center G := hW a ha
  have hfb : f b ∈ Subgroup.center G := hW b hb
  have hfa' : f a⁻¹ ∈ Subgroup.center G := by rw [hinv a hfa]; exact inv_mem hfa
  have hfb' : f b⁻¹ ∈ Subgroup.center G := by rw [hinv b hfb]; exact inv_mem hfb
  have hkey : f (a * b * a⁻¹ * b⁻¹) = 1 := by
    rw [hmul _ _ hfb', hmul _ _ hfa', hmul _ _ hfb, hinv a hfa, hinv b hfb, hc _ hfa (f b)]
    group
  rw [Subgroup.mem_centralizer_singleton_iff, commutatorElement_def]
  have : a * b * a⁻¹ * b⁻¹ * u * (a * b * a⁻¹ * b⁻¹)⁻¹ * u⁻¹ = 1 := hkey
  calc a * b * a⁻¹ * b⁻¹ * u
      = a * b * a⁻¹ * b⁻¹ * u * (a * b * a⁻¹ * b⁻¹)⁻¹ * u⁻¹ * (u * (a * b * a⁻¹ * b⁻¹)) := by
        group
    _ = u * (a * b * a⁻¹ * b⁻¹) := by rw [this, one_mul]

theorem commutator_le_centralizer_of_isCyclic {Q : Type*} [Group Q] (A : Subgroup Q)
    [A.Normal] [IsCyclic A] : commutator Q ≤ Subgroup.centralizer (A : Set Q) := by
  let φ : Q →* MulAut A := MulAut.conjNormal (H := A)
  let ψ : Q →* (ZMod (Nat.card A))ˣ := (IsCyclic.mulAutMulEquiv A).toMonoidHom.comp φ
  intro g hg
  have h1 : ψ g = 1 := Group.Abelianization.commutator_le_ker ψ hg
  have h2 : φ g = 1 := (IsCyclic.mulAutMulEquiv A).injective (by simpa [ψ] using h1)
  rw [Subgroup.mem_centralizer_iff]
  intro n hn
  have h3 := congrArg (fun a : MulAut A => ((a ⟨n, hn⟩ : A) : Q)) h2
  simp only [φ, MulAut.conjNormal_apply, MulAut.one_apply] at h3
  calc n * g = (g * n * g⁻¹) * g := by rw [h3]
    _ = g * n := by group

open scoped commutatorElement Pointwise in
theorem commutator_le_of_eq_mul {G : Type*} [Group G] {H A N : Subgroup G}
    (hN : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N) (hAH : A ≤ H)
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hH : ∀ h ∈ H, ∃ a ∈ A, ∃ n ∈ N, h = a * n) :
    ⁅H, H⁆ ≤ N := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨a₁, ha₁, n₁, hn₁, rfl⟩ := hH x hx
  obtain ⟨a₂, ha₂, n₂, hn₂, rfl⟩ := hH y hy
  have hcomm : a₁ * a₂ * a₁⁻¹ = a₂ := by rw [hA a₁ ha₁ a₂ ha₂]; group
  have e : ⁅a₁ * n₁, a₂ * n₂⁆ = (a₁ * (n₁ * (a₂ * (n₂ * n₁⁻¹) * a₂⁻¹)) * a₁⁻¹) *
      ((a₁ * a₂ * a₁⁻¹) * n₂⁻¹ * a₂⁻¹) := by
    rw [commutatorElement_def]
    group
  rw [e, hcomm]
  exact mul_mem (hN a₁ (hAH ha₁) _ (mul_mem hn₁ (hN a₂ (hAH ha₂) _ (mul_mem hn₂ (inv_mem hn₁)))))
    (hN a₂ (hAH ha₂) _ (inv_mem hn₂))

open scoped commutatorElement in
open Subgroup in
theorem commutator_le_of_isCyclic {H : Type*} [Group H] {N : Subgroup H} [N.Normal]
    (hN : IsCyclic (H ⧸ N)) : commutator H ≤ N := by
  rw [_root_.commutator_def, commutator_le]
  intro g₁ _ g₂ _
  have hcomm : (QuotientGroup.mk' N g₁) * QuotientGroup.mk' N g₂ =
      QuotientGroup.mk' N g₂ * QuotientGroup.mk' N g₁ :=
    (IsCyclic.commGroup (α := H ⧸ N)).mul_comm _ _
  have h1 : QuotientGroup.mk' N ⁅g₁, g₂⁆ = 1 := by
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hcomm]
    group
  exact (QuotientGroup.eq_one_iff _).mp h1

theorem commutator_le_of_isCyclic_quotient {P : Type*} [Group P] (C : Subgroup P) [C.Normal]
    [IsCyclic (P ⧸ C)] : commutator P ≤ C := by
  have hcomm : IsMulCommutative (P ⧸ C) := by
    let _ := IsCyclic.commGroup (α := P ⧸ C)
    infer_instance
  have h := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' C)
  rwa [QuotientGroup.ker_mk'] at h

theorem commutator_le_of_le1424 {Γ : Type*} [Group Γ] {X Y N : Subgroup Γ} (hX : X ≤ N)
    (hY : Y ≤ N) : ⁅X, Y⁆ ≤ N := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem (hX ha) (hY hb)) (inv_mem (hX ha))) (inv_mem (hY hb))

theorem commutator_le_of_quotient_comm {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (h : ∀ a b : G ⧸ N, a * b = b * a) : commutator G ≤ N := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [← QuotientGroup.eq_one_iff (N := N)]
  have hab := h (a : G ⧸ N) (b : G ⧸ N)
  simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [hab]
  group

theorem commutator_quotient_eq_top {S : Type} [Group S] (hS : commutator S = ⊤) (N : Subgroup S) [N.Normal] :
    commutator (S ⧸ N) = ⊤ := by
  have hsurj := QuotientGroup.mk'_surjective N
  rw [_root_.commutator_def, ← Subgroup.map_top_of_surjective _ hsurj, ← Subgroup.map_commutator,
    ← _root_.commutator_def, hS]

theorem commutator_range_eq_map {G H : Type} [Group G] [Group H] (f : G →* H) :
    ⁅f.range, f.range⁆ = (commutator G).map f := by
  rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator]
  rfl

theorem commutator_range_of_perfect {G H : Type*} [Group G] [Group H] (φ : G →* H) (hG : commutator G = ⊤) :
    ⁅φ.range, φ.range⁆ = φ.range := by
  rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def, hG]

theorem commutator_self_eq_of_le {M : Type*} [Group M] {H : Subgroup M} (h : H ≤ ⁅H, H⁆) :
    ⁅H, H⁆ = H :=
  le_antisymm (Subgroup.commutator_le.2 fun _ ha _ hb =>
    mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)) h

theorem commutator_subgroupOf_self {Γ : Type*} [Group Γ] {H L : Subgroup Γ} (hLH : L ≤ H)
    (hL : ⁅L, L⁆ = L) : ⁅L.subgroupOf H, L.subgroupOf H⁆ = L.subgroupOf H := by
  apply Subgroup.map_injective H.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hLH, hL]

theorem commute_of_commutator_eq_bot {G : Type*} [Group G] {A B : Subgroup G} (h : ⁅A, B⁆ = ⊥)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) : a * b = b * a :=
  (Subgroup.mem_centralizer_iff.mp (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h ha) b hb).symm

theorem congr_mem_commutator {Q M : Type*} [Group Q] [Group M] (e : Q ≃* M) {τ : MulAut Q}
    (h : τ ∈ commutator (MulAut Q)) : MulAut.congr e τ ∈ commutator (MulAut M) := by
  have : MulAut.congr e τ ∈ (commutator (MulAut Q)).map (MulAut.congr e).toMonoidHom :=
    ⟨_, h, rfl⟩
  rw [commutator_def, Subgroup.map_commutator] at this
  exact Subgroup.commutator_mono le_top le_top this

theorem conj_commutator_mem {G : Type*} [Group G] (O : Subgroup G) {g : G} (hg : g ∈ O) {h : G}
    (hh : h ∈ ⁅O, O⁆) : g * h * g⁻¹ ∈ ⁅O, O⁆ := by
  have h1 : O.map (MulAut.conj g).toMonoidHom = O := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact O.mul_mem (O.mul_mem hg hy) (O.inv_mem hg)
    · intro hx
      exact ⟨g⁻¹ * x * g, O.mul_mem (O.mul_mem (O.inv_mem hg) hx) hg, by simp [mul_assoc]⟩
  have : g * h * g⁻¹ ∈ (⁅O, O⁆ : Subgroup G).map (MulAut.conj g).toMonoidHom := ⟨h, hh, by simp⟩
  rwa [Subgroup.map_commutator, h1] at this

open scoped commutatorElement in
theorem conj_mem_commutator_cv {G : Type} [Group G] {K : Subgroup G} {h : G}
    (hK : ∀ a ∈ K, h * a * h⁻¹ ∈ K) (x : G) (hx : x ∈ ⁅K, K⁆) : h * x * h⁻¹ ∈ ⁅K, K⁆ := by
  have hle : ⁅K, K⁆ ≤ (⁅K, K⁆).comap (MulAut.conj h).toMonoidHom := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [Subgroup.mem_comap]
    change h * ⁅a, b⁆ * h⁻¹ ∈ ⁅K, K⁆
    have e : h * ⁅a, b⁆ * h⁻¹ = ⁅h * a * h⁻¹, h * b * h⁻¹⁆ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact Subgroup.commutator_mem_commutator (hK a ha) (hK b hb)
  exact hle hx

theorem conj_mem_commutator_of_mem_normalizer_D4 {G : Type*} [Group G] {H₁ H₂ : Subgroup G} {g : G}
    (h1 : g ∈ Subgroup.normalizer (H₁ : Set G)) (h2 : g ∈ Subgroup.normalizer (H₂ : Set G))
    {x : G} (hx : x ∈ ⁅H₁, H₂⁆) : g * x * g⁻¹ ∈ ⁅H₁, H₂⁆ := by
  have hmap : (⁅H₁, H₂⁆).map (MulAut.conj g).toMonoidHom ≤ ⁅H₁, H₂⁆ := by
    rw [Subgroup.map_commutator]
    refine Subgroup.commutator_mono ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (Subgroup.mem_normalizer_iff.1 h1 y).1 hy
    · rintro _ ⟨y, hy, rfl⟩
      exact (Subgroup.mem_normalizer_iff.1 h2 y).1 hy
  exact hmap ⟨x, hx, rfl⟩

theorem conj_mem_commutator_self {M : Type*} [Group M] {H : Subgroup M} {n w : M} (hn : n ∈ H)
    (hw : w ∈ ⁅H, H⁆) : n * w * n⁻¹ ∈ ⁅H, H⁆ := by
  have hwH : w ∈ H := Subgroup.commutator_le_self H hw
  have h := mul_mem (Subgroup.commutator_mem_commutator hn hwH) hw
  rwa [commutatorElement_def, inv_mul_cancel_right] at h

theorem d321d_perfect_subgroupOf {G : Type*} [Group G] {P S : Subgroup G} (hP : ⁅P, P⁆ = P)
    (hPS : P ≤ S) : ⁅P.subgroupOf S, P.subgroupOf S⁆ = P.subgroupOf S := by
  apply Subgroup.map_injective S.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hPS, hP]

open scoped Pointwise commutatorElement in
open Subgroup in
theorem derivedCentralizer_le {C : Type*} [Group C] (x : C) :
    ⁅centralizer ({x} : Set C), centralizer ({x} : Set C)⁆ ≤ centralizer ({x} : Set C) :=
  Subgroup.commutator_le.2 fun u hu v hv => by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv)

theorem eq_bot_of_perfect_perm_three {P : Subgroup (Equiv.Perm (Fin 3))} (hP : ⁅P, P⁆ = P) : P = ⊥ := by
  have hA : P ≤ alternatingGroup (Fin 3) := by
    rw [← hP]
    calc ⁅P, P⁆ ≤ commutator (Equiv.Perm (Fin 3)) := Subgroup.commutator_mono le_top le_top
      _ ≤ Equiv.Perm.sign.ker := Group.Abelianization.commutator_le_ker _
      _ = alternatingGroup (Fin 3) := rfl
  have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
    rfl
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : IsCyclic (alternatingGroup (Fin 3)) := isCyclic_of_prime_card hcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := alternatingGroup (Fin 3))
  rw [← hP, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x, hA hx⟩)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨y, hA hy⟩)
  have h1 : (⟨y, hA hy⟩ : alternatingGroup (Fin 3)) * ⟨x, hA hx⟩ =
      ⟨x, hA hx⟩ * ⟨y, hA hy⟩ := by
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  exact congrArg Subtype.val h1

theorem eq_commutator_of_le {G : Type} [Group G] {R : Subgroup G} (h : R ≤ ⁅R, R⁆) :
    ⁅R, R⁆ = R :=
  le_antisymm (Subgroup.commutator_le.mpr fun _ ha _ hb =>
    R.mul_mem (R.mul_mem (R.mul_mem ha hb) (R.inv_mem ha)) (R.inv_mem hb)) h

open scoped commutatorElement in
theorem eq_of_central_aut {Q : Type*} [Group Q] (hQ : commutator Q = ⊤) (α : Q →* Q)
    (h : ∀ q, α q * q⁻¹ ∈ Subgroup.center Q) (q : Q) : α q = q := by
  let c : Q →* Subgroup.center Q :=
    { toFun := fun q => ⟨α q * q⁻¹, h q⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun q r => Subtype.ext (by
        have hz := Subgroup.mem_center_iff.1 (h r)
        show α (q * r) * (q * r)⁻¹ = (α q * q⁻¹) * (α r * r⁻¹)
        calc α (q * r) * (q * r)⁻¹ = (α q * (α r * r⁻¹)) * q⁻¹ := by
              rw [map_mul, mul_inv_rev]; simp only [mul_assoc]
          _ = ((α r * r⁻¹) * α q) * q⁻¹ := by rw [hz (α q)]
          _ = (α r * r⁻¹) * (α q * q⁻¹) := by group
          _ = (α q * q⁻¹) * (α r * r⁻¹) := (hz (α q * q⁻¹)).symm) }
  have hker : ∀ g r : Q, c ⁅g, r⁆ = 1 := fun g r => by
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2
      (Subtype.ext (Subgroup.mem_center_iff.1 (c r).2 (c g)))
  have htop : commutator Q ≤ c.ker :=
    Subgroup.commutator_le.2 fun g _ r _ => MonoidHom.mem_ker.2 (hker g r)
  rw [hQ] at htop
  have hq := MonoidHom.mem_ker.1 (htop (Subgroup.mem_top q))
  exact mul_inv_eq_one.1 (congrArg Subtype.val hq)

theorem eq_of_forall_mul_inv_mem_center {Γ : Type*} [Group Γ] (hperf : commutator Γ = ⊤)
    (ψ : MulAut Γ) (hz : ∀ a : Γ, a * (ψ a)⁻¹ ∈ Subgroup.center Γ) (a : Γ) : ψ a = a := by
  let z : Γ →* Γ :=
    { toFun := fun a => a * (ψ a)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by
        have hb := Subgroup.mem_center_iff.mp (hz b)
        have ha := Subgroup.mem_center_iff.mp (hz a)
        simp only [map_mul, mul_inv_rev]
        calc a * b * ((ψ b)⁻¹ * (ψ a)⁻¹) = a * (b * (ψ b)⁻¹) * (ψ a)⁻¹ := by group
          _ = (b * (ψ b)⁻¹) * a * (ψ a)⁻¹ := by rw [hb a]
          _ = (b * (ψ b)⁻¹) * (a * (ψ a)⁻¹) := by group
          _ = (a * (ψ a)⁻¹) * (b * (ψ b)⁻¹) := ha _ }
  have hzdef : ∀ a, z a = a * (ψ a)⁻¹ := fun _ => rfl
  have hker : (⊤ : Subgroup Γ) ≤ z.ker := by
    rw [← hperf, commutator_def Γ]
    refine Subgroup.commutator_le.mpr fun g₁ _ g₂ _ => ?_
    rw [MonoidHom.mem_ker, commutatorElement_def]
    simp only [map_mul, map_inv]
    have hc : z g₁ * z g₂ = z g₂ * z g₁ := (Subgroup.mem_center_iff.mp (hz g₁) (z g₂)).symm
    rw [hc]
    group
  have h1 := hker (Subgroup.mem_top a)
  rw [MonoidHom.mem_ker, hzdef, mul_inv_eq_one] at h1
  exact h1.symm

theorem eq_one_of_commutator_eq_self {G : Type*} [Group G] {H : Subgroup G} (hH : ⁅H, H⁆ = H)
    {A : Type*} [CommGroup A] (f : H →* A) (x : H) : f x = 1 := by
  have : Group.IsPerfect H := Subgroup.isPerfect_iff.2 hH
  exact Group.Abelianization.commutator_le_ker f Group.IsPerfect.mem_commutator

theorem eq_one_of_commute_inner {Q : Type} [Group Q] (hperf : commutator Q = ⊤) (φ : MulAut Q)
    (h : ∀ q : Q, φ * MulAut.conj q = MulAut.conj q * φ) : φ = 1 := by
  have hc : ∀ q : Q, q⁻¹ * φ q ∈ Subgroup.center Q := by
    intro q
    rw [Subgroup.mem_center_iff]
    intro x
    have h1 := congrArg (fun ψ : MulAut Q => ψ (φ.symm x)) (h q)
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv,
      MulEquiv.apply_symm_apply] at h1
    calc x * (q⁻¹ * φ q) = q⁻¹ * (q * x * q⁻¹) * φ q := by group
      _ = q⁻¹ * (φ q * x * (φ q)⁻¹) * φ q := by rw [h1]
      _ = q⁻¹ * φ q * x := by group
  let f : Q →* ↥(Subgroup.center Q) :=
    { toFun := fun q => ⟨q⁻¹ * φ q, hc q⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        show (a * b)⁻¹ * φ (a * b) = a⁻¹ * φ a * (b⁻¹ * φ b)
        have hca : b⁻¹ * (a⁻¹ * φ a) = a⁻¹ * φ a * b⁻¹ := Subgroup.mem_center_iff.mp (hc a) b⁻¹
        rw [map_mul, mul_inv_rev]
        calc b⁻¹ * a⁻¹ * (φ a * φ b) = b⁻¹ * (a⁻¹ * φ a) * φ b := by group
          _ = a⁻¹ * φ a * b⁻¹ * φ b := by rw [hca]
          _ = a⁻¹ * φ a * (b⁻¹ * φ b) := by group) }
  have hker : commutator Q ≤ f.ker := Group.Abelianization.commutator_le_ker f
  rw [hperf] at hker
  ext q
  have hq : f q = 1 := hker (Subgroup.mem_top q)
  have h1 : q⁻¹ * φ q = 1 := congrArg Subtype.val hq
  rw [MulAut.one_apply]
  calc φ q = q * (q⁻¹ * φ q) := by group
    _ = q := by rw [h1, mul_one]

theorem eq_one_of_mul_inv_mem_center {Q : Type*} [Group Q] (hQ : commutator Q = ⊤) (γ : MulAut Q)
    (h : ∀ x, γ x * x⁻¹ ∈ Subgroup.center Q) : γ = 1 := by
  let φ : Q →* ↥(Subgroup.center Q) :=
    { toFun := fun y => ⟨γ y * y⁻¹, h y⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun y₁ y₂ => by
        apply Subtype.ext
        have hc := Subgroup.mem_center_iff.1 (h y₂) y₁⁻¹
        show γ (y₁ * y₂) * (y₁ * y₂)⁻¹ = γ y₁ * y₁⁻¹ * (γ y₂ * y₂⁻¹)
        calc γ (y₁ * y₂) * (y₁ * y₂)⁻¹ = γ y₁ * (γ y₂ * y₂⁻¹ * y₁⁻¹) := by rw [map_mul]; group
          _ = γ y₁ * (y₁⁻¹ * (γ y₂ * y₂⁻¹)) := by rw [← hc]
          _ = γ y₁ * y₁⁻¹ * (γ y₂ * y₂⁻¹) := by group }
  have hker : commutator Q ≤ φ.ker := Group.Abelianization.commutator_le_ker φ
  rw [hQ] at hker
  ext y
  have h1 : φ y = 1 := hker (Subgroup.mem_top y)
  have h2 : γ y * y⁻¹ = 1 := congrArg Subtype.val h1
  rw [MulAut.one_apply]
  exact mul_inv_eq_one.1 h2

open scoped commutatorElement in
theorem eq_one_of_perfect_of_central_ratio {Q : Type} [Group Q] (hperf : commutator Q = ⊤) (u : MulAut Q)
    (hu : ∀ g : Q, g⁻¹ * u g ∈ Subgroup.center Q) : u = 1 := by
  let z : Q →* Subgroup.center Q :=
    { toFun := fun g => ⟨g⁻¹ * u g, hu g⟩
      map_one' := by
        ext
        simp
      map_mul' := by
        intro a b
        ext
        show (a * b)⁻¹ * u (a * b) = (a⁻¹ * u a) * (b⁻¹ * u b)
        have hc := Subgroup.mem_center_iff.1 (hu a) b⁻¹
        rw [map_mul, mul_inv_rev]
        calc b⁻¹ * a⁻¹ * (u a * u b) = b⁻¹ * (a⁻¹ * u a) * u b := by group
          _ = (a⁻¹ * u a) * b⁻¹ * u b := by rw [hc]
          _ = a⁻¹ * u a * (b⁻¹ * u b) := by group }
  have hker : commutator Q ≤ z.ker := by
    refine Subgroup.commutator_le.2 (fun a _ b _ => ?_)
    rw [MonoidHom.mem_ker]
    have h1 : z ⁅a, b⁆ = ⁅z a, z b⁆ := map_commutatorElement z a b
    rw [h1, commutatorElement_eq_one_iff_mul_comm]
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.1 (z a).2 (z b : Q)).symm
  have hz : ∀ g : Q, z g = 1 := by
    intro g
    have hg : g ∈ z.ker := by
      have : (⊤ : Subgroup Q) ≤ z.ker := by
        rw [← hperf]
        exact hker
      exact this (Subgroup.mem_top g)
    exact (MonoidHom.mem_ker).1 hg
  ext g
  have hg := congrArg Subtype.val (hz g)
  have h1 : g⁻¹ * u g = 1 := by
    simpa [z] using hg
  show u g = g
  calc u g = g * (g⁻¹ * u g) := by group
    _ = g := by rw [h1, mul_one]

theorem equiv_of_centre_bot {Q H : Type*} [Group Q] [Group H]
    (hZ : Subgroup.center Q = ⊥) (e : Q ⧸ Subgroup.center Q ≃* H) : Nonempty (Q ≃* H) :=
  ⟨((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).symm.trans e⟩

theorem excres_commutator_le_ker {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hQ : ∀ a b : Q, a * b = b * a) : commutator G ≤ f.ker := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g₁ _ g₂ _
  rw [MonoidHom.mem_ker, map_commutatorElement]
  exact Commute.commutator_eq (hQ _ _)

theorem exists_mulEquiv_of_center_eq_bot {G : Type*} [Group G] (hz : Subgroup.center G = ⊥) :
    ∃ e : G ≃* (G ⧸ Subgroup.center G), ∀ x : G, e x = (x : G ⧸ Subgroup.center G) :=
  ⟨MulEquiv.ofBijective (QuotientGroup.mk' (Subgroup.center G))
    ⟨(MonoidHom.ker_eq_bot_iff _).1 (by rw [QuotientGroup.ker_mk', hz]),
      QuotientGroup.mk'_surjective _⟩, fun _ => rfl⟩

theorem exists_mul_ne_of_perfect {G : Type*} [Group G] [Nontrivial G] (h : commutator G = ⊤) :
    ∃ a b : G, a * b ≠ b * a := by
  by_contra hc
  push Not at hc
  have : IsMulCommutative G := ⟨⟨hc⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hmem : x ∈ commutator G := h ▸ Subgroup.mem_top x
  rw [commutator_eq_bot G, Subgroup.mem_bot] at hmem
  exact hx hmem

theorem exists_noncomm_of_perfect_sub {G : Type*} [Group G] (S : Subgroup G) (hS : S ≠ ⊥)
    (hperf : ⁅S, S⁆ = S) : ∃ a b : ↥S, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  apply hS
  rw [← hperf, eq_bot_iff]
  refine Subgroup.commutator_le.2 fun a ha b hb => ?_
  have := hcon ⟨a, ha⟩ ⟨b, hb⟩
  have h1 : a * b = b * a := congrArg Subtype.val this
  rw [Subgroup.mem_bot]
  exact commutatorElement_eq_one_iff_mul_comm.2 h1

theorem exists_surjective_ker_eq_center {K X : Type} [Group K] [Group X]
    (e : K ⧸ Subgroup.center K ≃* X) :
    ∃ π : K →* X, Function.Surjective π ∧ π.ker = Subgroup.center K :=
  ⟨e.toMonoidHom.comp (QuotientGroup.mk' _), e.surjective.comp (QuotientGroup.mk'_surjective _),
    by ext x; simp⟩

theorem exists_top_cover {L H : Type*} [Group L] [Group H]
    (e : L ⧸ Subgroup.center L ≃* H) :
    ∃ φ : (⊤ : Subgroup L) →* H, Function.Surjective φ ∧
      φ.ker ≤ Subgroup.center (⊤ : Subgroup L) := by
  refine ⟨e.toMonoidHom.comp ((QuotientGroup.mk' (Subgroup.center L)).comp
    Subgroup.topEquiv.toMonoidHom), ?_, ?_⟩
  · exact e.surjective.comp ((QuotientGroup.mk'_surjective _).comp Subgroup.topEquiv.surjective)
  · intro g hg
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at hg
    rw [Subgroup.mem_center_iff]
    intro h
    exact Subtype.ext (Subgroup.mem_center_iff.1 hg h)

theorem fong_commutator_self_eq_of_top {X : Type*} [Group X] (A : Subgroup X)
    (h : ⁅(⊤ : Subgroup ↥A), (⊤ : Subgroup ↥A)⁆ = ⊤) : ⁅A, A⁆ = A := by
  have h1 := Subgroup.map_commutator (⊤ : Subgroup ↥A) ⊤ A.subtype
  rw [h, Subgroup.map_top, Subgroup.range_subtype] at h1
  exact h1.symm

open Subgroup in
theorem fong_commutator_top_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : ⁅(⊤ : Subgroup A), (⊤ : Subgroup A)⁆ = (⊤ : Subgroup A)) :
    ⁅(⊤ : Subgroup B), (⊤ : Subgroup B)⁆ = (⊤ : Subgroup B) := by
  have h1 := congrArg (Subgroup.map e.toMonoidHom) h
  rw [Subgroup.map_commutator, map_top_of_surjective e.toMonoidHom e.surjective] at h1
  exact h1

theorem hom_eq_of_mk_eq {H Y : Type*} [Group H] [Group Y] (hH : commutator H = ⊤) (f₁ f₂ : H →* Y)
    (h : ∀ s, (QuotientGroup.mk (f₁ s) : Y ⧸ Subgroup.center Y) = QuotientGroup.mk (f₂ s)) :
    f₁ = f₂ := by
  have hc : ∀ s, (f₁ s)⁻¹ * f₂ s ∈ Subgroup.center Y := fun s => QuotientGroup.eq.1 (h s)
  let z : H →* Subgroup.center Y :=
    { toFun := fun s => ⟨(f₁ s)⁻¹ * f₂ s, hc s⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun s t => Subtype.ext (by
        have ha := Subgroup.mem_center_iff.1 (hc s)
        show (f₁ (s * t))⁻¹ * f₂ (s * t) = (f₁ s)⁻¹ * f₂ s * ((f₁ t)⁻¹ * f₂ t)
        rw [map_mul, map_mul]
        calc (f₁ s * f₁ t)⁻¹ * (f₂ s * f₂ t) = (f₁ t)⁻¹ * ((f₁ s)⁻¹ * f₂ s) * f₂ t := by group
          _ = (f₁ s)⁻¹ * f₂ s * (f₁ t)⁻¹ * f₂ t := by rw [ha (f₁ t)⁻¹]
          _ = (f₁ s)⁻¹ * f₂ s * ((f₁ t)⁻¹ * f₂ t) := by group) }
  have hker : commutator H ≤ z.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (Subgroup.mem_center_iff.1 (z b).2 (z a : Y))
  ext s
  have hs : z s = 1 := by
    have : s ∈ z.ker := hker (hH ▸ Subgroup.mem_top s)
    exact this
  have h1 : (f₁ s)⁻¹ * f₂ s = 1 := congrArg Subtype.val hs
  exact (inv_mul_eq_one.1 h1)

theorem i2_commute_of_bot {Y' : Type} [Group Y'] {A B : Subgroup Y'} (h : ⁅A, B⁆ = ⊥) :
    ∀ a ∈ A, ∀ b ∈ B, Commute a b := by
  intro a ha b hb
  rw [← commutatorElement_eq_one_iff_commute]
  have hm := Subgroup.commutator_mem_commutator ha hb
  rw [h, Subgroup.mem_bot] at hm
  exact hm

theorem ka_commutator_top_of_perfect {M : Type*} [Group M] (K : Subgroup M) (h : ⁅K, K⁆ = K) :
    commutator ↥K = ⊤ :=
  (Subgroup.isPerfect_iff.mpr h).commutator_eq_top

theorem ka_orth_perfect_map {A B : Type} [Group A] [Group B] (φ : A →* B) {S : Subgroup A}
    (hS : ⁅S, S⁆ = S) : ⁅S.map φ, S.map φ⁆ = S.map φ := by
  rw [← Subgroup.map_commutator, hS]

theorem ker_comp_mk'_center {L X : Type*} [Group L] [Group X]
    (e : L ⧸ Subgroup.center L ≃* X) :
    (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center L))).ker = Subgroup.center L := by
  rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']

theorem le_center_of_isCyclic {G : Type*} [Group G] (hG : commutator G = ⊤) {K : Subgroup G}
    [K.Normal] [IsCyclic K] : K ≤ Subgroup.center G := by
  let φ : G →* MulAut K := MulAut.conjNormal
  have hcomm : ∀ α β : MulAut K, α * β = β * α := by
    intro α β
    obtain ⟨m, hm⟩ := MonoidHom.map_cyclic α.toMonoidHom
    obtain ⟨n, hn⟩ := MonoidHom.map_cyclic β.toMonoidHom
    refine MulEquiv.ext fun k => ?_
    change α (β k) = β (α k)
    have e1 : α (β k) = (k ^ n) ^ m := by
      rw [show β k = k ^ n from hn k, show α (k ^ n) = (k ^ n) ^ m from hm (k ^ n)]
    have e2 : β (α k) = (k ^ m) ^ n := by
      rw [show α k = k ^ m from hm k, show β (k ^ m) = (k ^ m) ^ n from hn (k ^ m)]
    rw [e1, e2, ← zpow_mul, ← zpow_mul, mul_comm]
  have hker : commutator G ≤ φ.ker := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def, hcomm (φ a) (φ b),
      mul_inv_cancel_right, mul_inv_cancel]
  intro k hk
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ φ.ker := hker (hG ▸ Subgroup.mem_top g)
  rw [MonoidHom.mem_ker] at hg
  have := congrArg (fun α : MulAut K => ((α ⟨k, hk⟩ : K) : G)) hg
  simp only [φ, MulAut.conjNormal_apply, MulAut.one_apply] at this
  calc g * k = g * k * g⁻¹ * g := by group
    _ = k * g := by rw [this]

theorem le_commutator_of_commutator_eq_top {G : Type*} [Group G] {H : Subgroup G}
    (h : commutator ↥H = ⊤) : H ≤ ⁅H, H⁆ := by
  have h1 : ⁅H, H⁆ = H := Subgroup.isPerfect_iff.mp (Group.isPerfect_def.mpr h)
  exact h1.ge

open scoped commutatorElement in
open Subgroup in
theorem le_normalizer_commutator_self {G : Type*} [Group G] (C : Subgroup G) :
    C ≤ normalizer ((⁅C, C⁆ : Subgroup G) : Set G) := by
  intro c hc
  have hC : C.map (MulAut.conj c) = C :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hc)
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_commutator, hC]

theorem map_commutator_centralizer_conj {G : Type*} [Group G] (h w : G) :
    (⁅Subgroup.centralizer ({w} : Set G), Subgroup.centralizer ({w} : Set G)⁆).map
        (MulAut.conj h).toMonoidHom =
      ⁅Subgroup.centralizer ({h * w * h⁻¹} : Set G),
        Subgroup.centralizer ({h * w * h⁻¹} : Set G)⁆ := by
  have hc : (Subgroup.centralizer ({w} : Set G)).map (MulAut.conj h).toMonoidHom =
      Subgroup.centralizer ({h * w * h⁻¹} : Set G) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Subgroup.centralizer ({w} : Set G) := hx
      rw [Subgroup.mem_centralizer_iff] at hx'
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have := hx' w rfl
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      calc h * w * h⁻¹ * (h * x * h⁻¹) = h * (w * x) * h⁻¹ := by group
        _ = h * (x * w) * h⁻¹ := by rw [this]
        _ = h * x * h⁻¹ * (h * w * h⁻¹) := by group
    · intro hy
      refine ⟨h⁻¹ * y * h, ?_, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
      show h⁻¹ * y * h ∈ Subgroup.centralizer ({w} : Set G)
      rw [Subgroup.mem_centralizer_iff]
      rw [Subgroup.mem_centralizer_iff] at hy
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      have := hy (h * w * h⁻¹) rfl
      have h2 : w * (h⁻¹ * y * h) = (h⁻¹ * y * h) * w := by
        calc w * (h⁻¹ * y * h) = h⁻¹ * ((h * w * h⁻¹) * y) * h := by group
          _ = h⁻¹ * (y * (h * w * h⁻¹)) * h := by rw [this]
          _ = (h⁻¹ * y * h) * w := by group
      exact h2
  rw [Subgroup.map_commutator, hc]

theorem map_commutator_equiv {G S : Type*} [Group G] [Group S] (f : G ≃* S) :
    (commutator G).map (↑f) = commutator S := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr f.surjective, commutator_def]

theorem map_commutator_top {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) : (commutator G).map f = commutator H := by
  rw [commutator_def, commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ hf]

theorem map_mem_commutator {H K : Type*} [Group H] [Group K] (f : H →* K) {x : H}
    (hx : x ∈ commutator H) : f x ∈ commutator K := by
  have h : f x ∈ (commutator H).map f := ⟨x, hx, rfl⟩
  rw [commutator_def, Subgroup.map_commutator] at h
  exact Subgroup.commutator_mono le_top le_top h

theorem map_perfect {G H : Type*} [Group G] [Group H] (f : G →* H) {P : Subgroup G}
    (hP : ⁅P, P⁆ = P) : ⁅P.map f, P.map f⁆ = P.map f := by
  rw [← Subgroup.map_commutator, hP]

open scoped commutatorElement in
open Subgroup in
theorem mem_center_of_commutator_mem_center_of_perfect {K : Type*} [Group K]
    (hK : ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ = ⊤) {g : K}
    (h : ∀ y : K, ⁅g, y⁆ ∈ Subgroup.center K) : g ∈ Subgroup.center K := by
  have hg2 : g ∈ Subgroup.upperCentralSeries K 2 := by
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    intro y
    rw [Subgroup.upperCentralSeries_one]
    exact h y
  have hz : ⁅zpowers g, (⊤ : Subgroup K)⁆ ≤ center K := by
    rw [Subgroup.commutator_le]
    intro x hx y _
    have hx2 : x ∈ Subgroup.upperCentralSeries K 2 := (Subgroup.zpowers_le.mpr hg2) hx
    have hxy := (Subgroup.mem_upperCentralSeries_succ_iff.mp hx2) y
    rwa [Subgroup.upperCentralSeries_one] at hxy
  have h2 : ⁅⁅zpowers g, (⊤ : Subgroup K)⁆, (⊤ : Subgroup K)⁆ = ⊥ := by
    apply le_bot_iff.mp
    calc ⁅⁅zpowers g, (⊤ : Subgroup K)⁆, (⊤ : Subgroup K)⁆ ≤ ⁅center K, (⊤ : Subgroup K)⁆ :=
          Subgroup.commutator_mono_left hz
      _ = ⊥ := Subgroup.commutator_center_left _
  have h1 : ⁅⁅(⊤ : Subgroup K), zpowers g⁆, (⊤ : Subgroup K)⁆ = ⊥ := by
    rw [Subgroup.commutator_comm (⊤ : Subgroup K) (zpowers g)]
    exact h2
  have h3 : ⁅⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆, zpowers g⁆ = ⊥ :=
    Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
  rw [hK] at h3
  exact (Subgroup.commutator_top_left_eq_bot_iff_le_center.mp h3) (Subgroup.mem_zpowers g)

theorem mem_centralizer_of_commutator_eq_bot {G : Type} [Group G] {J N : Subgroup G}
    (hN : ⁅J, N⁆ = ⊥) {b : G} (hb : b ∈ N) : b ∈ Subgroup.centralizer (J : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro a ha
  have h1 := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hN ha
  exact ((Subgroup.mem_centralizer_iff.mp h1) b hb).symm

theorem mem_commutator_centralizer_of_isConj {Y : Type*} [Group Y] {w r : Y} (h : IsConj w r)
    (hr : r ∈ ⁅Subgroup.centralizer ({r} : Set Y), Subgroup.centralizer ({r} : Set Y)⁆) :
    w ∈ ⁅Subgroup.centralizer ({w} : Set Y), Subgroup.centralizer ({w} : Set Y)⁆ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have hw : w = c⁻¹ * r * c := by rw [← hc]; group
  set f : Y →* Y := (MulAut.conj c⁻¹).toMonoidHom with hf
  have hfr : f r = w := by
    show c⁻¹ * r * c⁻¹⁻¹ = w
    rw [hw]
    group
  have hmap : (Subgroup.centralizer ({r} : Set Y)).map f ≤ Subgroup.centralizer ({w} : Set Y) := by
    rintro _ ⟨y, hy, rfl⟩
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    have hy' : y * r = r * y := Subgroup.mem_centralizer_singleton_iff.1 hy
    show c⁻¹ * y * c⁻¹⁻¹ * w = w * (c⁻¹ * y * c⁻¹⁻¹)
    calc c⁻¹ * y * c⁻¹⁻¹ * w = c⁻¹ * (y * r) * c := by rw [hw]; group
      _ = c⁻¹ * (r * y) * c := by rw [hy']
      _ = w * (c⁻¹ * y * c⁻¹⁻¹) := by rw [hw]; group
  have h2 := Subgroup.mem_map_of_mem f hr
  rw [hfr, Subgroup.map_commutator] at h2
  exact Subgroup.commutator_mono hmap hmap h2

theorem mem_commutator_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) {x : G} :
    e x ∈ commutator H ↔ x ∈ commutator G := by
  have h1 : (commutator G).map e.toMonoidHom = commutator H := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective,
      ← commutator_def]
  rw [← h1]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := e.injective hyx
    rwa [this] at hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem mem_commutator_iff_of_mulEquiv {A B : Type*} [Group A] [Group B] (ψ : A ≃* B) (x : A) :
    ψ x ∈ commutator B ↔ x ∈ commutator A := by
  have hmap : (commutator A).map ψ.toMonoidHom = commutator B := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr ψ.surjective, commutator_def]
  rw [← hmap]
  exact Subgroup.mem_map_iff_mem ψ.injective

theorem mem_commutator_of_mem {G : Type*} [Group G] {L : Subgroup G} {c : G} (hc : c ∈ ⁅L, L⁆) :
    ∃ hcL : c ∈ L, (⟨c, hcL⟩ : L) ∈ commutator L := by
  have h1 : (commutator L).map L.subtype = ⁅L, L⁆ := by
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [← h1] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  exact ⟨c₀.2, hc₀⟩

theorem mem_commutator_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (E : X ≃* Y) {x : X}
    (h : E x ∈ commutator Y) : x ∈ commutator X := by
  rw [commutator_def, ← Subgroup.map_top_of_surjective E.toMonoidHom E.surjective,
    ← Subgroup.map_commutator] at h
  obtain ⟨y, hy, hxy⟩ := h
  rwa [E.injective hxy] at hy

theorem mem_commutator_top_iff {G : Type*} [Group G] {S : Subgroup G} (b : S) :
    b ∈ commutator S ↔ (b : G) ∈ ⁅S, S⁆ := by
  rw [← Subgroup.map_subtype_commutator]
  constructor
  · intro hb
    exact ⟨b, hb, rfl⟩
  · rintro ⟨c, hc, hcb⟩
    rwa [← Subtype.ext hcb]

theorem mem_normalizer_commutator_self {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (H : Set G)) :
    g ∈ Subgroup.normalizer ((⁅H, H⁆ : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hg ⊢
  rw [Subgroup.map_commutator, hg]

open Subgroup in
theorem mk'_mem_center {A : Type} [Group A] (N : Subgroup A) [N.Normal] {a : A}
    (ha : a ∈ center A) : QuotientGroup.mk' N a ∈ center (A ⧸ N) := by
  rw [Subgroup.mem_center_iff]
  intro q
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N q
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp ha b]

theorem mk_eq_of_mul_inv_mem_center {G : Type*} [Group G] {g h : G}
    (hgh : g * h⁻¹ ∈ Subgroup.center G) : (g : G ⧸ Subgroup.center G) = h := by
  rw [QuotientGroup.eq]
  have h1 : h * g⁻¹ ∈ Subgroup.center G := by simpa using inv_mem hgh
  exact (Subgroup.Normal.mem_comm_iff inferInstance).mp h1

theorem mulAut_eq_of_mem_center {N : Type*} [Group N] (hperf : commutator N = ⊤)
    {φ ψ : MulAut N} (h : ∀ x : N, (ψ x)⁻¹ * φ x ∈ Subgroup.center N) : φ = ψ := by
  let f : N →* Subgroup.center N :=
    { toFun := fun x => ⟨(ψ x)⁻¹ * φ x, h x⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun x y => by
        apply Subtype.ext
        show (ψ (x * y))⁻¹ * φ (x * y) = ((ψ x)⁻¹ * φ x) * ((ψ y)⁻¹ * φ y)
        have hc := Subgroup.mem_center_iff.1 (h x) (ψ y)⁻¹
        rw [map_mul, map_mul, mul_inv_rev]
        calc (ψ y)⁻¹ * (ψ x)⁻¹ * (φ x * φ y)
            = (ψ y)⁻¹ * ((ψ x)⁻¹ * φ x) * φ y := by simp only [mul_assoc]
          _ = ((ψ x)⁻¹ * φ x) * (ψ y)⁻¹ * φ y := by rw [hc]
          _ = ((ψ x)⁻¹ * φ x) * ((ψ y)⁻¹ * φ y) := by simp only [mul_assoc] }
  have hker : commutator N ≤ f.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2
      (Subtype.ext (Subgroup.mem_center_iff.1 (f b).2 (f a : N)))
  rw [hperf] at hker
  ext x
  have h1 : f x = 1 := hker (Subgroup.mem_top x)
  have h2 : (ψ x)⁻¹ * φ x = 1 := congrArg Subtype.val h1
  exact (inv_mul_eq_one.1 h2).symm

theorem mulAut_eq_one_of_central_quotient {M : Type} [Group M] (hM : commutator M = ⊤) {Z₀ : Subgroup M}
    (hZ : Z₀ ≤ Subgroup.center M) (α : MulAut M) (h : ∀ m : M, m⁻¹ * α m ∈ Z₀) : α = 1 := by
  have hcen : ∀ y ∈ Z₀, ∀ g : M, g * y = y * g := fun y hy g =>
    Subgroup.mem_center_iff.mp (hZ hy) g
  let : CommGroup Z₀ :=
    { (inferInstance : Group Z₀) with mul_comm := fun x y => Subtype.ext (hcen y y.2 x) }
  let f : M →* Z₀ :=
    { toFun := fun m => ⟨m⁻¹ * α m, h m⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun l m => Subtype.ext (by
        show (l * m)⁻¹ * α (l * m) = l⁻¹ * α l * (m⁻¹ * α m)
        have hc := hcen _ (h l) m⁻¹
        calc (l * m)⁻¹ * α (l * m) = m⁻¹ * (l⁻¹ * α l) * α m := by rw [map_mul]; group
          _ = (l⁻¹ * α l) * m⁻¹ * α m := by rw [hc]
          _ = l⁻¹ * α l * (m⁻¹ * α m) := by group) }
  have hf : ∀ l, f l = 1 := fun l =>
    Group.Abelianization.commutator_le_ker f (by rw [hM]; exact Subgroup.mem_top l)
  ext l
  have h1 : l⁻¹ * α l = 1 := congrArg Subtype.val (hf l)
  exact (inv_mul_eq_one.mp h1).symm

theorem mulEquiv_commutator {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    Nonempty (_root_.commutator A ≃* _root_.commutator B) := by
  refine ⟨(MulEquiv.subgroupMap e (_root_.commutator A)).trans (MulEquiv.subgroupCongr ?_)⟩
  rw [commutator_def A, commutator_def B, Subgroup.map_commutator, Subgroup.map_equiv_top]

theorem nk_hom_comm_trivial {G A : Type} [Group G] [CommGroup A]
    (hperf : _root_.commutator G = ⊤) (f : G →* A) (g : G) : f g = 1 := by
  have hle : _root_.commutator G ≤ f.ker := Group.Abelianization.commutator_le_ker f
  rw [hperf] at hle
  exact MonoidHom.mem_ker.mp (hle (Subgroup.mem_top g))

theorem nonempty_centerQuot_equiv_of_surjective {G A : Type*} [Group G] [Group A] (ψ : G →* A)
    (hψ : Function.Surjective ψ) (hker : ψ.ker ≤ Subgroup.center G)
    (hA : Subgroup.center A = ⊥) : Nonempty ((G ⧸ Subgroup.center G) ≃* A) := by
  have hZ : Subgroup.center G ≤ ψ.ker := by
    intro z hz
    rw [MonoidHom.mem_ker]
    have h1 : ψ z ∈ Subgroup.center A := by
      rw [Subgroup.mem_center_iff]
      intro a
      obtain ⟨g, rfl⟩ := hψ a
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hz) g]
    rw [hA] at h1
    exact Subgroup.mem_bot.1 h1
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (le_antisymm hZ hker)).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ)⟩

open Subgroup in
theorem nonempty_center_quot_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nonempty ((A ⧸ center A) ≃* (B ⧸ center B)) :=
  ⟨QuotientGroup.congr (Subgroup.center A) (Subgroup.center B) e
    (Subgroup.map_center_eq e)⟩

theorem nonempty_commutator_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nonempty (↥(commutator G) ≃* ↥(commutator H)) := by
  refine ⟨(e.subgroupMap (commutator G)).trans (MulEquiv.subgroupCongr ?_)⟩
  rw [commutator_def, commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ e.surjective]

theorem nonempty_equiv_centerQuot {G : Type*} [Group G] (h : Subgroup.center G = ⊥) :
    Nonempty (G ≃* G ⧸ Subgroup.center G) :=
  ⟨(QuotientGroup.quotientBot).symm.trans (QuotientGroup.quotientMulEquivOfEq h.symm)⟩

theorem nonempty_mulEquiv_quot_center {X : Type} [Group X] (h : Subgroup.center X = ⊥) :
    Nonempty (X ≃* X ⧸ Subgroup.center X) :=
  ⟨QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq h.symm)⟩

theorem nonempty_quotientCenter_equiv {X M : Type*} [Group X] [Group M] (e : X ≃* M)
    (hM : Subgroup.center M = ⊥) : Nonempty (X ⧸ Subgroup.center X ≃* M) := by
  have hX : Subgroup.center X = ⊥ := by
    have h := Subgroup.map_center_eq e
    rw [hM] at h
    exact (Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp h
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hX).trans QuotientGroup.quotientBot).trans e⟩

theorem normal_commutator_subgroupOf {G : Type*} [Group G] (D : Subgroup G) :
    (⁅D, D⁆.subgroupOf D).Normal := by
  have h : (⁅D, D⁆.subgroupOf D) = commutator D := by
    rw [← Subgroup.map_subtype_commutator]
    exact Subgroup.comap_map_eq_self_of_injective D.subtype_injective _
  rw [h]
  infer_instance

open scoped commutatorElement in
theorem normal_of_commutator_le {G : Type*} [Group G] {H : Subgroup G}
    (h : commutator G ≤ H) : H.Normal :=
  ⟨fun n hn g => by
    have h1 : ⁅g, n⁆ ∈ H :=
      h (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top n))
    have h2 : g * n * g⁻¹ = ⁅g, n⁆ * n := by simp [commutatorElement_def]
    rw [h2]
    exact H.mul_mem h1 hn⟩

open scoped commutatorElement in
theorem normalizer_commutator_of_normalizes {G : Type} [Group G] {T B : Subgroup G}
    (hBT : B ≤ Subgroup.normalizer (T : Set G)) :
    B ≤ Subgroup.normalizer ((⁅T, B⁆ : Subgroup G) : Set G) := by
  have key : ∀ b ∈ B, ∀ x ∈ (⁅T, B⁆ : Subgroup G), b * x * b⁻¹ ∈ (⁅T, B⁆ : Subgroup G) := by
    intro b hb x hx
    have hle : (⁅T, B⁆ : Subgroup G) ≤ (⁅T, B⁆ : Subgroup G).comap (MulAut.conj b).toMonoidHom := by
      refine Subgroup.commutator_le.2 fun t ht c hc => ?_
      show (MulAut.conj b) ⁅t, c⁆ ∈ (⁅T, B⁆ : Subgroup G)
      have : (MulAut.conj b) ⁅t, c⁆ = ⁅b * t * b⁻¹, b * c * b⁻¹⁆ := by
        simp [MulAut.conj_apply, commutatorElement_def]
        group
      rw [this]
      exact Subgroup.commutator_mem_commutator
        ((Subgroup.mem_normalizer_iff.1 (hBT hb) t).1 ht)
        (B.mul_mem (B.mul_mem hb hc) (B.inv_mem hb))
    exact hle hx
  intro b hb
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key b hb x, fun h => ?_⟩
  have := key b⁻¹ (B.inv_mem hb) _ h
  simpa [mul_assoc] using this

open Subgroup in
theorem perfect_commutator_cyclic_normal {M : Type*} [Group M] {P N : Subgroup M}
    [N.Normal] [IsCyclic N] (hP : ⁅P, P⁆ = P) : ⁅P, N⁆ = ⊥ := by
  have hperf : Group.IsPerfect P := Subgroup.isPerfect_iff.mpr hP
  let φ : P →* MulAut N := (MulAut.conjNormal (H := N)).comp P.subtype
  let ψ : P →* (ZMod (Nat.card N))ˣ := (IsCyclic.mulAutMulEquiv N).toMonoidHom.comp φ
  have hker : (⊤ : Subgroup P) ≤ ψ.ker := by
    rw [← hperf.commutator_eq_top]
    exact Group.Abelianization.commutator_le_ker ψ
  rw [commutator_eq_bot_iff_le_centralizer]
  intro g hg
  rw [mem_centralizer_iff]
  intro n hn
  have h1 : ψ ⟨g, hg⟩ = 1 := hker (mem_top _)
  have h2 : φ ⟨g, hg⟩ = 1 := (IsCyclic.mulAutMulEquiv N).injective (by simpa [ψ] using h1)
  have h3 := congrArg (fun a : MulAut N => ((a ⟨n, hn⟩ : N) : M)) h2
  simp only [φ, MonoidHom.comp_apply, coe_subtype, MulAut.conjNormal_apply, MulAut.one_apply] at h3
  calc n * g = (g * n * g⁻¹) * g := by rw [h3]
    _ = g * n := by group

theorem perfect_map_of_surjective {Q R : Type} [Group Q] [Group R] (f : Q →* R)
    (hf : Function.Surjective f) (hQ : ⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ = ⊤) :
    ⁅(⊤ : Subgroup R), (⊤ : Subgroup R)⁆ = ⊤ := by
  have h := Subgroup.map_commutator (⊤ : Subgroup Q) (⊤ : Subgroup Q) f
  rw [hQ, Subgroup.map_top_of_surjective f hf] at h
  exact h.symm

theorem perfect_subgroupOf {G : Type*} [Group G] {X K : Subgroup G} (hXK : X ≤ K)
    (hperf : ⁅X, X⁆ = X) : ⁅X.subgroupOf K, X.subgroupOf K⁆ = X.subgroupOf K := by
  apply Subgroup.map_injective K.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_of_le_left hXK, hperf]

theorem perfect_top_of_commutator_eq {Γ : Type} [Group Γ] (W : Subgroup Γ)
    (h : ⁅W, W⁆ = W) : ⁅(⊤ : Subgroup W), (⊤ : Subgroup W)⁆ = ⊤ := by
  apply Subgroup.map_injective (f := W.subtype) W.subtype_injective
  rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, h]

theorem perfect_top_subgroup {Q : Type} [Group Q] {K : Subgroup Q} (hK : ⁅K, K⁆ = K) :
    ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ = ⊤ := by
  have h1 : Subgroup.map K.subtype (⊤ : Subgroup K) = K := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  refine Subgroup.map_injective (f := K.subtype) K.subtype_injective ?_
  rw [Subgroup.map_commutator, h1, hK]

theorem quotientCenter_map_equiv {G H : Type*} [Group G] [Group H] (Ψ : G ≃* H)
    (K : Subgroup G) :
    Nonempty (K ⧸ Subgroup.center K ≃*
      K.map Ψ.toMonoidHom ⧸ Subgroup.center (K.map Ψ.toMonoidHom)) :=
  ⟨QuotientGroup.congr _ _ (K.equivMapOfInjective Ψ.toMonoidHom Ψ.injective)
    (Subgroup.map_center_eq (K.equivMapOfInjective Ψ.toMonoidHom Ψ.injective))⟩

theorem range_perfect_of_perfect {M H : Type*} [Group M] [Group H] {P : Subgroup M}
    (hP : ⁅P, P⁆ = P) (s : P →* H) : ⁅s.range, s.range⁆ = s.range := by
  have : Group.IsPerfect P := Subgroup.isPerfect_iff.mpr hP
  rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def,
    Group.IsPerfect.commutator_eq_top]

theorem sd_commutator_self_le {A : Type} [Group A] (K : Subgroup A) : ⁅K, K⁆ ≤ K :=
  Subgroup.commutator_le.2 fun _ ha _ hb => K.mul_mem (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)) (K.inv_mem hb)

theorem simpleFactors_exists_noncomm {A : Type} [Group A] [Nontrivial A] (hp : commutator A = ⊤) :
    ∃ a b : A, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  have : IsMulCommutative A := ⟨⟨fun a b => hcon a b⟩⟩
  have h1 : commutator A = ⊥ := (commutator_eq_bot_iff A).2 inferInstance
  rw [hp] at h1
  exact top_ne_bot h1

theorem sk_map_commutator {R R' : Type*} [Group R] [Group R'] (e : R ≃* R') :
    (commutator R).map e.toMonoidHom = commutator R' := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr e.surjective, _root_.commutator_def]

theorem subgroupOf_commutator_self {G : Type*} [Group G] (H : Subgroup G) :
    ⁅H, H⁆.subgroupOf H = commutator H := by
  rw [← Subgroup.map_subtype_commutator]
  exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective _

theorem top_perfect {G : Type*} [Group G] {X : Subgroup G}
    (hXp : ⁅X, X⁆ = X) : ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ = ⊤ := by
  apply Subgroup.map_injective X.subtype_injective
  rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hXp]

theorem typeU_perfect_subgroupOf {H : Type*} [Group H] {Y A : Subgroup H} (hA : A ≤ Y)
    (hAp : A ≤ ⁅A, A⁆) : A.subgroupOf Y ≤ ⁅A.subgroupOf Y, A.subgroupOf Y⁆ := by
  apply (Subgroup.map_le_map_iff_of_injective Y.subtype_injective).mp
  rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hA]
  exact hAp

section

open Subgroup
variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem commutator_eq_closure_conj_comm (H₁ H₂ : Subgroup G) :
    ⁅H₁, H₂⁆ = closure {g | ∃ a ∈ H₁, ∃ b ∈ H₂, a⁻¹ * b⁻¹ * a * b = g} := by
  rw [Subgroup.commutator_def]
  congr 1
  ext g
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, by group⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, by group⟩

theorem commutator_zpowers_le_of_mem_normalizer {Q₀ : Subgroup G} {x : G} (hx : x ∈ normalizer (Q₀ : Set G)) :
    ⁅Q₀, zpowers x⁆ ≤ Q₀ :=
  le_normalizer_iff_commutator_le_left.1 (zpowers_le.2 hx)

end

section

open Subgroup
variable {G : Type*} [Group G] {P : Subgroup G}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem conj_mem_commutator_of_mem_normalizer {g : G}
    (hg : g ∈ normalizer (P : Set G)) {z : G} (hz : z ∈ ⁅P, P⁆) : g * z * g⁻¹ ∈ ⁅P, P⁆ := by
  have hP : P.map (MulAut.conj g : G →* G) = P := Subgroup.mem_normalizer_iff_map_conj_eq.1 hg
  have hmap : (⁅P, P⁆).map (MulAut.conj g : G →* G) = ⁅P, P⁆ := by
    rw [Subgroup.map_commutator, hP]
  exact hmap ▸ ⟨z, hz, rfl⟩

end

section

open Subgroup
variable {G : Type} [Group G]

theorem commutator_zpowers_eq_bot_of_le {K : Subgroup G} {x : G}
    (h : K ≤ centralizer ({x} : Set G)) : ⁅K, zpowers x⁆ = ⊥ := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.zpowers_eq_closure,
    Subgroup.centralizer_closure]
  exact h

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem subgroupOf_perfect {K I : Subgroup G} (hKI : K ≤ I) (hperf : ⁅K, K⁆ = K) :
    ⁅K.subgroupOf I, K.subgroupOf I⁆ = K.subgroupOf I := by
  apply map_injective I.subtype_injective
  rw [map_commutator, map_subgroupOf_eq_of_le hKI, hperf]

end

section

open Subgroup
variable {Q : Type} [Group Q]

theorem ker_quotientMap {S : Type*} [Group S] (e : Q ⧸ center Q ≃* S) :
    (e.toMonoidHom.comp (QuotientGroup.mk' (center Q))).ker = center Q := by
  ext y
  rw [MonoidHom.mem_ker]
  change e (QuotientGroup.mk y) = 1 ↔ _
  rw [map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]

end

section

open Subgroup
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
theorem injective_subgroupMap_mk {X : Subgroup Q} (hXZ : X ⊓ center Q = ⊥) :
    Function.Injective ((QuotientGroup.mk' (center Q)).subgroupMap X) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  have h1 : QuotientGroup.mk' (center Q) (a : Q) = 1 := congrArg Subtype.val ha
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  have ha' : (a : Q) ∈ X ⊓ center Q := ⟨a.2, h1⟩
  rw [hXZ, mem_bot] at ha'
  exact Subtype.ext ha'

end

section

open Subgroup
variable {X : Type*} [Group X]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem map_commutator_mk (D : Subgroup X) [D.Normal] :
    (commutator X).map (QuotientGroup.mk' D) = commutator (X ⧸ D) := by
  rw [map_commutator_eq, MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective D),
    commutator_def]

end

section

open Subgroup
variable {Y : Type} [Group Y] [Finite Y] {Γ : Subgroup Y}

omit [Finite Y] in
theorem map_ne_top_of_centralizer_le {L : Subgroup Y} [L.Normal]
    (hΓ : Γ ≠ ⊤) (hC : centralizer (L : Set Y) ≤ Γ) :
    Γ.map (QuotientGroup.mk' (centralizer (L : Set Y))) ≠ ⊤ := by
  intro htop
  apply hΓ
  have hcomap := Subgroup.comap_map_eq (QuotientGroup.mk' (centralizer (L : Set Y))) Γ
  rw [htop, Subgroup.comap_top, QuotientGroup.ker_mk', sup_eq_left.mpr hC] at hcomap
  exact hcomap.symm

end

section

open scoped BigOperators Classical Pointwise commutatorElement
variable {G : Type} [Group G]

theorem map_commutator_subtype (H : Subgroup G) : (commutator H).map H.subtype = ⁅H, H⁆ := by
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G]

theorem commutator_top_of_perfect {L : Subgroup G} (h : ⁅L, L⁆ = L) : commutator ↥L = ⊤ := by
  apply Subgroup.map_injective L.subtype_injective
  rw [Subgroup.map_subtype_commutator, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

end

section

open scoped IsMulCommutative commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem le_normalizer_commutator_of {H P Q : Subgroup G} (hHP : H ≤ normalizer (P : Set G))
    (hHQ : H ≤ normalizer (Q : Set G)) : H ≤ normalizer ((⁅P, Q⁆ : Subgroup G) : Set G) := by
  intro h hh
  rw [mem_normalizer_iff_map_conj_eq, map_commutator,
    mem_normalizer_iff_map_conj_eq.mp (hHP hh), mem_normalizer_iff_map_conj_eq.mp (hHQ hh)]

end

section

open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_mem_commutator {U K : Subgroup G} {k u : G} (hk : k ∈ K) (hu : u ∈ U) :
    k * u * k⁻¹ * u⁻¹ ∈ ⁅U, K⁆ := by
  rw [Subgroup.commutator_comm]
  exact Subgroup.commutator_mem_commutator hk hu

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem nb_comm_of_commutator_eq_bot {K K' : Subgroup G} (hcomm : ⁅K, K'⁆ = ⊥) :
    ∀ a ∈ K, ∀ b ∈ K', a * b = b * a := by
  intro a ha b hb
  have := Subgroup.commutator_eq_bot_iff_le_centralizer.1 hcomm ha
  exact (mem_centralizer_iff.1 this b hb).symm

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
theorem commVL_le_VZ {VZ : Subgroup G} (hVZ : ∀ ℓ ∈ L, ∀ x ∈ VZ, ℓ * x * ℓ⁻¹ ∈ VZ) :
    ⁅VZ, L⁆ ≤ VZ := by
  rw [Subgroup.commutator_le]
  intro x hx l hl
  rw [commutatorElement_def]
  have := VZ.mul_mem hx (hVZ l hl x⁻¹ (VZ.inv_mem hx))
  simpa [mul_assoc] using this

end

section

open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

theorem le_normalizer_of_commutator_eq_bot {A B : Subgroup G} (h : ⁅A, B⁆ = ⊥) :
    A ≤ Subgroup.normalizer (B : Set G) := by
  intro a ha
  rw [Subgroup.mem_normalizer_iff]
  intro b
  have hc : ∀ b ∈ B, Commute a b := by
    intro b hb
    have : ⁅a, b⁆ ∈ (⁅A, B⁆ : Subgroup G) := Subgroup.commutator_mem_commutator ha hb
    rw [h, Subgroup.mem_bot] at this
    exact commutatorElement_eq_one_iff_commute.mp this
  constructor
  · intro hb
    rw [show a * b * a⁻¹ = b from by rw [(hc b hb).eq]; group]
    exact hb
  · intro hb
    have hcomm := hc _ hb
    have h2 : a⁻¹ * (a * b * a⁻¹) * a = a * b * a⁻¹ := by
      rw [mul_assoc, ← hcomm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    have hb2 : b = a * b * a⁻¹ := by
      calc b = a⁻¹ * (a * b * a⁻¹) * a := by group
        _ = a * b * a⁻¹ := h2
    rw [hb2]
    exact hb

end

section

open scoped commutatorElement
open Subgroup
variable {C : Type*} {X : Type*} [Group C] [Group X]

theorem map_commutator_comap (q : C →* X) (hq : Function.Surjective q) {W : Subgroup X}
    (hW : ⁅W, W⁆ = W) : (⁅W.comap q, W.comap q⁆).map q = W := by
  rw [map_commutator, map_comap_eq_self_of_surjective hq, hW]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type u} [Group G]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem altMod_commutator_le_of_conj_mem {R' Jh : Subgroup G} (hJR' : ∀ y ∈ Jh, ∀ r ∈ R', y * r * y⁻¹ ∈ R') :
    ⁅R', Jh⁆ ≤ R' := by
  rw [commutator_le]
  intro a ha j hj
  rw [commutatorElement_def]
  have e : a * j * a⁻¹ * j⁻¹ = a * (j * a⁻¹ * j⁻¹) := by group
  rw [e]
  exact mul_mem ha (hJR' j hj a⁻¹ (inv_mem ha))

theorem comm_eq_bot_of_perfect {E Y : Subgroup G} (hE : ⁅E, E⁆ = E)
    (h : ⁅⁅Y, E⁆, E⁆ = ⊥) : ⁅Y, E⁆ = ⊥ := by
  have h1 : ⁅⁅E, Y⁆, E⁆ = ⊥ := by rw [Subgroup.commutator_comm E Y]; exact h
  have h2 := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := E) (H₂ := E) (H₃ := Y) h1 h
  rwa [hE, Subgroup.commutator_comm] at h2

theorem eq_bot_of_perfect_of_comm {P : Subgroup G} (hP : ⁅P, P⁆ = P)
    (hc : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x) : P = ⊥ := by
  rw [← hP, commutator_eq_bot_iff_le_centralizer]
  intro x hx
  rw [mem_centralizer_iff]
  intro y hy
  exact hc y hy x hx

theorem rcs_commutator_subgroupOf {H A C : Subgroup G} (hA : A ≤ H) (hC : C ≤ H) :
    ⁅A.subgroupOf H, C.subgroupOf H⁆ = ⁅A, C⁆.subgroupOf H := by
  apply map_injective H.subtype_injective
  rw [map_commutator, map_subgroupOf_eq_of_le ((commutator_mono hA hC).trans
    (commutator_le_self _)), map_subgroupOf_eq_of_le hA, map_subgroupOf_eq_of_le hC]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem commutator_le_of_le_of_le {X Y K : Subgroup G} (hX : X ≤ K) (hY : Y ≤ K) : ⁅X, Y⁆ ≤ K := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem (hX hx) (hY hy)) (K.inv_mem (hX hx))) (K.inv_mem (hY hy))

theorem elemMod_normalizer_comm {S : Subgroup G} {n : G}
    (hn : n ∈ normalizer (S : Set G)) : n ∈ normalizer ((⁅S, S⁆ : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq] at hn ⊢
  rw [map_commutator, hn]

theorem le_normalizer_of_commutator_eq1521 {K J : Subgroup G} (h : ⁅K, J⁆ = K) :
    J ≤ normalizer (K : Set G) := by
  have key : ∀ j ∈ J, ∀ k ∈ K, j * k * j⁻¹ ∈ K := by
    intro j hj k hk
    have h1 : ⁅j, k⁆ ∈ ⁅K, J⁆ := by
      rw [Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator hj hk
    rw [h] at h1
    have e : j * k * j⁻¹ = ⁅j, k⁆ * k := by rw [commutatorElement_def]; group
    rw [e]
    exact mul_mem h1 hk
  intro j hj
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key j hj x, fun hx => ?_⟩
  have := key j⁻¹ (J.inv_mem hj) _ hx
  simpa [mul_assoc] using this

theorem mul_comm_of_commutator_bot {I₁ I₂ : Subgroup G} (h : ⁅I₁, I₂⁆ = ⊥) :
    ∀ a ∈ I₁, ∀ b ∈ I₂, a * b = b * a := by
  intro a ha b hb
  exact (Subgroup.mem_centralizer_iff.mp
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h ha) b hb).symm

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_le_inf_of_le_normalizer {A B : Subgroup G} (hAB : A ≤ normalizer (B : Set G))
    (hBA : B ≤ normalizer (A : Set G)) : ⁅A, B⁆ ≤ A ⊓ B := by
  rw [commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  refine mem_inf.mpr ⟨?_, ?_⟩
  · rw [show a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) by group]
    exact mul_mem ha ((mem_normalizer_iff.mp (hBA hb) _).mp (inv_mem ha))
  · exact mul_mem ((mem_normalizer_iff.mp (hAB ha) _).mp hb) (inv_mem hb)

omit [Finite G] in
theorem commutator_self_eq_of_perfect {K : Subgroup G} (h : commutator ↥K = ⊤) : ⁅K, K⁆ = K := by
  rw [← Subgroup.map_subtype_commutator, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

omit [Finite G] in
theorem conj_mem_commutator_VL {A B : Subgroup G} {x : G} (hA : ∀ a ∈ A, x * a * x⁻¹ ∈ A)
    (hB : ∀ b ∈ B, x * b * x⁻¹ ∈ B) {l : G} (hl : l ∈ ⁅A, B⁆) : x * l * x⁻¹ ∈ ⁅A, B⁆ := by
  let f : G →* G := (MulAut.conj x).toMonoidHom
  have h1 : f l ∈ (⁅A, B⁆).map f := Subgroup.mem_map_of_mem f hl
  rw [Subgroup.map_commutator] at h1
  have hAf : A.map f ≤ A := by
    rintro _ ⟨a, ha, rfl⟩
    exact hA a ha
  have hBf : B.map f ≤ B := by
    rintro _ ⟨b, hb, rfl⟩
    exact hB b hb
  exact Subgroup.commutator_mono hAf hBf h1

omit [Finite G] in
theorem conj_mem_commutator_of_normalizer {A B : Subgroup G} {g : G}
    (hA : g ∈ normalizer (A : Set G)) (hB : g ∈ normalizer (B : Set G)) {x : G}
    (hx : x ∈ ⁅A, B⁆) : g * x * g⁻¹ ∈ ⁅A, B⁆ := by
  have hle : ⁅A, B⁆ ≤ ⁅A, B⁆.comap (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    change g * ⁅a, b⁆ * g⁻¹ ∈ ⁅A, B⁆
    have e : g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact Subgroup.commutator_mem_commutator ((mem_normalizer_iff.mp hA a).mp ha)
      ((mem_normalizer_iff.mp hB b).mp hb)
  exact hle hx

omit [Finite G] in
theorem q15_mem_normalizer_commutator {Q : Subgroup G} {ρ g : G}
    (hQ : g ∈ normalizer (Q : Set G)) (hρ : g ∈ normalizer ((zpowers ρ : Subgroup G) : Set G)) :
    g ∈ normalizer ((⁅Q, zpowers ρ⁆ : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hQ hρ ⊢
  rw [Subgroup.map_commutator Q (zpowers ρ) (↑(MulAut.conj g) : G →* G), hQ, hρ]

end

section

open scoped commutatorElement
open Subgroup
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem normalizer_le_normalizer_commutator (H : Subgroup K) :
    normalizer (H : Set K) ≤ normalizer ((⁅H, H⁆ : Subgroup K) : Set K) := by
  have key : ∀ g ∈ normalizer (H : Set K), ∀ y ∈ (⁅H, H⁆ : Subgroup K), g * y * g⁻¹ ∈ ⁅H, H⁆ := by
    intro g hg y hy
    have hle : ⁅H, H⁆ ≤ (⁅H, H⁆ : Subgroup K).comap (MulAut.conj g).toMonoidHom := by
      rw [Subgroup.commutator_le]
      intro a ha b hb
      show (MulAut.conj g).toMonoidHom ⁅a, b⁆ ∈ ⁅H, H⁆
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator ((mem_normalizer_iff.mp hg a).mp ha)
        ((mem_normalizer_iff.mp hg b).mp hb)
    exact hle hy
  intro g hg
  rw [mem_normalizer_iff]
  intro y
  refine ⟨key g hg y, fun hy => ?_⟩
  have h2 := key g⁻¹ ((normalizer (H : Set K)).inv_mem hg) _ hy
  simpa [mul_assoc] using h2

end

section

open scoped commutatorElement
open Subgroup
variable {L : Type*} [Group L] [Finite L]

end

section

open scoped commutatorElement
open Subgroup
variable {N : Type} [Group N]

end

section

open scoped commutatorElement
open Subgroup
variable {P : Type*} [Group P]

theorem commutatorElement_mem_commutator (x y : P) : ⁅x, y⁆ ∈ commutator P := by
  rw [_root_.commutator_def]
  exact commutator_mem_commutator (mem_top x) (mem_top y)

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
theorem commutator_le_center_of_forall {C : Subgroup X}
    (hcl : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ⁅a, b⁆ * c = c * ⁅a, b⁆) :
    commutator C ≤ center C := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  rw [SetLike.mem_coe, mem_center_iff]
  intro c
  exact Subtype.ext (hcl a a.2 b b.2 c c.2).symm

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X]

theorem commutator_map_conj_self {K : Subgroup X} (hK : ⁅K, K⁆ = K) (g : X) :
    ⁅K.map (MulAut.conj g).toMonoidHom, K.map (MulAut.conj g).toMonoidHom⁆ =
      K.map (MulAut.conj g).toMonoidHom := by
  rw [← Subgroup.map_commutator, hK]

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem conj_mem_comm_of_normalizer {S : Subgroup X} {u w : X} (hu : u ∈ normalizer (S : Set X))
    (hw : w ∈ ⁅S, S⁆) : u⁻¹ * w * u ∈ ⁅S, S⁆ := by
  have hS : S.map (MulAut.conj u⁻¹).toMonoidHom = S := by
    ext v
    constructor
    · rintro ⟨v', hv', rfl⟩
      change u⁻¹ * v' * u⁻¹⁻¹ ∈ S
      exact (mem_normalizer_iff.mp (inv_mem hu) v').mp hv'
    · intro hv
      refine ⟨u * v * u⁻¹, (mem_normalizer_iff.mp hu v).mp hv, ?_⟩
      change u⁻¹ * (u * v * u⁻¹) * u⁻¹⁻¹ = v
      group
  have h1 : ⁅S, S⁆.map (MulAut.conj u⁻¹).toMonoidHom = ⁅S, S⁆ := by
    rw [map_commutator, hS]
  rw [← h1]
  refine ⟨w, hw, ?_⟩
  change u⁻¹ * w * u⁻¹⁻¹ = u⁻¹ * w * u
  rw [inv_inv]

omit [Finite X] in
theorem mul_mul_inv_mem_commutator_of_mem {D : Subgroup X} {s w : X} (hs : s ∈ D) (hw : w ∈ ⁅D, D⁆) :
    s * w * s⁻¹ ∈ ⁅D, D⁆ := by
  have hD : D.map (MulAut.conj s).toMonoidHom = D := by
    ext v
    constructor
    · rintro ⟨v', hv', rfl⟩
      exact mul_mem (mul_mem hs hv') (inv_mem hs)
    · intro hv
      refine ⟨s⁻¹ * v * s, mul_mem (mul_mem (inv_mem hs) hv) hs, ?_⟩
      change s * (s⁻¹ * v * s) * s⁻¹ = v
      group
  have h1 : ⁅D, D⁆.map (MulAut.conj s).toMonoidHom = ⁅D, D⁆ := by
    rw [map_commutator, hD]
  rw [← h1]
  exact ⟨w, hw, rfl⟩

end

section

open scoped commutatorElement
open Subgroup
variable {Y : Type} [Group Y]

theorem normal_commutator_top (U : Subgroup Y) : (⁅(⊤ : Subgroup Y), U⁆).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hg : g ∈ normalizer ((⁅(⊤ : Subgroup Y), U⁆ : Subgroup Y) : Set Y) :=
    Subgroup.normalizer_commutator_ge_left (⊤ : Subgroup Y) U (Subgroup.mem_top g)
  exact (Subgroup.mem_normalizer_iff.mp hg n).mp hn

end

section

open scoped commutatorElement
variable {E : Type*} [Group E]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem commutator_le_of_gens {T : Set G} {V : Subgroup G}
    (hN : Subgroup.closure T ≤ Subgroup.normalizer (V : Set G))
    (hT : ∀ a ∈ T, ∀ b ∈ T, ⁅a, b⁆ ∈ V) :
    ⁅Subgroup.closure T, Subgroup.closure T⁆ ≤ V := by
  have hconj : ∀ y ∈ Subgroup.closure T, ∀ v ∈ V, y * v * y⁻¹ ∈ V := fun y hy v hv =>
    (Subgroup.mem_normalizer_iff.mp (hN hy) v).mp hv
  have h1 : ∀ a ∈ T, ∀ y ∈ Subgroup.closure T, ⁅a, y⁆ ∈ V := by
    intro a ha y hy
    induction hy using Subgroup.closure_induction with
    | mem b hb => exact hT a ha b hb
    | one => simp
    | mul y z hy hz ihy ihz =>
      have e : ⁅a, y * z⁆ = ⁅a, y⁆ * (y * ⁅a, z⁆ * y⁻¹) := by
        simp only [commutatorElement_def]
        group
      rw [e]
      exact V.mul_mem ihy (hconj y hy _ ihz)
    | inv y hy ihy =>
      have e : ⁅a, y⁻¹⁆ = y⁻¹ * ⁅a, y⁆⁻¹ * y⁻¹⁻¹ := by
        simp only [commutatorElement_def]
        group
      rw [e]
      exact hconj y⁻¹ (inv_mem hy) _ (V.inv_mem ihy)
  have h2 : ∀ y ∈ Subgroup.closure T, ∀ x ∈ Subgroup.closure T, ⁅x, y⁆ ∈ V := by
    intro y hy x hx
    induction hx using Subgroup.closure_induction with
    | mem a ha => exact h1 a ha y hy
    | one => simp
    | mul x w hx hw ihx ihw =>
      have e : ⁅x * w, y⁆ = x * ⁅w, y⁆ * x⁻¹ * ⁅x, y⁆ := by
        simp only [commutatorElement_def]
        group
      rw [e]
      exact V.mul_mem (hconj x hx _ ihw) ihx
    | inv x hx ihx =>
      have e : ⁅x⁻¹, y⁆ = x⁻¹ * ⁅x, y⁆⁻¹ * x⁻¹⁻¹ := by
        simp only [commutatorElement_def]
        group
      rw [e]
      exact hconj x⁻¹ (inv_mem hx) _ (V.inv_mem ihx)
  rw [Subgroup.commutator_le]
  intro x hx y hy
  exact h2 y hy x hx

theorem inverts_of_commutator_eq {E B : Subgroup G} {b : G} (hb2 : b ^ 2 = 1)
    (hbE : b ∈ Subgroup.normalizer (E : Set G)) (hBb : ∀ x ∈ B, x = 1 ∨ x = b)
    (hab : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hcomm : ⁅E, B⁆ = E) :
    ∀ e ∈ E, b * e * b⁻¹ = e⁻¹ := by
  have hbinv : b⁻¹ = b := by
    have h1 : b * b = 1 := by rw [← sq]; exact hb2
    exact inv_eq_of_mul_eq_one_right h1
  let I : Subgroup G :=
    { carrier := {e | e ∈ E ∧ b * e * b⁻¹ = e⁻¹}
      one_mem' := ⟨E.one_mem, by simp⟩
      mul_mem' := by
        rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
        refine ⟨E.mul_mem ha hc, ?_⟩
        have e1 : b * (a * c) * b⁻¹ = (b * a * b⁻¹) * (b * c * b⁻¹) := by group
        rw [e1, ha', hc', mul_inv_rev, hab _ (E.inv_mem ha) _ (E.inv_mem hc)]
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨E.inv_mem ha, ?_⟩
        have e1 : b * a⁻¹ * b⁻¹ = (b * a * b⁻¹)⁻¹ := by group
        rw [e1, ha'] }
  have hle : ⁅E, B⁆ ≤ I := by
    rw [Subgroup.commutator_le]
    intro e he x hx
    have hxE : x * e⁻¹ * x⁻¹ ∈ E := by
      rcases hBb x hx with rfl | rfl
      · simpa using E.inv_mem he
      · exact (Subgroup.mem_normalizer_iff.mp hbE e⁻¹).mp (E.inv_mem he)
    refine ⟨?_, ?_⟩
    · have : ⁅e, x⁆ = e * (x * e⁻¹ * x⁻¹) := by simp only [commutatorElement_def]; group
      rw [this]
      exact E.mul_mem he hxE
    · rcases hBb x hx with rfl | rfl
      · simp
      · simp only [commutatorElement_def]
        rw [hbinv]
        have e2 : x * (e * x * e⁻¹ * x) * x = x * e * x * e⁻¹ * (x * x) := by group
        have e3 : x * x = 1 := by rw [← sq]; exact hb2
        have e4 : (e * x * e⁻¹ * x)⁻¹ = x⁻¹ * e * x⁻¹ * e⁻¹ := by group
        rw [e2, e3, e4, hbinv]
        group
  rw [hcomm] at hle
  exact fun e he => (hle he).2

theorem mem_commutator_self_iff (A : Subgroup G) (a : ↥A) :
    (a : G) ∈ ⁅A, A⁆ ↔ a ∈ commutator ↥A := by
  rw [← Subgroup.map_subtype_commutator A]
  exact Subgroup.mem_map_iff_mem A.subtype_injective

theorem tools_conj_comm_mem {X D : Subgroup G} {g : G} (hgX : ∀ x ∈ X, g * x * g⁻¹ ∈ X)
    (hgD : ∀ d ∈ D, g * d * g⁻¹ ∈ D) : ∀ y ∈ ⁅X, D⁆, g * y * g⁻¹ ∈ ⁅X, D⁆ := by
  have h : ⁅X, D⁆ ≤ Subgroup.comap (MulAut.conj g).toMonoidHom ⁅X, D⁆ := by
    rw [Subgroup.commutator_le]
    intro x hx d hd
    rw [Subgroup.mem_comap]
    have : (MulAut.conj g).toMonoidHom ⁅x, d⁆ =
        ⁅(MulAut.conj g).toMonoidHom x, (MulAut.conj g).toMonoidHom d⁆ :=
      map_commutatorElement _ _ _
    rw [this]
    exact Subgroup.commutator_mem_commutator (hgX x hx) (hgD d hd)
  intro y hy
  exact h hy

end

section

open scoped commutatorElement
variable {G : Type*} [Group G] {A : Subgroup G} {C : Subgroup G}

theorem conj_mem_commutator_of_mem_right (hC : C ≤ Subgroup.normalizer (A : Set G)) {g : G}
    (hg : g ∈ C) {x : G} (hx : x ∈ ⁅A, C⁆) : g * x * g⁻¹ ∈ ⁅A, C⁆ := by
  rw [Subgroup.commutator_def] at hx ⊢
  refine Subgroup.closure_induction
    (p := fun x _ => g * x * g⁻¹ ∈ Subgroup.closure {g | ∃ g₁ ∈ A, ∃ g₂ ∈ C, ⁅g₁, g₂⁆ = g})
    (fun y hy => ?_) (by simp [one_mem]) (fun u v _ _ hu hv => ?_) (fun u _ hu => ?_) hx
  · obtain ⟨a, ha, c, hc, rfl⟩ := hy
    have h1 : g * ⁅a, c⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * c * g⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    rw [h1]
    exact Subgroup.subset_closure ⟨g * a * g⁻¹, (Subgroup.mem_normalizer_iff.mp (hC hg) a).mp ha,
      g * c * g⁻¹, mul_mem (mul_mem hg hc) (inv_mem hg), rfl⟩
  · have : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
    rw [this]; exact mul_mem hu hv
  · have : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem hu

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem bigDirect_conj_mem_commutator {P M : Subgroup G} (hM : M ≤ Subgroup.normalizer (P : Set G)) :
    ∀ m ∈ M, ∀ z ∈ ⁅P, P⁆, m * z * m⁻¹ ∈ ⁅P, P⁆ := by
  intro m hm
  have hle : ⁅P, P⁆ ≤ (⁅P, P⁆ : Subgroup G).comap (MulAut.conj m).toMonoidHom := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    rw [Subgroup.mem_comap]
    show m * ⁅x, y⁆ * m⁻¹ ∈ ⁅P, P⁆
    have hx' : m * x * m⁻¹ ∈ P := (Subgroup.mem_normalizer_iff.mp (hM hm) x).mp hx
    have hy' : m * y * m⁻¹ ∈ P := (Subgroup.mem_normalizer_iff.mp (hM hm) y).mp hy
    have e : m * ⁅x, y⁆ * m⁻¹ = ⁅m * x * m⁻¹, m * y * m⁻¹⁆ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact Subgroup.commutator_mem_commutator hx' hy'
  intro z hz
  exact hle hz

theorem commutator_eq_bot_of_double {E Y : Subgroup G} (hE : ⁅E, E⁆ = E)
    (h : ⁅⁅Y, E⁆, E⁆ = ⊥) : ⁅Y, E⁆ = ⊥ := by
  have h1 : ⁅⁅E, Y⁆, E⁆ = ⊥ := by rw [Subgroup.commutator_comm E Y]; exact h
  have h2 := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := E) (H₂ := E) (H₃ := Y) h1 h
  rwa [hE, Subgroup.commutator_comm] at h2

theorem commutator_le_inf_of_normalizer {Q A : Subgroup G}
    (hAQ : A ≤ Subgroup.normalizer (Q : Set G)) (hQA : Q ≤ Subgroup.normalizer (A : Set G)) :
    ⁅Q, A⁆ ≤ Q ⊓ A := by
  rw [Subgroup.commutator_le]
  intro q hq a ha
  refine ⟨?_, ?_⟩
  · have h1 : a * q⁻¹ * a⁻¹ ∈ Q :=
      (Subgroup.mem_normalizer_iff.mp (hAQ ha) q⁻¹).mp (Subgroup.inv_mem _ hq)
    have : ⁅q, a⁆ = q * (a * q⁻¹ * a⁻¹) := by simp [commutatorElement_def, mul_assoc]
    rw [this]
    exact mul_mem hq h1
  · have h1 : q * a * q⁻¹ ∈ A := (Subgroup.mem_normalizer_iff.mp (hQA hq) a).mp ha
    have : ⁅q, a⁆ = (q * a * q⁻¹) * a⁻¹ := by simp [commutatorElement_def]
    rw [this]
    exact mul_mem h1 (Subgroup.inv_mem _ ha)

theorem conj_mem_commutator_of_normalizes {V L : Subgroup G} {h : G}
    (hV : h ∈ Subgroup.normalizer (V : Set G)) (hL : h ∈ Subgroup.normalizer (L : Set G)) :
    ∀ x ∈ ⁅V, L⁆, h * x * h⁻¹ ∈ ⁅V, L⁆ := by
  intro x hx
  have hle : ⁅V, L⁆ ≤ (⁅V, L⁆).comap (MulAut.conj h).toMonoidHom := by
    rw [Subgroup.commutator_le]
    intro v hv l hl
    show h * ⁅v, l⁆ * h⁻¹ ∈ ⁅V, L⁆
    rw [show h * ⁅v, l⁆ * h⁻¹ = ⁅h * v * h⁻¹, h * l * h⁻¹⁆ by
      simp only [commutatorElement_def]; group]
    exact Subgroup.commutator_mem_commutator ((Subgroup.mem_normalizer_iff.1 hV v).1 hv)
      ((Subgroup.mem_normalizer_iff.1 hL l).1 hl)
  exact hle hx

theorem late_le_normalizer_of_comm_le {A P : Subgroup G} (h : ⁅A, P⁆ ≤ P) :
    A ≤ Subgroup.normalizer (P : Set G) := by
  exact Subgroup.le_normalizer_iff_commutator_le_right.mpr h

theorem le_normalizer_of_derived_le {N Y : Subgroup G} (hYN : Y ≤ N) (hC : ⁅N, N⁆ ≤ Y) :
    N ≤ Subgroup.normalizer (Y : Set G) := by
  intro n hn
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    have h1 := hC (Subgroup.commutator_mem_commutator hn (hYN hy))
    have := Y.mul_mem h1 hy
    simpa [commutatorElement_def, mul_assoc] using this
  · intro hy
    have h1 := hC (Subgroup.commutator_mem_commutator (N.inv_mem hn) (hYN hy))
    have := Y.mul_mem h1 hy
    simpa [commutatorElement_def, mul_assoc] using this

theorem map_eq_one_of_perfect {L : Subgroup G} (hL : ⁅L, L⁆ = L) {Q : Type*} [Group Q]
    (f : ↥L →* Q) (hf : ∀ a b : ↥L, f a * f b = f b * f a) (l : ↥L) : f l = 1 := by
  have hle : L ≤ f.ker.map L.subtype := by
    conv_lhs => rw [← hL]
    refine Subgroup.commutator_le.2 fun a ha b hb => ?_
    refine ⟨⁅(⟨a, ha⟩ : ↥L), (⟨b, hb⟩ : ↥L)⁆, ?_, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (hf _ _)
  obtain ⟨k, hk, hkl⟩ := hle l.2
  have : k = l := Subtype.ext hkl
  rwa [this] at hk

theorem mem_centralizer_of_perfect {K : Subgroup G} (hperf : ⁅K, K⁆ = K) {x : G}
    (hxK : x ∈ Subgroup.normalizer (K : Set G))
    (hx : ∀ k ∈ K, x * k * x⁻¹ * k⁻¹ ∈ Subgroup.centralizer (K : Set G)) :
    x ∈ Subgroup.centralizer (K : Set G) := by
  have hmemK : ∀ k ∈ K, x * k * x⁻¹ * k⁻¹ ∈ K := fun k hk =>
    K.mul_mem ((Subgroup.mem_normalizer_iff.mp hxK k).mp hk) (K.inv_mem hk)
  let f : ↥K →* G :=
    { toFun := fun k => x * k * x⁻¹ * (k : G)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by
        have hb := Subgroup.mem_centralizer_iff.mp (hx b b.2) (a : G)⁻¹ (K.inv_mem a.2)
        simp only [Subgroup.coe_mul]
        calc x * (a * b) * x⁻¹ * ((a : G) * b)⁻¹
            = x * a * x⁻¹ * ((x * b * x⁻¹ * (b : G)⁻¹) * (a : G)⁻¹) := by group
          _ = x * a * x⁻¹ * ((a : G)⁻¹ * (x * b * x⁻¹ * (b : G)⁻¹)) := by rw [hb]
          _ = x * a * x⁻¹ * (a : G)⁻¹ * (x * b * x⁻¹ * (b : G)⁻¹) := by group }
  have hker : ⁅(⊤ : Subgroup ↥K), ⊤⁆ ≤ f.ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    change (x * a * x⁻¹ * (a : G)⁻¹) * (x * b * x⁻¹ * (b : G)⁻¹) =
      (x * b * x⁻¹ * (b : G)⁻¹) * (x * a * x⁻¹ * (a : G)⁻¹)
    exact (Subgroup.mem_centralizer_iff.mp (hx a a.2) _ (hmemK b b.2)).symm
  have htop : ⁅(⊤ : Subgroup ↥K), (⊤ : Subgroup ↥K)⁆ = (⊤ : Subgroup ↥K) := by
    apply Subgroup.map_injective K.subtype_injective
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hperf]
  rw [htop, top_le_iff] at hker
  rw [Subgroup.mem_centralizer_iff]
  intro k hk
  have h1 : f ⟨k, hk⟩ = 1 := by
    have : (⟨k, hk⟩ : ↥K) ∈ f.ker := by rw [hker]; trivial
    exact this
  have h2 : x * k * x⁻¹ * k⁻¹ = 1 := h1
  calc k * x = (x * k * x⁻¹ * k⁻¹)⁻¹ * (x * k) := by group
    _ = x * k := by rw [h2, inv_one, one_mul]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_subgroup_eq_map {H : Subgroup G} :
    ⁅H, H⁆ = (commutator ↥H).map H.subtype := by
  have h1 : (⊤ : Subgroup ↥H).map H.subtype = H := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  show ⁅H, H⁆ = (⁅(⊤ : Subgroup ↥H), (⊤ : Subgroup ↥H)⁆ : Subgroup ↥H).map H.subtype
  rw [Subgroup.map_commutator, h1]

omit [Finite G] in
theorem q15_conj_commutator_left {K X : Subgroup G} {k n : G} (hk : k ∈ K) (hn : n ∈ ⁅K, X⁆) :
    k * n * k⁻¹ ∈ ⁅K, X⁆ := by
  have hle : ⁅K, X⁆ ≤ (⁅K, X⁆).comap (MulAut.conj k).toMonoidHom := by
    rw [Subgroup.commutator_le]
    intro a ha x hx
    show k * ⁅a, x⁆ * k⁻¹ ∈ ⁅K, X⁆
    have e : k * ⁅a, x⁆ * k⁻¹ = ⁅k * a, x⁆ * ⁅k, x⁆⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator (K.mul_mem hk ha) hx)
      (Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator hk hx))
  exact hle hn

omit [Finite G] in
theorem r5gl_commutator_le {A B : Subgroup G}
    (hBA : ∀ b ∈ B, ∀ x ∈ A, b * x * b⁻¹ ∈ A) : ⁅A, B⁆ ≤ A := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have h := mul_mem ha (hBA b hb a⁻¹ (inv_mem ha))
  rw [commutatorElement_def, show a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) by group]
  exact h

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {H : Subgroup G}

omit [Finite G] in
theorem commutator_subgroupOf_insp {A B : Subgroup G} (hA : A ≤ H) (hB : B ≤ H) :
    (⁅A, B⁆).subgroupOf H = ⁅A.subgroupOf H, B.subgroupOf H⁆ := by
  apply Subgroup.map_injective H.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hA,
    Subgroup.map_subgroupOf_eq_of_le hB,
    Subgroup.map_subgroupOf_eq_of_le (Subgroup.commutator_le_of_le hA hB)]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
theorem commutator_le_right_of_le_normalizer {A L : Subgroup G}
    (h : A ≤ Subgroup.normalizer (L : Set G)) : ⁅A, L⁆ ≤ L :=
  Subgroup.le_normalizer_iff_commutator_le_right.mp h

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G}

omit [Finite G] in
theorem commutator_le_M {H K : Subgroup G} (hH : H ≤ M) (hK : K ≤ M) : ⁅H, K⁆ ≤ M :=
  (Subgroup.commutator_mono hH hK).trans (Subgroup.commutator_le_self M)

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {L : Subgroup G} {V : Subgroup G}

theorem burnsideB610_le_normalizer_commutator (hLV : L ≤ Subgroup.normalizer (V : Set G)) :
    L ≤ Subgroup.normalizer ((⁅V, L⁆ : Subgroup G) : Set G) := by
  intro l hl
  have h1 : V.map (MulAut.conj l).toMonoidHom = V :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hLV hl)
  have h2 : L.map (MulAut.conj l).toMonoidHom = L :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hl)
  have h3 : (⁅V, L⁆ : Subgroup G).map (MulAut.conj l).toMonoidHom = ⁅V, L⁆ := by
    rw [Subgroup.map_commutator, h1, h2]
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr h3

end

section

open scoped commutatorElement
variable {Q : Type} [Group Q]

theorem commutator_conj_mem_of_mem {H K : Subgroup Q} {x : Q} (hx : x ∈ H) {c : Q}
    (hc : c ∈ ⁅H, K⁆) : x * c * x⁻¹ ∈ ⁅H, K⁆ := by
  have key : ⁅H, K⁆ ≤ (⁅H, K⁆).comap (MulAut.conj x).toMonoidHom := by
    refine Subgroup.commutator_le.mpr fun d hd a ha => ?_
    show x * ⁅d, a⁆ * x⁻¹ ∈ ⁅H, K⁆
    have e : x * ⁅d, a⁆ * x⁻¹ = ⁅x * d, a⁆ * ⁅x, a⁆⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact (⁅H, K⁆).mul_mem (Subgroup.commutator_mem_commutator (H.mul_mem hx hd) ha)
      ((⁅H, K⁆).inv_mem (Subgroup.commutator_mem_commutator hx ha))
  exact key hc

end

section

open scoped commutatorElement
variable {T : Type*} [Group T]

end

section

open scoped commutatorElement
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
theorem commutator_subgroupOf_perfect {N Y : Subgroup (MulAut V)} (hYN : Y ≤ N)
    (hperf : ⁅Y, Y⁆ = Y) : ⁅Y.subgroupOf N, Y.subgroupOf N⁆ = Y.subgroupOf N := by
  apply Subgroup.map_injective N.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hYN, hperf]

end

section

open scoped commutatorElement
variable {X : Type} [Group X] {B₁ : Subgroup X} {B₂ : Subgroup X}

theorem le_normalizer_of_commutator_le_self (hc : ⁅B₁, B₂⁆ ≤ B₁) :
    B₂ ≤ Subgroup.normalizer (B₁ : Set X) := by
  have hcB : ∀ y ∈ B₂, ∀ b ∈ B₁, y * b * y⁻¹ ∈ B₁ := fun y hy b hb => by
    have h1 : y * b * y⁻¹ * b⁻¹ ∈ B₁ :=
      hc (Subgroup.commutator_comm B₂ B₁ ▸ Subgroup.commutator_mem_commutator hy hb)
    simpa using B₁.mul_mem h1 hb
  exact fun y hy => Subgroup.mem_normalizer_iff.mpr fun b => ⟨fun hb => hcB y hy b hb, fun hb => by
    simpa [mul_assoc] using hcB y⁻¹ (B₂.inv_mem hy) _ hb⟩

end

section

open scoped commutatorElement
variable {Γ : Type*} [Group Γ] {H : Subgroup Γ}

end

section

open scoped commutatorElement IsMulCommutative
variable {G : Type} [Group G]

theorem burnsideC121_commutator_le {J V : Subgroup G} (hJN : J ≤ Subgroup.normalizer (V : Set G)) :
    ⁅V, J⁆ ≤ V :=
  Subgroup.le_normalizer_iff_commutator_le_left.mp hJN

end

section

open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} [(Q.subgroupOf M).Normal]

omit [Finite G] in
theorem mem_Q_of_mk_mul_comm {a b : M}
    (h : QuotientGroup.mk' (Q.subgroupOf M) a * QuotientGroup.mk' (Q.subgroupOf M) b =
      QuotientGroup.mk' (Q.subgroupOf M) b * QuotientGroup.mk' (Q.subgroupOf M) a) :
    ⁅(a : G), (b : G)⁆ ∈ Q := by
  have h1 : QuotientGroup.mk' (Q.subgroupOf M) ⁅a, b⁆ = 1 := by
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr h
  have h2 : ⁅a, b⁆ ∈ Q.subgroupOf M := (QuotientGroup.eq_one_iff _).mp h1
  have := Subgroup.mem_subgroupOf.mp h2
  simpa [commutatorElement_def] using this

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G]

theorem mem_normalizer_commutator_of_mem {H K : Subgroup G} {g : G} (hH : g ∈ normalizer (H : Set G))
    (hK : g ∈ normalizer (K : Set G)) : g ∈ normalizer ((⁅H, K⁆ : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq] at hH hK ⊢
  rw [map_commutator, hH, hK]

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_eq_bot_of_le_centralizer {J H : Subgroup G} (hJ : ⁅J, J⁆ = J)
    (h : ⁅J, H⁆ ≤ centralizer (J : Set G)) : ⁅J, H⁆ = ⊥ := by
  have h1 : ⁅⁅J, H⁆, J⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr h
  have h2 : ⁅⁅H, J⁆, J⁆ = ⊥ := by
    rw [commutator_comm H J]
    exact h1
  have h3 := commutator_commutator_eq_bot_of_rotate h1 h2
  rwa [hJ] at h3

omit [Finite G] in
theorem commutator_le_of_le_of_normalizer {U A B : Subgroup G} (hA : A ≤ U)
    (hB : B ≤ normalizer (U : Set G)) : ⁅A, B⁆ ≤ U := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  have h1 : b * a⁻¹ * b⁻¹ ∈ U := (mem_normalizer_iff.1 (hB hb) a⁻¹).1 (U.inv_mem (hA ha))
  have := U.mul_mem (hA ha) h1
  simpa [mul_assoc] using this

omit [Finite G] in
theorem ggSubgroupOf_commutator {H K N : Subgroup G} (hHN : H ≤ N) (hKN : K ≤ N) :
    (⁅H, K⁆).subgroupOf N = ⁅H.subgroupOf N, K.subgroupOf N⁆ := by
  refine le_antisymm ?_ ?_
  · set S : Set G := {g | ∃ g₁ ∈ H, ∃ g₂ ∈ K, ⁅g₁, g₂⁆ = g} with hSdef
    have hS : S ⊆ N := by
      rintro g ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      exact N.mul_mem (N.mul_mem (N.mul_mem (hHN hg₁) (hKN hg₂)) (N.inv_mem (hHN hg₁)))
        (N.inv_mem (hKN hg₂))
    have hSN : Subgroup.closure S ≤ N := (Subgroup.closure_le N).2 hS
    intro x hx
    have hxS : (x : G) ∈ Subgroup.closure S := by
      rw [← Subgroup.commutator_def]
      exact Subgroup.mem_subgroupOf.mp hx
    have key : ∀ y : G, y ∈ Subgroup.closure S → ∀ (hy : y ∈ N),
        (⟨y, hy⟩ : ↥N) ∈ ⁅H.subgroupOf N, K.subgroupOf N⁆ := by
      intro y hy
      refine Subgroup.closure_induction (k := S)
        (p := fun y _ => ∀ hy : y ∈ N, (⟨y, hy⟩ : ↥N) ∈
          ⁅H.subgroupOf N, K.subgroupOf N⁆) ?_ ?_ ?_ ?_ hy
      · intro z hz hzN
        obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hz
        have h1N : g₁ ∈ N := hHN hg₁
        have h2N : g₂ ∈ N := hKN hg₂
        have heq : (⟨⁅g₁, g₂⁆, hzN⟩ : ↥N) =
            ⁅(⟨g₁, h1N⟩ : ↥N), (⟨g₂, h2N⟩ : ↥N)⁆ := by
          ext
          simp [commutatorElement_def]
        rw [heq]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_subgroupOf.mpr hg₁)
          (Subgroup.mem_subgroupOf.mpr hg₂)
      · intro _
        exact Subgroup.one_mem _
      · intro a b _ha _hb haT hbT habN
        have haN : a ∈ N := hSN _ha
        have hbN : b ∈ N := hSN _hb
        have heq : (⟨a * b, habN⟩ : ↥N) = (⟨a, haN⟩ : ↥N) * (⟨b, hbN⟩ : ↥N) := rfl
        rw [heq]
        exact Subgroup.mul_mem _ (haT haN) (hbT hbN)
      · intro a _ha haT haN
        have haN' : a ∈ N := hSN _ha
        have heq : (⟨a⁻¹, haN⟩ : ↥N) = (⟨a, haN'⟩ : ↥N)⁻¹ := rfl
        rw [heq]
        exact Subgroup.inv_mem _ (haT haN')
    exact key x hxS x.2
  · rw [Subgroup.commutator_le]
    intro x hx y hy
    exact Subgroup.mem_subgroupOf.mpr <| Subgroup.commutator_mem_commutator
      (Subgroup.mem_subgroupOf.mp hx) (Subgroup.mem_subgroupOf.mp hy)

end

section

open scoped commutatorElement Pointwise
open Subgroup Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_eq_bot_of_commute {A B : Subgroup G} (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    ⁅A, B⁆ = ⊥ :=
  commutator_eq_bot_iff_le_centralizer.2 fun a ha => mem_centralizer_iff.2 fun b hb =>
    (h a ha b hb).symm

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

theorem le_normalizer_commutator_left' (P X : Subgroup G) :
    P ≤ Subgroup.normalizer ((⁅P, X⁆ : Subgroup G) : Set G) := by
  have key : ∀ h ∈ P, ∀ y ∈ ⁅P, X⁆, h * y * h⁻¹ ∈ ⁅P, X⁆ := by
    intro h hh y hy
    have hle : ⁅P, X⁆ ≤ (⁅P, X⁆ : Subgroup G).comap (MulAut.conj h).toMonoidHom := by
      rw [Subgroup.commutator_le]
      intro a ha x hx
      show h * ⁅a, x⁆ * h⁻¹ ∈ ⁅P, X⁆
      rw [show h * ⁅a, x⁆ * h⁻¹ = ⁅h * a, x⁆ * ⁅h, x⁆⁻¹ by
        simp only [commutatorElement_def]; group]
      exact Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator (P.mul_mem hh ha) hx)
        (Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator hh hx))
    exact hle hy
  intro h hh
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨key h hh y, fun hy => ?_⟩
  have := key h⁻¹ (P.inv_mem hh) _ hy
  simpa [mul_assoc] using this

theorem le_normalizer_commutator_right' (P X : Subgroup G) :
    X ≤ Subgroup.normalizer ((⁅P, X⁆ : Subgroup G) : Set G) := by
  have key : ∀ x ∈ X, ∀ y ∈ ⁅P, X⁆, x * y * x⁻¹ ∈ ⁅P, X⁆ := by
    intro x hx y hy
    have hle : ⁅P, X⁆ ≤ (⁅P, X⁆ : Subgroup G).comap (MulAut.conj x).toMonoidHom := by
      rw [Subgroup.commutator_le]
      intro a ha b hb
      show x * ⁅a, b⁆ * x⁻¹ ∈ ⁅P, X⁆
      rw [show x * ⁅a, b⁆ * x⁻¹ = ⁅a, x⁆⁻¹ * ⁅a, x * b⁆ by
        simp only [commutatorElement_def]; group]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator ha hx))
        (Subgroup.commutator_mem_commutator ha (X.mul_mem hx hb))
    exact hle hy
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨key x hx y, fun hy => ?_⟩
  have := key x⁻¹ (X.inv_mem hx) _ hy
  simpa [mul_assoc] using this

theorem three_subgroups_mod {X Y Z N : Subgroup G}
    (hX : X ≤ Subgroup.normalizer (N : Set G)) (hY : Y ≤ Subgroup.normalizer (N : Set G))
    (hZ : Z ≤ Subgroup.normalizer (N : Set G)) (h1 : ⁅⁅X, Y⁆, Z⁆ ≤ N) (h2 : ⁅⁅Y, Z⁆, X⁆ ≤ N) :
    ⁅⁅Z, X⁆, Y⁆ ≤ N := by
  set M := Subgroup.normalizer (N : Set G)
  have hN : (N.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer Subgroup.le_normalizer).mpr le_rfl
  set π := QuotientGroup.mk' (N.subgroupOf M)
  have hmap : ∀ A B C : Subgroup G, A ≤ M → B ≤ M → C ≤ M →
      ⁅⁅A, B⁆, C⁆ = (⁅⁅A.subgroupOf M, B.subgroupOf M⁆, C.subgroupOf M⁆).map M.subtype := by
    intro A B C hA hB hC
    rw [Subgroup.map_commutator, Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hA,
      Subgroup.map_subgroupOf_eq_of_le hB, Subgroup.map_subgroupOf_eq_of_le hC]
  have key : ∀ A B C : Subgroup G, A ≤ M → B ≤ M → C ≤ M →
      (⁅⁅A, B⁆, C⁆ ≤ N ↔ ⁅⁅(A.subgroupOf M).map π, (B.subgroupOf M).map π⁆,
        (C.subgroupOf M).map π⁆ = ⊥) := by
    intro A B C hA hB hC
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk', hmap A B C hA hB hC]
    constructor
    · intro h x hx
      exact Subgroup.mem_subgroupOf.mpr (h ⟨x, hx, rfl⟩)
    · rintro h _ ⟨x, hx, rfl⟩
      exact Subgroup.mem_subgroupOf.mp (h hx)
  rw [key X Y Z hX hY hZ] at h1
  rw [key Y Z X hY hZ hX] at h2
  rw [key Z X Y hZ hX hY]
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

end

section

open scoped commutatorElement Pointwise IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_le_normalizer_commutator {J Z : Subgroup G} :
    J ≤ Subgroup.normalizer ((⁅J, Z⁆ : Subgroup G) : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  intro h hh k hk
  have hmap : Subgroup.map (MulAut.conj h).toMonoidHom (⁅J, Z⁆ : Subgroup G) ≤ ⁅J, Z⁆ := by
    rw [Subgroup.commutator_def, MonoidHom.map_closure]
    refine (Subgroup.closure_le _).mpr ?_
    rintro y ⟨x, ⟨j, hj, z, hz, rfl⟩, rfl⟩
    have h1 : (MulAut.conj h) ⁅j, z⁆ = ⁅h * j, z⁆ * ⁅h, z⁆⁻¹ := by
      rw [MulAut.conj_apply, commutatorElement_mul_left_eq_conj_mul]
      group
    rw [show (MulAut.conj h).toMonoidHom ⁅j, z⁆ = ⁅h * j, z⁆ * ⁅h, z⁆⁻¹ from h1]
    exact (⁅J, Z⁆).mul_mem
      (Subgroup.commutator_mem_commutator (J.mul_mem hh hj) hz)
      ((⁅J, Z⁆).inv_mem (Subgroup.commutator_mem_commutator hh hz))
  have hmem := hmap (Subgroup.mem_map_of_mem (MulAut.conj h).toMonoidHom hk)
  simpa [MulAut.conj_apply] using hmem

end

section

variable {A : Type} [Group A]

theorem ggRCS_commutator_subgroupOf_normal (H : Subgroup A) :
    (⁅H, H⁆.subgroupOf H).Normal := by
  have h : ⁅H, H⁆.subgroupOf H = commutator ↥H := by
    rw [← Subgroup.map_subtype_commutator H]
    exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
  rw [h]
  exact Subgroup.commutator_normal ⊤ ⊤

end

section

variable {G : Type*} [Group G]

theorem commutator_eq_of_subgroupOf {C Q : Subgroup G} (hQC : Q ≤ C)
    (hQ : ⁅Q.subgroupOf C, Q.subgroupOf C⁆ = Q.subgroupOf C) : ⁅Q, Q⁆ = Q := by
  have := congrArg (Subgroup.map C.subtype) hQ
  rwa [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hQC] at this

end

section

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem zjr_commutator_zpowers_eq_bot_iff (X : Subgroup G) (t : G) :
    ⁅X, Subgroup.zpowers t⁆ = ⊥ ↔ X ≤ Subgroup.centralizer ({t} : Set G) := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer,
    Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]

end

section

variable {G : Type} [Group G] [Finite G] {K : Subgroup G}

end

section

variable {K : Type*} [Group K]

theorem eq_one_of_forall_mk_eq (hperf : commutator K = ⊤) (φ : MulAut K)
    (h : ∀ x : K, (QuotientGroup.mk (φ x) : K ⧸ Subgroup.center K) = QuotientGroup.mk x) :
    φ = 1 := by
  have hcent : ∀ x : K, x⁻¹ * φ x ∈ Subgroup.center K := by
    intro x
    have : (QuotientGroup.mk (x⁻¹ * φ x) : K ⧸ Subgroup.center K) = 1 := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h x]
      exact inv_mul_cancel _
    exact (QuotientGroup.eq_one_iff _).1 this
  let c : K →* K :=
    { toFun := fun x => x⁻¹ * φ x
      map_one' := by simp
      map_mul' := fun x y => by
        have hx := (Subgroup.mem_center_iff.1 (hcent x)) (y⁻¹)
        calc (x * y)⁻¹ * φ (x * y) = y⁻¹ * (x⁻¹ * φ x) * φ y := by simp [mul_assoc]
          _ = (x⁻¹ * φ x) * y⁻¹ * φ y := by
            rw [mul_assoc y⁻¹, ← hx]
            simp [mul_assoc]
          _ = (x⁻¹ * φ x) * (y⁻¹ * φ y) := by simp [mul_assoc] }
  have hker : commutator K ≤ c.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact (Subgroup.mem_center_iff.1 (hcent x) (c y)).symm
  have hc1 : ∀ x : K, c x = 1 := fun x => by
    have : x ∈ c.ker := hker (hperf ▸ Subgroup.mem_top x)
    exact this
  refine MulEquiv.ext fun x => ?_
  have h2 : x⁻¹ * φ x = 1 := hc1 x
  show φ x = x
  exact (inv_mul_eq_one.1 h2).symm

end

section

variable {Γ : Type*} [Group Γ] {X : Subgroup Γ} {H : Subgroup Γ}

theorem commutator_le_subgroupOf_of_commutator_le (h : ⁅X, X⁆ ≤ H) :
    commutator ↥X ≤ H.subgroupOf X := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ k _
  rw [Subgroup.mem_subgroupOf]
  exact h (Subgroup.commutator_mem_commutator g.2 k.2)

end

section

universe groupUniverse

theorem bridge_commutator_quot_eq_top {Q : Type*} [Group Q] (N : Subgroup Q) [N.Normal]
    (h : commutator Q = ⊤) : commutator (Q ⧸ N) = ⊤ := by
  have h1 : commutator (Q ⧸ N) = (commutator Q).map (QuotientGroup.mk' N) := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
  rw [h1, h, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]

theorem center_eq_bot_of_marking {G : Type} [Group G] {L : Subgroup G} (hperf : commutator L = ⊤)
    {R : Type} [Group R] (θ : L ⧸ Subgroup.center L ≃* R) : Subgroup.center R = ⊥ := by
  have : Group.IsPerfect L := Group.isPerfect_def.mpr hperf
  have h := Group.IsPerfect.center_quotient_center_eq_bot L
  rw [Subgroup.eq_bot_iff_forall]
  intro r hr
  have hmem : θ.symm r ∈ Subgroup.center (L ⧸ Subgroup.center L) := by
    rw [Subgroup.mem_center_iff]
    intro q
    apply θ.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact Subgroup.mem_center_iff.mp hr (θ q)
  rw [h, Subgroup.mem_bot] at hmem
  have := congrArg θ hmem
  simpa using this

open scoped commutatorElement in
theorem class_two_commutator_pow_left
    {source : Type u} [Group source]
    (hcommutator : commutator source ≤ Subgroup.center source)
    (first second : source) (exponent : ℕ) :
    ⁅first ^ exponent, second⁆ = ⁅first, second⁆ ^ exponent := by
  induction exponent with
  | zero => simp
  | succ exponent hinduction =>
    rw [pow_succ, commutatorElement_mul_left_eq_conj_mul, hinduction]
    have hcentral := hcommutator (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top first) (Subgroup.mem_top second))
    have hconjugate : first ^ exponent * ⁅first, second⁆ * (first ^ exponent)⁻¹ =
        ⁅first, second⁆ := by
      rw [Subgroup.mem_center_iff.mp hcentral, mul_inv_cancel_right]
    rw [hconjugate, ← pow_succ', pow_succ]

open scoped commutatorElement in
theorem comm_mem_commutator_conj {G : Type*} [Group G] {A B : Subgroup G} {a k : G}
    (ha : a ∈ A) (hk : k ∈ ⁅A, B⁆) : a * k * a⁻¹ ∈ ⁅A, B⁆ := by
  rw [Subgroup.commutator_def] at hk ⊢
  induction hk using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hx
    have e : a * ⁅g₁, g₂⁆ * a⁻¹ = ⁅a * g₁, g₂⁆ * ⁅a, g₂⁆⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a * g₁, A.mul_mem ha hg₁, g₂, hg₂, rfl⟩)
      (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨a, ha, g₂, hg₂, rfl⟩))
  | one => simp
  | mul x y _ _ hx hy =>
    have : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
    rw [this]; exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    have : a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ hx

open scoped commutatorElement in
open Subgroup in
theorem commutatorElement_mem_center_of_eq {Q : Type*} [Group Q]
    (hZQ : center Q = commutator Q) (x y : Q) : ⁅x, y⁆ ∈ center Q :=
  hZQ ▸ commutator_mem_commutator (mem_top x) (mem_top y)

theorem commutator_eq_self_of_map {G : Type*} [Group G] (P Q : Subgroup G) (φ : G →* G)
    (hφ : Function.Injective φ) (hmap : P.map φ = Q) (hQ : ⁅Q, Q⁆ = Q) : ⁅P, P⁆ = P := by
  apply Subgroup.map_injective hφ
  rw [Subgroup.map_commutator, hmap, hQ]

open scoped commutatorElement in
open Subgroup in
theorem commutator_le_center_of_class_two {X : Type*} [Group X]
    (h : ∀ x y z : X, ⁅⁅x, y⁆, z⁆ = 1) : commutator X ≤ center X := by
  rw [commutator_def, Subgroup.commutator_def, Subgroup.closure_le]
  rintro _ ⟨x, -, y, -, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_center_iff]
  intro z
  exact ((commutatorElement_eq_one_iff_mul_comm).1 (h x y z)).symm

theorem commutator_le_kernel {G M : Type*} [Group G] [Group M]
    [IsMulCommutative M] (f : G →* M) : commutator G ≤ f.ker := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [MonoidHom.mem_ker, commutatorElement_def]
  simp [IsMulCommutative.is_comm.comm (f a) (f b)]

theorem commutator_map_conj {G : Type*} [Group G] {J : Subgroup G}
    (hJ : commutator ↥J = ⊤) (g : G) :
    commutator ↥(J.map (MulAut.conj g).toMonoidHom) = ⊤ := by
  let e : ↥J ≃* ↥(J.map (MulAut.conj g).toMonoidHom) :=
    Subgroup.equivMapOfInjective J (MulAut.conj g).toMonoidHom (MulEquiv.injective _)
  have hmap : Subgroup.map e.toMonoidHom (commutator ↥J) =
      commutator ↥(J.map (MulAut.conj g).toMonoidHom) := by
    simp only [commutator]
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective e.toMonoidHom e.surjective]
  rw [hJ, Subgroup.map_top_of_surjective e.toMonoidHom e.surjective] at hmap
  exact hmap.symm

theorem commutator_prod_eq_top {A B : Type} [Group A] [Group B]
    (hA : _root_.commutator A = ⊤) (hB : _root_.commutator B = ⊤) :
    _root_.commutator (A × B) = ⊤ := by
  rw [_root_.commutator, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod,
    show ⁅(⊤ : Subgroup A), (⊤ : Subgroup A)⁆ = ⊤ from hA,
    show ⁅(⊤ : Subgroup B), (⊤ : Subgroup B)⁆ = ⊤ from hB]

theorem commutator_range_eq_self {G Y : Type*} [Group G] [Group Y] (hG : commutator G = ⊤)
    (f : G →* Y) : ⁅f.range, f.range⁆ = f.range := by
  rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def, hG]

theorem commutator_subgroup_equiv {G : Type*} [Group G] (H : Subgroup G) :
    Nonempty (↥⁅H, H⁆ ≃* ↥(commutator H)) :=
  ⟨(((commutator H).equivMapOfInjective H.subtype H.subtype_injective).trans
    (MulEquiv.subgroupCongr H.map_subtype_commutator)).symm⟩

lemma commutator_top_subtype_Tor4 {G : Type} [Group G] (X : Subgroup G)
    (hperf : ⁅X, X⁆ = X) : (_root_.commutator ↥X) = ⊤ := by
  have h1 : (_root_.commutator ↥X).map X.subtype = (⊤ : Subgroup ↥X).map X.subtype := by
    rw [Subgroup.map_subtype_commutator, Subgroup.map_top, Subgroup.range_subtype]
    exact hperf
  have h2 := congrArg (Subgroup.comap X.subtype) h1
  rwa [Subgroup.comap_map_eq_self_of_injective X.subtype_injective,
    Subgroup.comap_map_eq_self_of_injective X.subtype_injective] at h2

open scoped commutatorElement Pointwise in
theorem commute_mk_of_comm_mem {H : Type*} [Group H] {N : Subgroup H} [N.Normal] {a b : H}
    (h : ⁅a, b⁆ ∈ N) :
    (QuotientGroup.mk a : H ⧸ N) * QuotientGroup.mk b = QuotientGroup.mk b * QuotientGroup.mk a := by
  have h1 : ⁅(QuotientGroup.mk a : H ⧸ N), QuotientGroup.mk b⁆ = (1 : H ⧸ N) := by
    have h2 := map_commutatorElement (QuotientGroup.mk' N) a b
    have h3 : (QuotientGroup.mk' N) ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).2 h
    rw [h3] at h2
    exact h2.symm
  exact commutatorElement_eq_one_iff_mul_comm.1 h1

open scoped commutatorElement in
open Subgroup in
theorem covtwoc_three_subgroups_mem {G : Type} [Group G] {N H₁ H₂ H₃ : Subgroup G}
    (hn₁ : H₁ ≤ normalizer (N : Set G)) (hn₂ : H₂ ≤ normalizer (N : Set G))
    (hn₃ : H₃ ≤ normalizer (N : Set G)) (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N)
    (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) {x y z : G} (hx : x ∈ H₁) (hy : y ∈ H₂) (hz : z ∈ H₃) :
    ⁅⁅x, y⁆, z⁆ ∈ N := by
  have hconj : ∀ g ∈ normalizer (N : Set G), ∀ n ∈ N, g * n * g⁻¹ ∈ N :=
    fun g hg n hn => (Subgroup.mem_normalizer_iff.mp hg n).mp hn
  have hu : ⁅y, ⁅z⁻¹, x⁻¹⁆⁆ ∈ N := by
    rw [← commutatorElement_inv]
    exact N.inv_mem (h2 (Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (H₃.inv_mem hz) (H₁.inv_mem hx)) hy))
  have hv : ⁅x⁻¹, ⁅y⁻¹, z⁆⁆ ∈ N := by
    rw [← commutatorElement_inv]
    exact N.inv_mem (h1 (Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (H₂.inv_mem hy) hz) (H₁.inv_mem hx)))
  have hxz := mul_mem (hn₁ hx) (hn₃ hz)
  have hxy := mul_mem (hn₁ hx) (hn₂ hy)
  have e1 : ⁅⁅x, y⁆, z⁆ = (x * y * ⁅x⁻¹, ⁅y⁻¹, z⁆⁆ * (x * y)⁻¹) *
      (x * z * ⁅y, ⁅z⁻¹, x⁻¹⁆⁆ * (x * z)⁻¹) := by
    simp only [commutatorElement_def]
    group
  rw [e1]
  exact mul_mem (hconj _ hxy _ hv) (hconj _ hxz _ hu)

theorem d4_mem_commutator_subtype_iff {G : Type*} [Group G] {Q : Subgroup G} {x : Q} :
    x ∈ _root_.commutator Q ↔ (x : G) ∈ ⁅Q, Q⁆ := by
  rw [← Subgroup.map_subtype_commutator]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rwa [← Subtype.ext hyx]

open scoped Pointwise commutatorElement IsMulCommutative in
theorem double_commutator_zpowers_of_central_factor
    {Q : Type u} [Group Q]
    (H : Subgroup Q) (hHnormal : H.Normal)
    {c x y : Q}
    (hc : c ∈ Subgroup.centralizer (H : Set Q))
    (hcy : c * y = x)
    (hcommX :
      ⁅⁅H, Subgroup.zpowers x⁆, Subgroup.zpowers x⁆ = ⊥) :
    ⁅⁅H, Subgroup.zpowers y⁆, Subgroup.zpowers y⁆ = ⊥ := by
  let : H.Normal := hHnormal
  have hphi :
      MulAut.conjNormal (H := H) x = MulAut.conjNormal (H := H) y := by
    ext h
    have hyh : y * (h : Q) * y⁻¹ ∈ H :=
      hHnormal.conj_mem (h : Q) h.2 y
    have hccomm : (y * (h : Q) * y⁻¹) * c =
        c * (y * (h : Q) * y⁻¹) :=
      Subgroup.mem_centralizer_iff.mp hc _ hyh
    simp only [MulAut.conjNormal_apply]
    calc
      x * (h : Q) * x⁻¹ =
          c * (y * (h : Q) * y⁻¹) * c⁻¹ := by rw [← hcy]; group
      _ = y * (h : Q) * y⁻¹ := by rw [← hccomm]; group
  have hphiZpow (n : ℤ) :
      MulAut.conjNormal (H := H) (x ^ n) =
        MulAut.conjNormal (H := H) (y ^ n) := by
    simpa using congrArg (fun a : MulAut H => a ^ n) hphi
  have hconj (n : ℤ) (h : Q) (hh : h ∈ H) :
      x ^ n * h * (x ^ n)⁻¹ = y ^ n * h * (y ^ n)⁻¹ := by
    have heval := congrArg
      (fun a : MulAut H => a ⟨h, hh⟩) (hphiZpow n)
    exact congrArg Subtype.val heval
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  rw [Subgroup.commutator_le]
  intro h hh ym hym
  rw [Subgroup.mem_centralizer_iff]
  intro yn hyn
  rcases Subgroup.mem_zpowers_iff.mp hym with ⟨m, rfl⟩
  rcases Subgroup.mem_zpowers_iff.mp hyn with ⟨n, rfl⟩
  have hcommEq : ⁅h, y ^ m⁆ = ⁅h, x ^ m⁆ := by
    have hcj := hconj m h⁻¹ (H.inv_mem hh)
    calc
      ⁅h, y ^ m⁆ = h * (y ^ m * h⁻¹ * (y ^ m)⁻¹) := by
        simp [commutatorElement_def, mul_assoc]
      _ = h * (x ^ m * h⁻¹ * (x ^ m)⁻¹) := by rw [← hcj]
      _ = ⁅h, x ^ m⁆ := by
        simp [commutatorElement_def, mul_assoc]
  let z : Q := ⁅h, x ^ m⁆
  have hzH : z ∈ H := by
    apply (Subgroup.commutator_le_left H (Subgroup.zpowers x))
    exact Subgroup.commutator_mem_commutator hh
      (Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩)
  have hzcent : z ∈ Subgroup.centralizer (Subgroup.zpowers x : Set Q) := by
    apply (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcommX)
    exact Subgroup.commutator_mem_commutator hh
      (Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩)
  have hxmul : x ^ n * z = z * x ^ n :=
    Subgroup.mem_centralizer_iff.mp hzcent (x ^ n)
      (Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩)
  have hxconj : x ^ n * z * (x ^ n)⁻¹ = z := by
    rw [hxmul]
    group
  have hyconj : y ^ n * z * (y ^ n)⁻¹ = z := by
    rw [← hconj n z hzH]
    exact hxconj
  have hymul : y ^ n * z = z * y ^ n := by
    calc
      y ^ n * z = (y ^ n * z * (y ^ n)⁻¹) * y ^ n := by group
      _ = z * y ^ n := by rw [hyconj]
  rw [hcommEq]
  exact hymul

theorem dsa_commutator_eq_top_of_quotient {H : Type} [Group H] (N : Subgroup H) [N.Normal]
    (hN : N ≤ commutator H) (hq : commutator (H ⧸ N) = ⊤) : commutator H = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hmap : (commutator H).map (QuotientGroup.mk' N) = commutator (H ⧸ N) := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
  have hx : QuotientGroup.mk' N x ∈ (commutator H).map (QuotientGroup.mk' N) := by
    rw [hmap, hq]
    exact Subgroup.mem_top _
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
  have hyN : y⁻¹ * x ∈ N := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hyx
    exact hyx
  simpa using (commutator H).mul_mem hy (hN hyN)

open scoped commutatorElement in
theorem e6TwoLeaf_comap_center_eq_center_of_perfect {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hker : f.ker ≤ Subgroup.center G)
    (hperf : commutator G = ⊤) :
    (Subgroup.center H).comap f = Subgroup.center G := by
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_comap] at hx
    have hval : ∀ g : G, ⁅x, g⁆ ∈ Subgroup.center G := by
      intro g
      apply hker
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp hx (f g)).symm
    have hmul : ∀ g h : G, ⁅x, g * h⁆ = ⁅x, g⁆ * ⁅x, h⁆ := by
      intro g h
      have hc : ⁅x, h⁆ ∈ Subgroup.center G := hval h
      have hac : x * h = ⁅x, h⁆ * h * x := by
        rw [commutatorElement_def]; group
      have hab : x * g = ⁅x, g⁆ * g * x := by
        rw [commutatorElement_def]; group
      have hk := Subgroup.mem_center_iff.1 hc
      generalize ⁅x, h⁆ = k at hac hk ⊢
      have e : ⁅x, g * h⁆ * ((g * h) * x) = x * (g * h) := by
        rw [commutatorElement_def]; group
      have e' : x * (g * h) = ⁅x, g⁆ * k * ((g * h) * x) := by
        calc x * (g * h) = (x * g) * h := by group
          _ = ⁅x, g⁆ * g * (x * h) := by rw [hab]; group
          _ = ⁅x, g⁆ * g * (k * h * x) := by rw [hac]
          _ = ⁅x, g⁆ * (g * k) * h * x := by group
          _ = ⁅x, g⁆ * (k * g) * h * x := by rw [hk g]
          _ = ⁅x, g⁆ * k * ((g * h) * x) := by group
      rw [e'] at e
      exact mul_right_cancel e
    let ψ : G →* G :=
      { toFun := fun g => ⁅x, g⁆
        map_one' := by simp [commutatorElement_def]
        map_mul' := hmul }
    have hψker : commutator G ≤ ψ.ker := by
      rw [_root_.commutator_def G]
      rw [Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker]
      change ψ ⁅a, b⁆ = 1
      rw [map_commutatorElement ψ a b]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (hval a) (ψ b)).symm
    rw [hperf] at hψker
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : ⁅x, g⁆ = 1 := hψker (Subgroup.mem_top g)
    exact (commutatorElement_eq_one_iff_mul_comm.mp hg).symm
  · intro x hx
    rw [Subgroup.mem_comap]
    exact Subgroup.map_center_le_center (f := f) hf (Subgroup.mem_map_of_mem f hx)

theorem eq_bot_of_perfect_of_le_center {X : Type*} [Group X] {A B : Subgroup X}
    (hA : ⁅A, A⁆ = A) (h : A ≤ (Subgroup.center ↥B).map B.subtype) : A = ⊥ := by
  have hcomm : ⁅A, A⁆ = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro a ha
    rw [Subgroup.mem_centralizer_iff]
    intro b hb
    obtain ⟨z, hz, rfl⟩ := h ha
    obtain ⟨w, -, rfl⟩ := h hb
    exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hz w)
  rw [← hA, hcomm]

theorem eq_of_forall_inv_mul_mem_of_perfect {L' : Type} [Group L'] {Z : Subgroup L'}
    (hZ : Z ≤ Subgroup.center L') (hperf : commutator L' = ⊤) {φ₁ φ₂ : MulAut L'}
    (h : ∀ l, (φ₁ l)⁻¹ * φ₂ l ∈ Z) : φ₁ = φ₂ := by
  have hcen : ∀ y ∈ Z, ∀ g : L', g * y = y * g := fun y hy g =>
    Subgroup.mem_center_iff.mp (hZ hy) g
  let : CommGroup Z :=
    { (inferInstance : Group Z) with mul_comm := fun x y => Subtype.ext (hcen y y.2 x) }
  let f : L' →* Z :=
    { toFun := fun l => ⟨(φ₁ l)⁻¹ * φ₂ l, h l⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun l m => Subtype.ext (by
        show (φ₁ (l * m))⁻¹ * φ₂ (l * m) = (φ₁ l)⁻¹ * φ₂ l * ((φ₁ m)⁻¹ * φ₂ m)
        have hc := hcen _ (h l) (φ₁ m)⁻¹
        calc (φ₁ (l * m))⁻¹ * φ₂ (l * m) = (φ₁ m)⁻¹ * ((φ₁ l)⁻¹ * φ₂ l) * φ₂ m := by
              rw [map_mul, map_mul]; group
          _ = (φ₁ l)⁻¹ * φ₂ l * (φ₁ m)⁻¹ * φ₂ m := by rw [hc]
          _ = (φ₁ l)⁻¹ * φ₂ l * ((φ₁ m)⁻¹ * φ₂ m) := by group) }
  have hf : ∀ l, f l = 1 := fun l =>
    Group.Abelianization.commutator_le_ker f (by rw [hperf]; exact Subgroup.mem_top l)
  ext l
  exact inv_mul_eq_one.mp (congrArg Subtype.val (hf l))

open scoped commutatorElement in
theorem excRee_quotient_comm_of_commutator_le {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    (h : commutator G ≤ H) : ∀ x y : G ⧸ H, x * y = y * x := by
  intro x y
  induction x using QuotientGroup.induction_on with | H x => ?_
  induction y using QuotientGroup.induction_on with | H y => ?_
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have h1 : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
  rw [h1]
  exact h (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

lemma feomegm_aux_map_commutator_subgroup_le {G H : Type*} [Group G] [Group H]
    (f : G →* H) : (_root_.commutator G).map f ≤ _root_.commutator H := by
  rw [map_commutator_eq]
  exact Subgroup.commutator_mono le_top le_top

theorem fix_of_comm_central {H : Type*} [Group H] {I : Subgroup H}
    (hperf : commutator ↥I = ⊤) (ψ : MulAut H) (hψ : ∀ j ∈ I, ψ j ∈ I)
    (hc : ∀ j ∈ I, ∀ k ∈ I, (j * (ψ j)⁻¹) * k = k * (j * (ψ j)⁻¹)) : ∀ j ∈ I, ψ j = j := by
  have hmem : ∀ j : ↥I, (j : H) * (ψ j)⁻¹ ∈ I := fun j =>
    I.mul_mem j.2 (I.inv_mem (hψ j j.2))
  have hcen : ∀ j : ↥I, (⟨_, hmem j⟩ : ↥I) ∈ Subgroup.center ↥I := fun j =>
    Subgroup.mem_center_iff.mpr fun k => Subtype.ext (hc j j.2 k k.2).symm
  let δ : ↥I →* ↥(Subgroup.center ↥I) :=
    { toFun := fun j => ⟨⟨_, hmem j⟩, hcen j⟩
      map_one' := by
        apply Subtype.ext; apply Subtype.ext
        simp
      map_mul' := fun j k => by
        apply Subtype.ext; apply Subtype.ext
        have hk := hc k k.2 (ψ j)⁻¹ (I.inv_mem (hψ j j.2))
        show (j : H) * k * (ψ (j * k))⁻¹ = (j : H) * (ψ j)⁻¹ * ((k : H) * (ψ k)⁻¹)
        rw [map_mul, mul_inv_rev]
        calc (j : H) * k * ((ψ k)⁻¹ * (ψ j)⁻¹) = j * ((k * (ψ k)⁻¹) * (ψ j)⁻¹) := by group
          _ = j * ((ψ j)⁻¹ * (k * (ψ k)⁻¹)) := by rw [hk]
          _ = j * (ψ j)⁻¹ * (k * (ψ k)⁻¹) := by group }
  have hker : commutator ↥I ≤ δ.ker := Group.Abelianization.commutator_le_ker δ
  rw [hperf] at hker
  intro j hj
  have h1 : δ ⟨j, hj⟩ = 1 := MonoidHom.mem_ker.mp (hker (Subgroup.mem_top _))
  have h2 : (j : H) * (ψ j)⁻¹ = 1 := congrArg (fun y : ↥(Subgroup.center ↥I) => ((y : ↥I) : H)) h1
  exact (mul_inv_eq_one.mp h2).symm

open scoped Pointwise commutatorElement in
/-- Transport of commutator triviality through `subgroupOf`. -/
theorem fstar_commutator_subgroupOf_eq_bot_iff_of_le
    {G : Type u} [Group G] {A B H : Subgroup G}
    (hAH : A ≤ H) (hBH : B ≤ H) :
    ⁅A.subgroupOf H, B.subgroupOf H⁆ = ⊥ ↔ ⁅A, B⁆ = ⊥ := by
  constructor
  · intro hbot
    have hmap : (⁅A.subgroupOf H, B.subgroupOf H⁆).map H.subtype = ⊥ := by
      rw [hbot]
      exact Subgroup.map_bot H.subtype
    have hm : ⁅(A.subgroupOf H).map H.subtype, (B.subgroupOf H).map H.subtype⁆ = ⊥ := by
      rw [← Subgroup.map_commutator (H₁ := A.subgroupOf H) (H₂ := B.subgroupOf H) (f := H.subtype)]
      exact hmap
    have hA : (A.subgroupOf H).map H.subtype = A := Subgroup.map_subgroupOf_eq_of_le hAH
    have hB : (B.subgroupOf H).map H.subtype = B := Subgroup.map_subgroupOf_eq_of_le hBH
    simpa [hA, hB] using hm
  · intro hbot
    have hm : (⁅A.subgroupOf H, B.subgroupOf H⁆).map H.subtype = ⊥ := by
      rw [Subgroup.map_commutator (H₁ := A.subgroupOf H) (H₂ := B.subgroupOf H) (f := H.subtype)]
      rw [Subgroup.map_subgroupOf_eq_of_le hAH, Subgroup.map_subgroupOf_eq_of_le hBH]
      exact hbot
    exact (Subgroup.map_eq_bot_iff_of_injective (H := ⁅A.subgroupOf H, B.subgroupOf H⁆)
      (f := H.subtype) (hf := H.subtype_injective)).mp hm

theorem ggAKF_eq_of_mem_center {H : Type*} [Group H] (hH : commutator H = ⊤)
    (α : H →* H) (h : ∀ x : H, x⁻¹ * α x ∈ Subgroup.center H) (x : H) : α x = x := by
  let c : H →* Subgroup.center H :=
    { toFun := fun x => ⟨x⁻¹ * α x, h x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => by
        apply Subtype.ext
        have hc : y⁻¹ * (x⁻¹ * α x) = x⁻¹ * α x * y⁻¹ := Subgroup.mem_center_iff.mp (h x) y⁻¹
        change (x * y)⁻¹ * α (x * y) = x⁻¹ * α x * (y⁻¹ * α y)
        rw [map_mul, mul_inv_rev]
        calc y⁻¹ * x⁻¹ * (α x * α y) = y⁻¹ * (x⁻¹ * α x) * α y := by group
          _ = x⁻¹ * α x * y⁻¹ * α y := by rw [hc]
          _ = x⁻¹ * α x * (y⁻¹ * α y) := by group }
  have hle : commutator H ≤ c.ker := Group.Abelianization.commutator_le_ker c
  rw [hH] at hle
  have hx : c x = 1 := MonoidHom.mem_ker.mp (hle (Subgroup.mem_top x))
  have hx' : x⁻¹ * α x = 1 := congrArg Subtype.val hx
  exact (inv_mul_eq_one.mp hx').symm

theorem ggCommutator_subgroupOf {A : Type} [Group A] (K : Subgroup A) :
    ⁅K, K⁆.subgroupOf K = commutator K := by
  rw [← Subgroup.map_subtype_commutator K]
  exact Subgroup.comap_map_eq_self_of_injective K.subtype_injective _

theorem ggK1Dt_commutator_equiv {G B : Type} [Group G] [Group B] {A : Subgroup G}
    (φ : ↥A ≃* B) : Nonempty (↥⁅A, A⁆ ≃* ↥(commutator B)) := by
  have e1 : ↥(commutator ↥A) ≃* ↥⁅A, A⁆ :=
    (Subgroup.equivMapOfInjective (commutator ↥A) A.subtype Subtype.val_injective).trans
      (MulEquiv.subgroupCongr (Subgroup.map_subtype_commutator A))
  exact ⟨e1.symm.trans (MulEquiv.commutatorCongr φ)⟩

theorem ggL45_commutator_eq_top_of_centerQuot {K R : Type*} [Group K] [Group R]
    (hK : commutator K = ⊤) (θ : K ⧸ Subgroup.center K ≃* R) : commutator R = ⊤ := by
  have : Group.IsPerfect K := Group.isPerfect_def.mpr hK
  have hQ : Group.IsPerfect (K ⧸ Subgroup.center K) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' (Subgroup.center K))
      (QuotientGroup.mk'_surjective (Subgroup.center K))
  exact (Group.IsPerfect.ofSurjective (f := θ.toMonoidHom) θ.surjective).commutator_eq_top

open Subgroup in
theorem ggTriD4InnerCompAux_quot_equiv {Y S : Type} [Group Y] [Group S] (φ : Y ≃* S) (Z : Subgroup S)
    [Z.Normal] (hZ : center S = Z) : Nonempty (Y ⧸ center Y ≃* S ⧸ Z) :=
  ⟨QuotientGroup.congr (center Y) Z φ (by rw [Subgroup.map_center_eq φ, hZ])⟩

open scoped commutatorElement in
theorem ggrk_mem_center_of_commutator_mem_center {G : Type*} [Group G]
    (hG : commutator G = ⊤) {g : G} (hc : ∀ x : G, ⁅g, x⁆ ∈ Subgroup.center G) :
    g ∈ Subgroup.center G := by
  have hmul : ∀ x y : G, ⁅g, x * y⁆ = ⁅g, x⁆ * ⁅g, y⁆ := by
    intro x y
    have hxc : x * ⁅g, y⁆ = ⁅g, y⁆ * x := Subgroup.mem_center_iff.mp (hc y) x
    have hcx : ⁅g, y⁆ * x⁻¹ = x⁻¹ * ⁅g, y⁆ := by
      calc ⁅g, y⁆ * x⁻¹ = x⁻¹ * (x * ⁅g, y⁆) * x⁻¹ := by group
        _ = x⁻¹ * (⁅g, y⁆ * x) * x⁻¹ := by rw [hxc]
        _ = x⁻¹ * ⁅g, y⁆ := by group
    rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
    calc g * (x * y) * g⁻¹ * (x * y)⁻¹
        = g * x * (g⁻¹ * (g * y * g⁻¹ * y⁻¹)) * x⁻¹ := by group
      _ = g * x * g⁻¹ * (⁅g, y⁆ * x⁻¹) := by rw [commutatorElement_def]; group
      _ = g * x * g⁻¹ * (x⁻¹ * ⁅g, y⁆) := by rw [hcx]
      _ = g * x * g⁻¹ * x⁻¹ * (g * y * g⁻¹ * y⁻¹) := by rw [commutatorElement_def]; group
  have hinv : ∀ u : G, ⁅g, u⁻¹⁆ * ⁅g, u⁆ = 1 := by
    intro u
    have h := hmul u⁻¹ u
    rw [inv_mul_cancel, commutatorElement_one_right] at h
    exact h.symm
  have hpow : ∀ x : G, ⁅g, x⁆ = 1 := by
    intro x
    have hx : x ∈ commutator G := by rw [hG]; exact Subgroup.mem_top x
    change x ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ at hx
    rw [Subgroup.commutator_def] at hx
    induction hx using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨a, -, b, -, rfl⟩ := hw
      have hp : ⁅g, a⁆ * ⁅g, b⁆ = ⁅g, b⁆ * ⁅g, a⁆ :=
        Subgroup.mem_center_iff.mp (hc b) _
      have hpi : ⁅g, a⁻¹⁆ = ⁅g, a⁆⁻¹ := eq_inv_of_mul_eq_one_left (hinv a)
      have hqi : ⁅g, b⁻¹⁆ = ⁅g, b⁆⁻¹ := eq_inv_of_mul_eq_one_left (hinv b)
      rw [commutatorElement_def a b, hmul, hmul, hmul, hpi, hqi]
      calc ⁅g, a⁆ * ⁅g, b⁆ * ⁅g, a⁆⁻¹ * ⁅g, b⁆⁻¹
          = ⁅g, b⁆ * ⁅g, a⁆ * ⁅g, a⁆⁻¹ * ⁅g, b⁆⁻¹ := by rw [hp]
        _ = 1 := by group
    | one => simp
    | mul x y _ _ hx hy => rw [hmul, hx, hy, one_mul]
    | inv x _ hx =>
      have := hinv x
      rw [hx, mul_one] at this
      exact this
  refine Subgroup.mem_center_iff.mpr fun x => ?_
  exact (commutatorElement_eq_one_iff_mul_comm.mp (hpow x)).symm

theorem gkC_commutator_map_top_of_surjective {L L' : Type} [Group L] [Group L']
    (f : L →* L') (hf : Function.Surjective f) (h : commutator L = ⊤) :
    commutator L' = ⊤ := by
  have hperf : Group.IsPerfect L := Group.isPerfect_def.mpr h
  exact (Group.IsPerfect.ofSurjective (f := f) hf).commutator_eq_top

theorem internal_commutator_central_of_ambient {group : Type*} [Group group]
    (subgroup : Subgroup group)
    (central : ⁅subgroup, subgroup⁆ ≤ Subgroup.centralizer (subgroup : Set group)) :
    commutator subgroup ≤ Subgroup.center subgroup := by
  intro element element_mem
  have image_mem : element.val ∈ ⁅subgroup, subgroup⁆ := by
    rw [← Subgroup.map_subtype_commutator]
    exact Subgroup.mem_map.mpr ⟨element, element_mem, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro other
  exact Subtype.ext (Subgroup.mem_centralizer_iff.mp (central image_mem) other.val other.property)

open scoped Pointwise commutatorElement in
open Subgroup in
theorem isPerfect_normalClosure_of_perfect {Q : Type*} [Group Q] {N : Subgroup Q} (hN : ⁅N, N⁆ = N) :
    ⁅normalClosure (N : Set Q), normalClosure (N : Set Q)⁆ = normalClosure (N : Set Q) := by
  apply le_antisymm (Subgroup.commutator_le_self _)
  have : (normalClosure (N : Set Q)).Normal := Subgroup.normalClosure_normal
  have : ⁅normalClosure (N : Set Q), normalClosure (N : Set Q)⁆.Normal := inferInstance
  refine normalClosure_le_normal fun x hx => ?_
  have : x ∈ ⁅N, N⁆ := by rw [hN]; exact hx
  exact commutator_mono subset_normalClosure subset_normalClosure this

open scoped commutatorElement in
open Subgroup in
theorem k891ybarqs_kernel_center_of_commutator_le {X Y : Type} [Group X] [Group Y]
    (O : Subgroup X) [O.Normal] (φ : X →* Y) (hO : O ≤ φ.ker)
    (hcomm : ⁅φ.ker, ⊤⁆ ≤ O) :
    (QuotientGroup.lift O φ hO).ker ≤ center (X ⧸ O) := by
  rw [QuotientGroup.ker_lift]
  rintro _ ⟨k, hk, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨y', rfl⟩ := QuotientGroup.mk'_surjective O y
  have hmem : ⁅k, y'⁆ ∈ O :=
    hcomm (Subgroup.commutator_mem_commutator hk (Subgroup.mem_top y'))
  have h1 : (QuotientGroup.mk' O) ⁅k, y'⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
  exact h1.symm

theorem kd_comm_of_sq {L : Type} [Group L] (hZ3 : ∀ z ∈ Subgroup.center L, z ^ 3 = 1)
    {g h : L} (hg : g ^ 2 = 1) (hh : h ^ 2 = 1)
    (hm : (g : L ⧸ Subgroup.center L) * (h : L ⧸ Subgroup.center L) =
      (h : L ⧸ Subgroup.center L) * (g : L ⧸ Subgroup.center L)) : g * h = h * g := by
  have hgg : g * g = 1 := by rw [← sq]; exact hg
  have hg' : g⁻¹ = g := inv_eq_of_mul_eq_one_right hgg
  have hh' : h⁻¹ = h := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hh)
  have hcz : g * h * g⁻¹ * h⁻¹ ∈ Subgroup.center L := by
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hm]
    group
  set c := g * h * g⁻¹ * h⁻¹ with hc_def
  have hcen : ∀ y : L, y * c = c * y := fun y => Subgroup.mem_center_iff.mp hcz y
  have hc3 : c ^ 3 = 1 := hZ3 c hcz
  have e1 : g * c * g⁻¹ = c := by rw [hcen g, mul_assoc, mul_inv_cancel, mul_one]
  have e2 : g * c * g⁻¹ = h * g * h * g := by
    have : g * c * g⁻¹ = g * g * (h * g⁻¹ * h⁻¹ * g⁻¹) := by rw [hc_def]; group
    rw [this, hgg, one_mul, hg', hh']
  have e3 : c⁻¹ = h * g * h * g := by
    have : c⁻¹ = h * g * h⁻¹ * g⁻¹ := by rw [hc_def]; group
    rw [this, hg', hh']
  have hcc : c * c = 1 := mul_eq_one_iff_inv_eq.mpr (by rw [e3, ← e2, e1])
  have hc1 : c = 1 := by
    rw [pow_three, hcc, mul_one] at hc3
    exact hc3
  calc g * h = c * (h * g) := by rw [hc_def]; group
    _ = h * g := by rw [hc1, one_mul]

theorem kgLangS1EModelDerivedAux_quot {K R : Type} [Group K] [Group R]
    (θ : K ⧸ Subgroup.center K ≃* R) (J₀ : Subgroup K) (C : Subgroup R)
    (h1 : ∀ j ∈ J₀, θ (QuotientGroup.mk j) ∈ C)
    (h2 : ∀ r ∈ C, ∃ j ∈ J₀, θ (QuotientGroup.mk j) = r)
    (h3 : ∀ j ∈ J₀, θ (QuotientGroup.mk j) = 1 ↔ ∀ j' ∈ J₀, j * j' = j' * j) :
    ∃ q : (↥J₀ ⧸ Subgroup.center ↥J₀) ≃* ↥C,
      ∀ j : ↥J₀, (q (QuotientGroup.mk j) : R) = θ (QuotientGroup.mk (j : K)) := by
  let fbase : ↥J₀ →* ↥C :=
    { toFun := fun j => ⟨θ (QuotientGroup.mk (j : K)), h1 (j : K) j.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp [map_mul]) }
  have hsurj : Function.Surjective fbase := by
    intro c
    obtain ⟨j, hj, hjc⟩ := h2 (c : R) c.2
    exact ⟨⟨j, hj⟩, Subtype.ext hjc⟩
  have hker : fbase.ker = Subgroup.center ↥J₀ := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro hx g
      have hx1 : θ (QuotientGroup.mk (x : K)) = 1 := congrArg Subtype.val hx
      exact Subtype.ext ((h3 (x : K) x.2).mp hx1 (g : K) g.2).symm
    · intro hx
      apply Subtype.ext
      show θ (QuotientGroup.mk (x : K)) = 1
      exact (h3 (x : K) x.2).mpr (fun j' hj' =>
        (congrArg Subtype.val (hx ⟨j', hj'⟩)).symm)
  let qhom : (↥J₀ ⧸ Subgroup.center ↥J₀) →* ↥C :=
    QuotientGroup.lift (Subgroup.center ↥J₀) fbase (le_of_eq hker.symm)
  have hqhom_mk : ∀ j : ↥J₀, qhom (QuotientGroup.mk j) = fbase j := by
    intro j
    rw [QuotientGroup.lift_mk]
  have hqker : qhom.ker = ⊥ := by
    ext a
    rw [Subgroup.mem_bot]
    obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective a
    rw [MonoidHom.mem_ker, hqhom_mk j, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    constructor
    · intro hfj g
      have hx1 : θ (QuotientGroup.mk (j : K)) = 1 := congrArg Subtype.val hfj
      exact Subtype.ext ((h3 (j : K) j.2).mp hx1 (g : K) g.2).symm
    · intro hj
      apply Subtype.ext
      show θ (QuotientGroup.mk (j : K)) = 1
      exact (h3 (j : K) j.2).mpr (fun j' hj' =>
        (congrArg Subtype.val (hj ⟨j', hj'⟩)).symm)
  have hqinj : Function.Injective qhom := by
    intro a b hab
    have h1 : a⁻¹ * b ∈ qhom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hab, inv_mul_cancel]
    rw [hqker, Subgroup.mem_bot] at h1
    have h2 : b = a := by simpa using congrArg (fun x => a * x) h1
    exact h2.symm
  have hqsurj : Function.Surjective qhom := by
    intro c
    obtain ⟨j, hj⟩ := hsurj c
    exact ⟨QuotientGroup.mk j, by rw [hqhom_mk j, hj]⟩
  refine ⟨MulEquiv.ofBijective qhom ⟨hqinj, hqsurj⟩, fun j => ?_⟩
  have h := congrArg Subtype.val (hqhom_mk j)
  exact h

open scoped commutatorElement in
open Subgroup in
theorem le_centralizer_of_commutator_le_center_of_perfect {H : Type*} [Group H]
    {C J : Subgroup H} (hC : ⁅C, C⁆ = C) (hCJ : ⁅C, J⁆ ≤ center H) :
    C ≤ centralizer (J : Set H) := by
  have hZC : ⁅center H, C⁆ = ⊥ := by
    rw [commutator_eq_bot_iff_le_centralizer]
    intro z hz
    rw [mem_centralizer_iff]
    intro c _
    exact mem_center_iff.1 hz c
  have h1 : ⁅⁅C, J⁆, C⁆ = ⊥ := eq_bot_iff.2 ((commutator_mono hCJ le_rfl).trans hZC.le)
  have h2 : ⁅⁅J, C⁆, C⁆ = ⊥ := by rw [commutator_comm J C]; exact h1
  have h3 := commutator_commutator_eq_bot_of_rotate h1 h2
  rw [hC] at h3
  exact commutator_eq_bot_iff_le_centralizer.1 h3

theorem le_commutator_of_perfect' {G : Type*} [Group G] {C H : Subgroup G} (hH : H ≤ C)
    (hperf : commutator ↥H = ⊤) : H ≤ ⁅C, C⁆ := by
  have h1 : ⁅H, H⁆ = H := by
    rw [← Subgroup.map_subtype_commutator H, hperf, Subgroup.map_top, Subgroup.range_subtype]
  calc H = ⁅H, H⁆ := h1.symm
    _ ≤ ⁅C, C⁆ := Subgroup.commutator_mono hH hH

open scoped commutatorElement in
lemma le_normalizer_of_commutator_self {G : Type*} [Group G] {A V : Subgroup G}
    (hVA : V ≤ A) (h : ⁅A, A⁆ ≤ V) : A ≤ Subgroup.normalizer (V : Set G) := by
  intro a ha
  have hva : ∀ v ∈ V, ⁅a, v⁆ ∈ V := fun v hv =>
    Subgroup.commutator_le.mp h a ha v (hVA hv)
  have hva' : ∀ v ∈ V, ⁅a⁻¹, v⁆ ∈ V := fun v hv =>
    Subgroup.commutator_le.mp h a⁻¹ (A.inv_mem ha) v (hVA hv)
  have hconj_a : ∀ v ∈ V, a * v * a⁻¹ ∈ V := by
    intro v hv
    have hformula : a * v * a⁻¹ = ⁅a, v⁆ * v := by
      simp only [commutatorElement_def]
      group
    rw [hformula]
    exact V.mul_mem (hva v hv) hv
  have hconj_ainv : ∀ v ∈ V, a⁻¹ * v * a ∈ V := by
    intro v hv
    have hformula : a⁻¹ * v * a = ⁅a⁻¹, v⁆ * v := by
      simp only [commutatorElement_def]
      group
    rw [hformula]
    exact V.mul_mem (hva' v hv) hv
  rw [Subgroup.mem_normalizer_iff]
  intro v
  constructor
  · intro hv
    exact hconj_a v hv
  · intro hv
    have hmem : a⁻¹ * (a * v * a⁻¹) * a ∈ V := hconj_ainv (a * v * a⁻¹) hv
    have hformula : a⁻¹ * (a * v * a⁻¹) * a = v := by group
    rwa [hformula] at hmem

open scoped commutatorElement in
lemma le_of_perfect_of_commutators {G : Type*} [Group G] {J L : Subgroup G}
    (hJ : commutator ↥J = ⊤) (h : ∀ g ∈ J, ∀ k ∈ J, ⁅g, k⁆ ∈ L) : J ≤ L := by
  have hJJ : ⁅J, J⁆ = J := by
    have h1 := congrArg (Subgroup.map J.subtype) hJ
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype] at h1
    exact h1
  rw [← hJJ]
  exact Subgroup.commutator_le.mpr h

theorem lieSEightSp_range_eq_commutator_of_perfect {X B Ab : Type*} [Group X] [Group B]
    [CommGroup Ab] (θ : X →* B) (hX : commutator X = ⊤) (D : B →* Ab) (hD : D.ker ≤ θ.range) :
    θ.range = commutator B := by
  refine le_antisymm ?_ ?_
  · rw [MonoidHom.range_eq_map, ← hX, _root_.commutator_def, Subgroup.map_commutator,
      _root_.commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  · refine le_trans ?_ hD
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)

theorem mem_commutator_subtype {G : Type*} [Group G] {Γ : Subgroup G} {y : Γ}
    (hy : (y : G) ∈ ⁅Γ, Γ⁆) : y ∈ commutator Γ := by
  rw [← Subgroup.map_subtype_commutator] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  rwa [show y = z from Subtype.ext hzy.symm]

open scoped commutatorElement in
open Subgroup in
theorem mem_normalizer_commutator_zpowers {G : Type*} [Group G] {K : Subgroup G}
    {g x : G} (hgK : g ∈ normalizer (K : Set G)) (hgx : g * x = x * g) :
    g ∈ normalizer ((⁅K, zpowers x⁆ : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq] at hgK ⊢
  rw [map_commutator, hgK, MonoidHom.map_zpowers]
  congr 2
  change g * x * g⁻¹ = x
  rw [hgx, mul_inv_cancel_right]

theorem mk_eq_one_of_commute {X : Type*} [Group X] {J : Subgroup X} {z : X} (hz : z ∈ J)
    (hc : ∀ y ∈ J, z * y = y * z) :
    ((⟨z, hz⟩ : ↥J) : ↥J ⧸ Subgroup.center ↥J) = 1 := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
  intro y
  apply Subtype.ext
  exact (hc y y.2).symm

theorem mulAut_eq_one_of_central_diff {K : Type} [Group K] (hK : commutator K = ⊤)
    (φ : MulAut K) (h : ∀ k : K, φ k * k⁻¹ ∈ Subgroup.center K) : φ = 1 := by
  let lam : K →* Subgroup.center K :=
    { toFun := fun k => ⟨φ k * k⁻¹, h k⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun a b => by
        apply Subtype.ext
        have hb := Subgroup.mem_center_iff.1 (h b)
        show φ (a * b) * (a * b)⁻¹ = (φ a * a⁻¹) * (φ b * b⁻¹)
        calc φ (a * b) * (a * b)⁻¹ = φ a * ((φ b * b⁻¹) * a⁻¹) := by rw [map_mul]; group
          _ = φ a * (a⁻¹ * (φ b * b⁻¹)) := by rw [← hb a⁻¹]
          _ = (φ a * a⁻¹) * (φ b * b⁻¹) := by group }
  have hker : commutator K ≤ lam.ker := Group.Abelianization.commutator_le_ker lam
  rw [hK] at hker
  ext k
  have h1 : lam k = 1 := hker (Subgroup.mem_top k)
  have h2 : φ k * k⁻¹ = 1 := congrArg Subtype.val h1
  show φ k = k
  exact mul_inv_eq_one.1 h2

theorem nonempty_commutator_sub_equiv {S : Type} [Group S] (J : Subgroup S) :
    Nonempty (↥⁅J, J⁆ ≃* ↥(commutator ↥J)) :=
  ⟨(((commutator ↥J).equivMapOfInjective J.subtype J.subtype_injective).trans
    (MulEquiv.subgroupCongr (Subgroup.map_subtype_commutator J))).symm⟩

theorem nonempty_quotientCenter_map_conj {G : Type} [Group G] (L : Subgroup G)
    (w : G) : Nonempty ((↥L ⧸ Subgroup.center ↥L) ≃*
      (↥(L.map (MulAut.conj w).toMonoidHom) ⧸
        Subgroup.center ↥(L.map (MulAut.conj w).toMonoidHom))) :=
  ⟨QuotientGroup.congr _ _ (L.equivMapOfInjective _ (MulAut.conj w).injective)
    (Subgroup.map_center_eq _)⟩

open Subgroup in
theorem normal_map_centralizer_subgroupOf_centralizer {Y : Type*} [Group Y] (v : Y) :
    (((centralizer {v}).map (QuotientGroup.mk' (center Y))).subgroupOf
      (centralizer {(QuotientGroup.mk v : Y ⧸ center Y)})).Normal := by
  let π : Y →* Y ⧸ center Y := QuotientGroup.mk' (center Y)
  let D : Subgroup (Y ⧸ center Y) := centralizer {π v}
  let P : Subgroup Y := D.comap π
  change (((centralizer {v}).map π).subgroupOf D).Normal
  have hCP : centralizer {v} ≤ P := by
    intro c hc
    change π c ∈ D
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      ((Subgroup.mem_centralizer_singleton_iff.mp hc).map π)
  have hCPnormal : ((centralizer {v}).subgroupOf P).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hCP, Subgroup.le_normalizer_iff]
    intro p hp c hc
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hpcomm : π p * π v = π v * π p := Subgroup.mem_centralizer_singleton_iff.mp hp
    have hπeq : π (p⁻¹ * v * p) = π v := by
      calc π (p⁻¹ * v * p)
          = (π p)⁻¹ * π v * π p := by rw [map_mul, map_mul, map_inv]
        _ = π v := by rw [mul_assoc, hpcomm.symm, ← mul_assoc, inv_mul_cancel, one_mul]
    set z : Y := p⁻¹ * v * p * v⁻¹ with hzdef
    have hz : z ∈ center Y := by
      have := (QuotientGroup.eq_iff_div_mem (N := center Y)).mp hπeq
      simpa only [div_eq_mul_inv, hzdef] using this
    have hzv : p⁻¹ * v * p = v * z := by
      rw [(Subgroup.mem_center_iff.mp hz) v, hzdef]
      group
    have hcv : c * v = v * c := Subgroup.mem_centralizer_singleton_iff.mp hc
    have hcz : c * z = z * c := (Subgroup.mem_center_iff.mp hz) c
    have hconj : c * (p⁻¹ * v * p) = (p⁻¹ * v * p) * c := by
      rw [hzv]
      calc c * (v * z) = (c * v) * z := by rw [mul_assoc]
        _ = (v * c) * z := by rw [hcv]
        _ = v * (c * z) := by rw [mul_assoc]
        _ = v * (z * c) := by rw [hcz]
        _ = (v * z) * c := by rw [← mul_assoc]
    calc (p * c * p⁻¹) * v
        = p * (c * (p⁻¹ * v * p)) * p⁻¹ := by group
      _ = p * ((p⁻¹ * v * p) * c) * p⁻¹ := by rw [hconj]
      _ = v * (p * c * p⁻¹) := by group
  let ψ : P →* D :=
    { toFun := fun p => ⟨π (p : Y), p.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨p, hp⟩ := QuotientGroup.mk'_surjective (center Y) (y : Y ⧸ center Y)
    refine ⟨⟨p, ?_⟩, ?_⟩
    · change π p ∈ D
      rw [hp]
      exact y.2
    · exact Subtype.ext hp
  have hmapnorm : (((centralizer {v}).subgroupOf P).map ψ).Normal := hCPnormal.map ψ hψ
  have heq : ((centralizer {v}).subgroupOf P).map ψ =
      ((centralizer {v}).map π).subgroupOf D := by
    ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact Subgroup.mem_map_of_mem π hc
    · intro hy
      obtain ⟨c, hc, hcπ⟩ := Subgroup.mem_map.mp hy
      exact ⟨⟨c, hCP hc⟩, hc, Subtype.ext hcπ⟩
  rw [heq] at hmapnorm
  exact hmapnorm

theorem normal_of_perfect_max {G : Type} [Group G] {X E : Subgroup G}
    (hEX : E ≤ X) (hperf : ⁅E, E⁆ = E)
    (hmax : ∀ P : Subgroup G, P ≤ X → ⁅P, P⁆ = P → P ≤ E) :
    (E.subgroupOf X).Normal := by
  refine Subgroup.Normal.mk ?_
  intro n hn g
  have hnE : (n : G) ∈ E := hn
  set P : Subgroup G := E.map (MulAut.conj (g : G)).toMonoidHom with hP
  have hPperf : ⁅P, P⁆ = P := by
    rw [hP, ← Subgroup.map_commutator, hperf]
  have hPX : P ≤ X := by
    rintro _ ⟨e, he, rfl⟩
    have hge : (g : G) ∈ X := g.2
    have heX : e ∈ X := hEX he
    show (g : G) * e * (g : G)⁻¹ ∈ X
    exact X.mul_mem (X.mul_mem hge heX) (X.inv_mem hge)
  have h1 : P ≤ E := hmax P hPX hPperf
  have h2 : (g : G) * (n : G) * (g : G)⁻¹ ∈ P := ⟨n, hnE, by simp [MulAut.conj_apply]⟩
  exact h1 h2

open scoped commutatorElement in
theorem normal_subgroupOf_commutator {Q : Type*} [Group Q] {X K : Subgroup Q}
    (hXK : X ≤ Subgroup.normalizer (K : Set Q)) : (⁅X, K⁆.subgroupOf K).Normal := by
  have hJK : ⁅X, K⁆ ≤ K := Subgroup.commutator_le.2 fun x hx k hk => by
    rw [commutatorElement_def]
    exact K.mul_mem ((Subgroup.mem_normalizer_iff.1 (hXK hx) k).1 hk) (K.inv_mem hk)
  refine (Subgroup.normal_subgroupOf_iff_le_normalizer hJK).2 fun a ha => ?_
  have key : ∀ a ∈ K, ∀ y ∈ ⁅X, K⁆, a * y * a⁻¹ ∈ ⁅X, K⁆ := by
    intro a ha
    have : ⁅X, K⁆ ≤ (⁅X, K⁆).comap (MulAut.conj a).toMonoidHom := by
      refine Subgroup.commutator_le.2 fun x hx b hb => ?_
      show a * ⁅x, b⁆ * a⁻¹ ∈ ⁅X, K⁆
      have e : a * ⁅x, b⁆ * a⁻¹ = ⁅x, a⁆⁻¹ * ⁅x, a * b⁆ := by
        simp only [commutatorElement_def]
        group
      rw [e]
      exact (⁅X, K⁆).mul_mem ((⁅X, K⁆).inv_mem (Subgroup.commutator_mem_commutator hx ha))
        (Subgroup.commutator_mem_commutator hx (K.mul_mem ha hb))
    exact fun y hy => this hy
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · exact key a ha y
  · intro h
    have := key a⁻¹ (K.inv_mem ha) _ h
    have e : a⁻¹ * (a * y * a⁻¹) * a⁻¹⁻¹ = y := by group
    rwa [e] at this

theorem orth_commutator_eq_top_of_surjective {X Y : Type*} [Group X] [Group Y]
    (hX : commutator X = ⊤) (g : X →* Y) (hg : Function.Surjective g) : commutator Y = ⊤ := by
  have h1 := congrArg (Subgroup.map g) hX
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective g hg] at h1
  rw [commutator_def]
  exact h1

theorem qd46_commutator_subgroupOf {G : Type*} [Group G] {A B H : Subgroup G}
    (hA : A ≤ H) (hB : B ≤ H) :
    ⁅A.subgroupOf H, B.subgroupOf H⁆ = (⁅A, B⁆).subgroupOf H := by
  apply Subgroup.map_injective H.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hA,
    Subgroup.map_subgroupOf_eq_of_le hB,
    Subgroup.map_subgroupOf_eq_of_le (Subgroup.commutator_le_of_le hA hB)]

theorem r4m_eq_of_mul_inv_mem_center {X : Type} [Group X] (hperf : commutator X = ⊤)
    {α β : MulAut X} (h : ∀ l : X, α l * (β l)⁻¹ ∈ Subgroup.center X) : α = β := by
  let δ : X →* X :=
    { toFun := fun l => α l * (β l)⁻¹
      map_one' := by simp
      map_mul' := fun l m => by
        have hzm : (α m * (β m)⁻¹) * (β l)⁻¹ = (β l)⁻¹ * (α m * (β m)⁻¹) :=
          (Subgroup.mem_center_iff.mp (h m) ((β l)⁻¹)).symm
        show α (l * m) * (β (l * m))⁻¹ = (α l * (β l)⁻¹) * (α m * (β m)⁻¹)
        rw [map_mul, map_mul, mul_inv_rev]
        calc α l * α m * ((β m)⁻¹ * (β l)⁻¹)
            = α l * ((α m * (β m)⁻¹) * (β l)⁻¹) := by group
          _ = α l * ((β l)⁻¹ * (α m * (β m)⁻¹)) := by rw [hzm]
          _ = (α l * (β l)⁻¹) * (α m * (β m)⁻¹) := by group }
  have hδcenter : ∀ l, δ l ∈ Subgroup.center X := h
  have hker : commutator X ≤ δ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (hδcenter b)) (δ a)
  have htop : δ.ker = ⊤ := by rw [eq_top_iff, ← hperf]; exact hker
  ext l
  have hl : l ∈ δ.ker := by rw [htop]; exact Subgroup.mem_top l
  exact mul_inv_eq_one.mp (by simpa [δ] using hl)

theorem r90e1_section_normal {G : Type} [Group G] {X Y : Subgroup G} (hYX : Y ≤ X)
    (hc : ⁅X, X⁆ ≤ Y) : (Y.subgroupOf X).Normal := by
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hYX,
    Subgroup.le_normalizer_iff_commutator_le_left]
  exact (Subgroup.commutator_mono hYX le_rfl).trans hc

theorem rckBP_ker_comp_mk_le_center {K Jb : Type*} [Group K] [Group Jb]
    (φ : K →* Jb) (hkerφ : φ.ker ≤ Subgroup.center K)
    (hZ2 : Subgroup.center (K ⧸ Subgroup.center K) = ⊥) :
    ((QuotientGroup.mk' (Subgroup.center Jb)).comp φ).ker ≤ Subgroup.center K := by
  intro x hx
  have hxφ : φ x ∈ Subgroup.center Jb := by
    have hx' : (QuotientGroup.mk' (Subgroup.center Jb)) (φ x) = 1 := hx
    exact (QuotientGroup.eq_one_iff (N := Subgroup.center Jb) (φ x)).mp hx'
  rw [Subgroup.mem_center_iff] at hxφ
  have hmkx : (QuotientGroup.mk' (Subgroup.center K)) x ∈
      Subgroup.center (K ⧸ Subgroup.center K) := by
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center K) q
    have hcomm : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center K := by
      apply hkerφ
      rw [MonoidHom.mem_ker]
      simp only [map_mul, map_inv]
      rw [(hxφ (φ y)).symm]
      group
    have h1 : (QuotientGroup.mk' (Subgroup.center K)) (x * y * x⁻¹ * y⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff (N := Subgroup.center K) _).mpr hcomm
    have h1' : (QuotientGroup.mk' (Subgroup.center K)) x *
        (QuotientGroup.mk' (Subgroup.center K)) y *
        ((QuotientGroup.mk' (Subgroup.center K)) x)⁻¹ *
        ((QuotientGroup.mk' (Subgroup.center K)) y)⁻¹ = 1 := by
      simpa only [map_mul, map_inv] using h1
    have key : (QuotientGroup.mk' (Subgroup.center K)) x *
        (QuotientGroup.mk' (Subgroup.center K)) y =
        ((QuotientGroup.mk' (Subgroup.center K)) x *
          (QuotientGroup.mk' (Subgroup.center K)) y *
          ((QuotientGroup.mk' (Subgroup.center K)) x)⁻¹ *
          ((QuotientGroup.mk' (Subgroup.center K)) y)⁻¹) *
          ((QuotientGroup.mk' (Subgroup.center K)) y *
          (QuotientGroup.mk' (Subgroup.center K)) x) := by group
    rw [key, h1', one_mul]
  rw [hZ2, Subgroup.mem_bot] at hmkx
  rw [Subgroup.mem_center_iff]
  intro y
  exact (Subgroup.mem_center_iff.mp
    ((QuotientGroup.eq_one_iff (N := Subgroup.center K) x).mp hmkx)) y

open scoped commutatorElement in
theorem rckExc_mem_center_of_commutators {A : Type} [Group A]
    (hperf : commutator A = ⊤) {N : Subgroup A} (hN : N ≤ Subgroup.center A) {x : A}
    (hx : ∀ z, ⁅x, z⁆ ∈ N) : x ∈ Subgroup.center A := by
  have : Group.IsPerfect A := ⟨hperf⟩
  have hstep : x ∈ Subgroup.upperCentralSeriesStep (Subgroup.center A) := fun z => hN (hx z)
  have h2 : Subgroup.upperCentralSeries A 2 = Subgroup.center A :=
    Group.IsPerfect.upperCentralSeries_eq_center A (by norm_num)
  refine h2 ▸ ?_
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  intro z
  rw [Subgroup.upperCentralSeries_one]
  exact hstep z

theorem s15_Three_quot_center_iso {Q T : Type} [Group Q] [Group T] (π : Q →* T)
    (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center Q)
    (hT : Subgroup.center T = ⊥) : Nonempty ((Q ⧸ Subgroup.center Q) ≃* T) := by
  have hZker : Subgroup.center Q ≤ π.ker := by
    intro z hz
    rw [MonoidHom.mem_ker]
    have hzT : π z ∈ Subgroup.center T :=
      Subgroup.map_center_le_center hπ (Subgroup.mem_map_of_mem π hz)
    rwa [hT, Subgroup.mem_bot] at hzT
  have hker_eq : π.ker = Subgroup.center Q := le_antisymm hker hZker
  refine ⟨(QuotientGroup.quotientMulEquivOfEq hker_eq.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hπ)⟩

lemma s16c1_stabilizer_map_congr {W W' : Type} [CommGroup W] [CommGroup W']
    (e : W ≃* W') (w : W) :
    (MulAction.stabilizer (MulAut W) w).map (MulAut.congr e).toMonoidHom =
      MulAction.stabilizer (MulAut W') (e w) := by
  ext φ
  rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
    MulAut.smul_def, MulAut.smul_def]
  constructor
  · intro h
    simpa [MulAut.congr, MulEquiv.trans_apply] using congrArg e h
  · intro h
    apply e.injective
    simpa [MulAut.congr, MulEquiv.trans_apply] using h

theorem s16e_core_subgroupOf_commutator_self {X : Type*} [Group X] (H : Subgroup X) :
    (⁅H, H⁆).subgroupOf H = ⁅(⊤ : Subgroup ↥H), ⊤⁆ := by
  ext x
  rw [Subgroup.mem_subgroupOf, ← Subgroup.map_subtype_commutator H, ← _root_.commutator_def,
    Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyx' : y = x := Subtype.ext hyx
    rwa [hyx'] at hy
  · intro hx
    exact ⟨x, hx, rfl⟩

open scoped commutatorElement Pointwise IsMulCommutative in
open Subgroup in
theorem s16h_dc_exists_commutator_ne_one {G : Type*} [Group G] {L Z : Subgroup G}
    (h : ⁅L, Z⁆ ≠ ⊥) : ∃ l ∈ L, ∃ z ∈ Z, ⁅l, z⁆ ≠ 1 := by
  by_contra h'
  have h'' : ∀ l, l ∈ L → ∀ z, z ∈ Z → ⁅l, z⁆ = 1 := by
    intro l hl z hz
    by_contra hne
    exact h' ⟨l, hl, z, hz, hne⟩
  have hbot : ⁅L, Z⁆ = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro l hl z hz
    rw [Subgroup.mem_bot]
    exact h'' l hl z hz
  exact h hbot

theorem s16h_hom_eq_one_of_perfect {G M : Type*} [Group G] [Group M]
    [IsMulCommutative M] (hG : commutator G = ⊤) (f : G →* M) : f = 1 := by
  have hle : commutator G ≤ f.ker := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm' (f a) (f b)
  rw [hG] at hle
  ext g
  exact MonoidHom.mem_ker.mp (hle (Subgroup.mem_top g))

theorem sp4_eq_one_of_perfect {G A : Type*} [Group G] [CommGroup A] {H : Subgroup G}
    (hH : ⁅H, H⁆ = H) (f : ↥H →* A) (x : ↥H) : f x = 1 := by
  have : Group.IsPerfect ↥H := Subgroup.isPerfect_iff.mpr hH
  have hx : x ∈ commutator ↥H := by
    rw [Group.IsPerfect.commutator_eq_top]
    exact Subgroup.mem_top x
  exact (MonoidHom.mem_ker).1 (Group.Abelianization.commutator_le_ker f hx)

theorem subsingleton_of_perfect_comm {H : Type*} [Group H] (hperf : commutator H = ⊤)
    (hc : ∀ a b : H, a * b = b * a) : Subsingleton H := by
  refine ⟨fun a b => ?_⟩
  have hbot : commutator H = ⊥ := by
    rw [commutator_def, eq_bot_iff, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hc x y
  have ha : a ∈ commutator H := hperf ▸ Subgroup.mem_top a
  have hb : b ∈ commutator H := hperf ▸ Subgroup.mem_top b
  rw [hbot, Subgroup.mem_bot] at ha hb
  rw [ha, hb]

theorem surjective_ker_of_mulEquiv {X H : Type} [Group X] [Group H]
    (e : X ⧸ Subgroup.center X ≃* H) :
    Function.Surjective (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center X))) ∧
      (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center X))).ker = Subgroup.center X := by
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := e.surjective y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center X) q
    exact ⟨x, hq⟩
  · ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      map_eq_one_iff _ e.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

theorem t112m_commutator_eq_top_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (hX : commutator X = ⊤) : commutator Y = ⊤ := by
  have : Group.IsPerfect X := Group.isPerfect_def.mpr hX
  exact (Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective).commutator_eq_top

open scoped BigOperators Pointwise commutatorElement in
theorem theorem_11_commutator_map_le
    {G : Type u} [Group G]
    (C : Subgroup G) :
    (_root_.commutator C).map C.subtype ≤ C := by
  rintro x ⟨y, _hy, rfl⟩
  exact y.property

theorem three_subgroups_mod_normal {H : Type*} [Group H] {A B C K : Subgroup H} [K.Normal]
    (hAB : ⁅⁅A, B⁆, C⁆ ≤ K) (hBC : ⁅⁅B, C⁆, A⁆ ≤ K) : ⁅⁅C, A⁆, B⁆ ≤ K := by
  have key : ∀ X : Subgroup H, X ≤ K ↔ X.map (QuotientGroup.mk' K) = ⊥ := fun X => by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [key] at hAB hBC ⊢
  simp only [Subgroup.map_commutator] at hAB hBC ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate hAB hBC

lemma u3main_mem_center_of_commutator_mem_center {H : Type*} [Group H]
    (hH : commutator H = ⊤) {x : H}
    (hx : ∀ y : H, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center H) : x ∈ Subgroup.center H := by
  let φ : H →* Subgroup.center H :=
    { toFun := fun y => ⟨x * y * x⁻¹ * y⁻¹, hx y⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun y z => by
        apply Subtype.ext
        have hb := (Subgroup.mem_center_iff.1 (hx z)) y⁻¹
        change x * (y * z) * x⁻¹ * (y * z)⁻¹ = (x * y * x⁻¹ * y⁻¹) * (x * z * x⁻¹ * z⁻¹)
        calc x * (y * z) * x⁻¹ * (y * z)⁻¹
            = x * y * x⁻¹ * ((x * z * x⁻¹ * z⁻¹) * y⁻¹) := by group
          _ = x * y * x⁻¹ * (y⁻¹ * (x * z * x⁻¹ * z⁻¹)) := by rw [← hb]
          _ = (x * y * x⁻¹ * y⁻¹) * (x * z * x⁻¹ * z⁻¹) := by group }
  have hle : commutator H ≤ φ.ker := Group.Abelianization.commutator_le_ker φ
  rw [hH] at hle
  rw [Subgroup.mem_center_iff]
  intro y
  have h1 : φ y = 1 := hle (Subgroup.mem_top y)
  have h2 := congrArg Subtype.val h1
  change x * y * x⁻¹ * y⁻¹ = 1 at h2
  calc y * x = (x * y * x⁻¹ * y⁻¹)⁻¹ * (x * y) := by group
    _ = x * y := by rw [h2]; simp

theorem w16f_comm_of_commutator_eq_bot {T : Type} [CommGroup T]
    {A B : Subgroup (MulAut T)} (h : ⁅A, B⁆ = ⊥) {a b : MulAut T}
    (ha : a ∈ A) (hb : b ∈ B) : a * b = b * a := by
  have h2 : a ∈ Subgroup.centralizer (B : Set (MulAut T)) :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h) ha
  exact (Subgroup.mem_centralizer_iff.mp h2 b hb).symm

lemma y10xD_commutator_le_of_le {J : Type} [Group J] {F K : Subgroup J}
    (h : F ≤ K) : ⁅F, F⁆ ≤ K := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem (h ha) (h hb)) (K.inv_mem (h ha))) (K.inv_mem (h hb))

theorem y10xD_commutator_surj {A B : Type} [Group A] [Group B] {f : A →* B}
    (hf : Function.Surjective f) (h : commutator A = ⊤) : commutator B = ⊤ := by
  have key : (commutator A).map f = commutator B := by
    rw [commutator_def A, commutator_def B, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective f hf]
  rw [← key, h]
  exact Subgroup.map_top_of_surjective f hf

section

open Equiv Equiv.Perm
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem characteristic_commutator_subgroupOf {P E : Subgroup G} (hEP : E ≤ P)
    (hE : (E.subgroupOf P).Characteristic) : ((⁅E, P⁆).subgroupOf P).Characteristic := by
  have h : (⁅E, P⁆).subgroupOf P = ⁅E.subgroupOf P, (⊤ : Subgroup P)⁆ := by
    have hmap : ⁅E.subgroupOf P, (⊤ : Subgroup P)⁆.map P.subtype = ⁅E, P⁆ := by
      rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hEP,
        ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rw [← hmap, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective P.subtype_injective]
  rw [h]
  infer_instance

end

section

open Pointwise
variable {X : Type*} [Group X] {L : Subgroup X}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem commutator_eq_subgroupOf_commutator (L : Subgroup X) :
    _root_.commutator ↥L = ⁅L, L⁆.subgroupOf L := by
  rw [Subgroup.subgroupOf, ← Subgroup.map_subtype_commutator L,
    Subgroup.comap_map_eq_self_of_injective L.subtype_injective]

end

section

open Subgroup
variable {F : Type*} [Group F]

theorem mem_centralizer_of_commutator_le {L M : Subgroup F} (hL : ⁅L, L⁆ = L)
    (hLM : M ≤ centralizer (L : Set F)) {g : F} (hg : ⁅L, zpowers g⁆ ≤ M) :
    g ∈ centralizer (L : Set F) := by
  have hML : ⁅M, L⁆ = ⊥ := (commutator_eq_bot_iff_le_centralizer).mpr hLM
  have h1 : ⁅⁅L, zpowers g⁆, L⁆ = ⊥ := le_bot_iff.mp (hML ▸ commutator_mono hg le_rfl)
  have h2 : ⁅⁅zpowers g, L⁆, L⁆ = ⊥ := by rw [commutator_comm (zpowers g) L]; exact h1
  have h3 : ⁅⁅L, L⁆, zpowers g⁆ = ⊥ := commutator_commutator_eq_bot_of_rotate h1 h2
  rw [hL, commutator_eq_bot_iff_le_centralizer] at h3
  rw [mem_centralizer_iff]
  intro l hl
  exact ((mem_centralizer_iff.mp (h3 hl)) g (mem_zpowers g)).symm

end

section

open Subgroup
variable {G : Type*} [Group G] {S : Subgroup G}

theorem commutator_self_subgroupOf_self : ⁅S, S⁆.subgroupOf S = commutator S := by
  rw [← map_subtype_commutator]
  exact comap_map_eq_self_of_injective S.subtype_injective _

end

section

open Subgroup
variable {G : Type*} {H : Type*} [Group G] [Group H]

theorem mk_mem_center_of_mem_center {A : Subgroup G} [A.Normal] {z : G} (hz : z ∈ center G) :
    (z : G ⧸ A) ∈ center (G ⧸ A) := by
  rw [mem_center_iff]
  intro y
  induction y using QuotientGroup.induction_on with
  | H g =>
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, (mem_center_iff.1 hz g)]

end

section

open Subgroup
variable {G : Type} {H : Type} [Group G] [Group H]

theorem commutator_map_mulEquiv_self (e : G ≃* H) {I : Subgroup G} (hI : ⁅I, I⁆ = I) :
    ⁅I.map e.toMonoidHom, I.map e.toMonoidHom⁆ = I.map e.toMonoidHom := by
  rw [← Subgroup.map_commutator, hI]

end

section

open Subgroup
variable {X : Type*} [Group X]

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem closure_conj_commutator_eq_commutator (J D : Subgroup G) :
    closure {y | ∃ j ∈ J, ∃ d ∈ D, y = j⁻¹ * d⁻¹ * j * d} = ⁅J, D⁆ := by
  rw [Subgroup.commutator_def]
  congr 1
  ext y
  constructor
  · rintro ⟨j, hj, d, hd, rfl⟩
    exact ⟨j⁻¹, inv_mem hj, d⁻¹, inv_mem hd, by rw [commutatorElement_def, inv_inv, inv_inv]⟩
  · rintro ⟨j, hj, d, hd, rfl⟩
    exact ⟨j⁻¹, inv_mem hj, d⁻¹, inv_mem hd, by rw [commutatorElement_def, inv_inv, inv_inv]⟩

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {H : Type*} [Group H] [Finite H]

omit [Finite H] in
theorem eq_bot_of_commutator_eq_self_of_le_centralizer {P : Subgroup H}
    (hP : ⁅P, P⁆ = P) (h : P ≤ Subgroup.centralizer (P : Set H)) : P = ⊥ := by
  have hbot : ⁅P, P⁆ = ⊥ := Subgroup.commutator_eq_bot_iff_le_centralizer.mpr h
  rw [← hP]
  exact hbot

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type u} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem le_normalizer_commutator_of_le_normalizer₂ {A B C : Subgroup G}
    (hA : C ≤ normalizer (A : Set G)) (hB : C ≤ normalizer (B : Set G)) :
    C ≤ normalizer ((⁅A, B⁆ : Subgroup G) : Set G) := fun g hg => by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_commutator,
    Subgroup.mem_normalizer_iff_map_conj_eq.1 (hA hg),
    Subgroup.mem_normalizer_iff_map_conj_eq.1 (hB hg)]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_eq_bot_of_commutator_commutator {P L : Subgroup G} (hL : ⁅L, L⁆ = L)
    (h : ⁅⁅P, L⁆, L⁆ = ⊥) : ⁅P, L⁆ = ⊥ := by
  have h2 : ⁅⁅L, P⁆, L⁆ = ⊥ := by rw [Subgroup.commutator_comm L P]; exact h
  have h3 : ⁅⁅L, L⁆, P⁆ = ⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate h2 h
  rw [hL, Subgroup.commutator_comm] at h3
  exact h3

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem cf_mem_normalizer_commutator {x : G} {H K : Subgroup G} (hH : x ∈ normalizer (H : Set G))
    (hK : x ∈ normalizer (K : Set G)) : x ∈ normalizer ((⁅H, K⁆ : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hH hK ⊢
  rw [Subgroup.map_commutator, hH, hK]

lemma sevenTwelveRoot_commutator_normal (H : Subgroup G) :
    H ≤ Subgroup.normalizer ((⁅H, H⁆ : Subgroup G) : Set G) := by
  have key : ∀ l ∈ H, ∀ x ∈ ⁅H, H⁆, l * x * l⁻¹ ∈ ⁅H, H⁆ := by
    intro l hl x hx
    rw [Subgroup.commutator_def] at hx
    refine Subgroup.closure_induction (p := fun y _ => l * y * l⁻¹ ∈ ⁅H, H⁆) ?_ ?_ ?_ ?_ hx
    · rintro y ⟨a, ha, b, hb, rfl⟩
      have hmem := Subgroup.commutator_mem_commutator (H₁ := H) (H₂ := H)
        (H.mul_mem (H.mul_mem hl ha) (H.inv_mem hl))
        (H.mul_mem (H.mul_mem hl hb) (H.inv_mem hl))
      have heq : l * ⁅a, b⁆ * l⁻¹ = ⁅l * a * l⁻¹, l * b * l⁻¹⁆ := by
        rw [commutatorElement_def, commutatorElement_def]
        group
      rwa [heq]
    · simp
    · intro y z hy hz hypy hypz
      have heq : l * (y * z) * l⁻¹ = (l * y * l⁻¹) * (l * z * l⁻¹) := by group
      rw [heq]
      exact mul_mem hypy hypz
    · intro y hy hypy
      have heq : l * y⁻¹ * l⁻¹ = (l * y * l⁻¹)⁻¹ := by group
      rw [heq]
      exact inv_mem hypy
  intro l hl
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact key l hl x hx
  · intro hx
    have hmem : l⁻¹ * (l * x * l⁻¹) * (l⁻¹)⁻¹ ∈ ⁅H, H⁆ :=
      key l⁻¹ (H.inv_mem hl) (l * x * l⁻¹) hx
    convert hmem using 1
    group

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_map_quot {S K W : Subgroup G} [(W.subgroupOf S).Normal] (hKS : K ≤ S)
    (hKperf : ⁅K, K⁆ = K) :
    ⁅(K.subgroupOf S).map (QuotientGroup.mk' (W.subgroupOf S)),
      (K.subgroupOf S).map (QuotientGroup.mk' (W.subgroupOf S))⁆ =
      (K.subgroupOf S).map (QuotientGroup.mk' (W.subgroupOf S)) := by
  have hsub : ⁅K.subgroupOf S, K.subgroupOf S⁆ = (⁅K, K⁆).subgroupOf S := by
    refine Subgroup.map_injective S.subtype_injective ?_
    rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hKS,
      Subgroup.map_subgroupOf_eq_of_le (by rw [hKperf]; exact hKS), hKperf]
  rw [← Subgroup.map_commutator, hsub, hKperf]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem res1U3T_commutator_self_characteristic (R : Subgroup G) :
    ((⁅R, R⁆ : Subgroup G).subgroupOf R).Characteristic := by
  have hc : (⁅(⊤ : Subgroup R), (⊤ : Subgroup R)⁆).Characteristic := inferInstance
  have hmap : (⁅(⊤ : Subgroup R), (⊤ : Subgroup R)⁆).map R.subtype = ⁅R, R⁆ := by
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have : (⁅R, R⁆ : Subgroup G).subgroupOf R = ⁅(⊤ : Subgroup R), (⊤ : Subgroup R)⁆ := by
    rw [← hmap]
    exact Subgroup.comap_map_eq_self_of_injective R.subtype_injective _
  rw [this]
  exact hc

theorem three_subgroup_lemma {X Y Z : Subgroup G} (h1 : ⁅⁅X, Y⁆, Z⁆ = ⊥) (h2 : ⁅⁅Y, Z⁆, X⁆ = ⊥) :
    ⁅⁅Z, X⁆, Y⁆ = ⊥ :=
  Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem r187_conj_mem {X Y : Subgroup G} {g : G}
    (h : ∀ q ∈ X, ∀ z ∈ Y, g * ⁅q, z⁆ * g⁻¹ ∈ ⁅X, Y⁆) :
    ∀ x ∈ ⁅X, Y⁆, g * x * g⁻¹ ∈ ⁅X, Y⁆ := by
  have hle : ⁅X, Y⁆ ≤ ⁅X, Y⁆.comap (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.commutator_le]
    intro q hq z hz
    exact h q hq z hz
  intro x hx
  exact hle hx

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} [(Q.subgroupOf M).Normal]

omit [Finite G] in
theorem caseA2_commute_iff (x y : M) :
    Commute (QuotientGroup.mk' (Q.subgroupOf M) x) (QuotientGroup.mk' (Q.subgroupOf M) y) ↔
      ⁅(x : G), (y : G)⁆ ∈ Q := by
  have h := map_commutatorElement (QuotientGroup.mk' (Q.subgroupOf M)) x y
  rw [Commute, SemiconjBy, ← commutatorElement_eq_one_iff_mul_comm, ← h]
  exact ⟨fun h1 => Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h1),
    fun h1 => (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr h1)⟩

end

section

open scoped commutatorElement
variable {GroupType : Type groupUniverse} [Group GroupType]

theorem intersection_normal_in_normal (target normal : Subgroup GroupType)
    (derived_le : ⁅normal, normal⁆ ≤ target) :
    normal ≤ Subgroup.normalizer ((target ⊓ normal : Subgroup GroupType) : Set GroupType) := by
  apply Subgroup.le_normalizer_iff_commutator_le_left.mpr
  apply le_inf
  · exact (Subgroup.commutator_mono inf_le_right le_rfl).trans derived_le
  · exact (Subgroup.commutator_mono inf_le_right le_rfl).trans (Subgroup.commutator_le_self normal)

end

section

open scoped commutatorElement
variable {X : Type} [Group X]

theorem map_commutator_eq_of_surjective {Y : Type*} [Group Y] {f : X →* Y}
    (hf : Function.Surjective f) : (commutator X).map f = commutator Y := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, commutator_def]

end

section

open scoped commutatorElement IsMulCommutative
variable {G : Type*} [Group G]

theorem normalizes_commutator_pair (H P Q : Subgroup G)
    (hHP : H ≤ Subgroup.normalizer (P : Set G)) (hHQ : H ≤ Subgroup.normalizer (Q : Set G)) :
    H ≤ Subgroup.normalizer ((⁅P, Q⁆ : Subgroup G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  rw [Subgroup.map_commutator]
  rw [(Subgroup.mem_normalizer_iff_map_conj_eq.mp (hHP hh)),
    (Subgroup.mem_normalizer_iff_map_conj_eq.mp (hHQ hh))]

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G]

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G]

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem close16_commutator_le_of_subgroupOf {X C : Subgroup G} (hCX : C ≤ X)
    (h : ⁅(⊤ : Subgroup ↥X), ⊤⁆ ≤ C.subgroupOf X) : ⁅X, X⁆ ≤ C := by
  have hmap := Subgroup.map_mono (f := Subgroup.subtype X) h
  rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype,
    Subgroup.map_subgroupOf_eq_of_le hCX] at hmap
  exact hmap

end

section

variable (G : Type*) [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem instIsMulCommutativeQuotientCommutator : IsMulCommutative (G ⧸ commutator G) :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl

end

section

variable {G : Type} [Group G]

theorem commutator_zpowers_eq_bot_of_commute {D : Subgroup G} {t : G} (h : ∀ d ∈ D, d * t = t * d) :
    ⁅D, Subgroup.zpowers t⁆ = ⊥ := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro d hd
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  exact ((show Commute t d from (h d hd).symm).zpow_left k).eq

end

section

variable {GroupType : Type groupUniverse} [Group GroupType] [Finite GroupType]

omit [Finite GroupType] in
theorem commutator_le_of_normalized (target actor : Subgroup GroupType)
    (normalized : actor ≤ Subgroup.normalizer (target : Set GroupType)) : ⁅target, actor⁆ ≤ target := by
  apply Subgroup.commutator_le.mpr
  intro element member actorElement actor_member
  change element * actorElement * element⁻¹ * actorElement⁻¹ ∈ target
  have conjugated := Subgroup.le_normalizer_iff.mp normalized actorElement actor_member element⁻¹
    (target.inv_mem member)
  have product := target.mul_mem member conjugated
  simpa only [mul_assoc] using product

omit [Finite GroupType] in
theorem subgroupOf_derived_map (normal parent : Subgroup GroupType) (contained : normal ≤ parent) :
    (⁅normal.subgroupOf parent, normal.subgroupOf parent⁆).map parent.subtype = ⁅normal, normal⁆ := by
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le contained]

end

section

variable {Y : Type*} {Z : Type*} [Group Y] [Group Z]

theorem map_mem_commutator_mulAut (f : MulAut Y →* MulAut Z) {x : MulAut Y}
    (hx : x ∈ commutator (MulAut Y)) : f x ∈ commutator (MulAut Z) := by
  have : f x ∈ (commutator (MulAut Y)).map f := ⟨x, hx, rfl⟩
  rw [commutator_def, Subgroup.map_commutator] at this
  rw [commutator_def]
  exact Subgroup.commutator_mono le_top le_top this

end

end

end CFSG

end

section
open CFSG
open scoped commutatorElement IsMulCommutative

public lemma CFSG.commutatorElement_mul_right_of_commutator_le_center_local
    {K : Type*} [Group K] (hcomm : commutator K ≤ Subgroup.center K) (x y z : K) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  have hxz_cent : ⁅x, z⁆ ∈ Subgroup.center K :=
    CFSG.central_of_class hcomm x z
  have hright :
      y * ⁅x, z⁆ * y⁻¹ = ⁅x, z⁆ := by
    calc
      y * ⁅x, z⁆ * y⁻¹ = (⁅x, z⁆ * y) * y⁻¹ := by
        rw [(Subgroup.mem_center_iff.mp hxz_cent y).symm]
      _ = ⁅x, z⁆ := by simp [mul_assoc]
  have hEq : ⁅y, x⁆ * ⁅x, y * z⁆ = ⁅x, z⁆ := by
    calc
      ⁅y, x⁆ * ⁅x, y * z⁆ = y * ⁅x, z⁆ * y⁻¹ := by
        simp [commutatorElement_def, mul_assoc]
      _ = ⁅x, z⁆ := hright
  have hxyx_one : ⁅x, y⁆ * ⁅y, x⁆ = 1 := by
    simpa [commutatorElement_inv] using (mul_inv_cancel (⁅x, y⁆))
  calc
    ⁅x, y * z⁆ = 1 * ⁅x, y * z⁆ := by simp
    _ = (⁅x, y⁆ * ⁅y, x⁆) * ⁅x, y * z⁆ := by rw [hxyx_one]
    _ = ⁅x, y⁆ * (⁅y, x⁆ * ⁅x, y * z⁆) := by simp [mul_assoc]
    _ = ⁅x, y⁆ * ⁅x, z⁆ := by rw [hEq]

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma137

public theorem eqv_commutator {X : Type} [Group X] (J : Subgroup X) :
    Nonempty (↥(commutator ↥J) ≃* ↥(⁅J, J⁆ : Subgroup X)) :=
  ⟨(Subgroup.equivMapOfInjective (commutator ↥J) J.subtype J.subtype_injective).trans
    (MulEquiv.subgroupCongr (map_commutator_subtype J))⟩

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma137

namespace CFSG.StandardType

public lemma u3main_comap_center_of_surjective {H H' : Type*} [Group H] [Group H']
    (hH : commutator H = ⊤) (ψ : H →* H') (hψ : Function.Surjective ψ)
    (hk : ψ.ker ≤ Subgroup.center H) :
    (Subgroup.center H').comap ψ = Subgroup.center H := by
  ext x
  rw [Subgroup.mem_comap]
  constructor
  · intro hx
    refine u3main_mem_center_of_commutator_mem_center hH fun y => hk ?_
    have hc : ψ y * ψ x = ψ x * ψ y := (Subgroup.mem_center_iff.1 hx) (ψ y)
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, ← hc]
    group
  · intro hx
    rw [Subgroup.mem_center_iff]
    intro z
    obtain ⟨y, rfl⟩ := hψ z
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hx) y]

end CFSG.StandardType

namespace CFSG.FeitThompson.Proofs
open CFSG.FeitThompson
open CFSG.FeitThompson
open Subgroup
open scoped Pointwise
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem normal_inf_centralizer_subgroupOf {H S : Subgroup G}
    (hHS : H ≤ normalizer (S : Set G)) :
    ((H ⊓ centralizer (S : Set G)).subgroupOf H).Normal := by
  constructor
  intro n hn g
  rw [mem_subgroupOf, Subgroup.mem_inf] at hn ⊢
  obtain ⟨-, hn2⟩ := hn
  refine ⟨H.mul_mem (H.mul_mem g.2 n.2) (H.inv_mem g.2), ?_⟩
  rw [mem_centralizer_iff]
  intro s hs
  have hconj : (g : G)⁻¹ * s * (g : G) ∈ S := by
    have := (mem_normalizer_iff.1 (hHS (H.inv_mem g.2))) s
    simpa using this.1 hs
  have hc := (mem_centralizer_iff.1 hn2) _ hconj
  have key : (g : G) * ((g : G)⁻¹ * s * (g:G)) * (n:G) * (g:G)⁻¹
       = (g:G) * (n:G) * ((g:G)⁻¹ * s * (g:G)) * (g:G)⁻¹ := by
    rw [mul_assoc ((g:G)), mul_assoc ((g:G)), hc]
    group
  have hcoe : ((g * n * g⁻¹ : ↥H) : G) = (g:G) * (n:G) * (g:G)⁻¹ := by push_cast; rfl
  rw [hcoe]
  calc s * ((g:G) * (n:G) * (g:G)⁻¹)
      = (g : G) * ((g : G)⁻¹ * s * (g:G)) * (n:G) * (g:G)⁻¹ := by group
    _ = (g:G) * (n:G) * ((g:G)⁻¹ * s * (g:G)) * (g:G)⁻¹ := key
    _ = ((g:G) * (n:G) * (g:G)⁻¹) * s := by group

end CFSG.FeitThompson.Proofs

namespace CFSG.LocalAnalysis.GLTheoremA.T263.DX
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328.k328dpso_mem_center_of_commutator_mem_center {G : Type*} [Group G]
    (hG : Group.IsPerfect G) {c : G} (h : ∀ y : G, ⁅c, y⁆ ∈ Subgroup.center G) :
    c ∈ Subgroup.center G := by
  let f : G →* Subgroup.center G :=
    { toFun := fun X => ⟨⁅c, X⁆, h X⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun X Y => by
        apply Subtype.ext
        change ⁅c, X * Y⁆ = ⁅c, X⁆ * ⁅c, Y⁆
        have hY : X * ⁅c, Y⁆ = ⁅c, Y⁆ * X := Subgroup.mem_center_iff.1 (h Y) X
        calc ⁅c, X * Y⁆ = ⁅c, X⁆ * (X * ⁅c, Y⁆ * X⁻¹) := by
              simp only [commutatorElement_def]
              group
          _ = ⁅c, X⁆ * ⁅c, Y⁆ := by rw [hY, mul_inv_cancel_right] }
  have hf : ∀ X, f X = 1 := by
    intro X
    have hX : X ∈ commutator G := by
      rw [Group.isPerfect_def.1 hG]
      exact Subgroup.mem_top X
    exact Group.Abelianization.commutator_le_ker f hX
  rw [Subgroup.mem_center_iff]
  intro X
  have h1 := congrArg Subtype.val (hf X)
  change ⁅c, X⁆ = 1 at h1
  rw [commutatorElement_eq_one_iff_mul_comm] at h1
  exact h1.symm

end CFSG.LocalAnalysis.GLTheoremA.T263.DX

namespace CFSG.FeitThompson
open scoped commutatorElement
set_option autoImplicit true
set_option maxSynthPendingDepth 3
universe u
variable {P : Type u} [Group P]

public theorem commutatorElement_left_eq_one_of_mem_center {x c : P} (hc : c ∈ Subgroup.center P) :
    ⁅c, x⁆ = 1 :=
  commutatorElement_eq_one_iff_commute.2 (Subgroup.mem_center_iff.mp hc x).symm

end CFSG.FeitThompson

section
open CFSG
open scoped commutatorElement IsMulCommutative

public lemma CFSG.commutatorElement_mul_left_of_commutator_le_center_local
    {K : Type*} [Group K] (hcomm : commutator K ≤ Subgroup.center K) (x y z : K) :
    ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  have hyz_cent : ⁅y, z⁆ ∈ Subgroup.center K :=
    CFSG.central_of_class hcomm y z
  have hleft :
      x * ⁅y, z⁆ * x⁻¹ = ⁅y, z⁆ := by
    calc
      x * ⁅y, z⁆ * x⁻¹ = (⁅y, z⁆ * x) * x⁻¹ := by
        rw [(Subgroup.mem_center_iff.mp hyz_cent x).symm]
      _ = ⁅y, z⁆ := by simp [mul_assoc]
  have hEq : ⁅x * y, z⁆ * ⁅z, x⁆ = ⁅y, z⁆ := by
    calc
      ⁅x * y, z⁆ * ⁅z, x⁆ = x * ⁅y, z⁆ * x⁻¹ := by
        simp [commutatorElement_def, mul_assoc]
      _ = ⁅y, z⁆ := hleft
  have hyz_comm : ⁅y, z⁆ * ⁅x, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ :=
    ((Subgroup.mem_center_iff.mp hyz_cent) ⁅x, z⁆).symm
  have hzx_one : ⁅z, x⁆ * ⁅x, z⁆ = 1 := by
    simpa [commutatorElement_inv] using (mul_inv_cancel (⁅z, x⁆))
  calc
    ⁅x * y, z⁆ = ⁅x * y, z⁆ * 1 := by simp
    _ = ⁅x * y, z⁆ * (⁅z, x⁆ * ⁅x, z⁆) := by rw [hzx_one]
    _ = (⁅x * y, z⁆ * ⁅z, x⁆) * ⁅x, z⁆ := by simp [mul_assoc]
    _ = ⁅y, z⁆ * ⁅x, z⁆ := by rw [hEq]
    _ = ⁅x, z⁆ * ⁅y, z⁆ := hyz_comm

end

namespace CFSG.ComponentClassification.Sol76.Sig
open CFSG
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem sig_le_normalizer_of_commutator_eq_bot {P S : Subgroup G} (h : ⁅P, S⁆ = ⊥) :
    S ≤ normalizer (P : Set G) := by
  intro s hs
  rw [mem_normalizer_iff]
  intro p
  constructor
  · intro hp
    rw [← commute_of_commutator_eq_bot h hp hs, mul_inv_cancel_right]
    exact hp
  · intro hp
    have h1 := commute_of_commutator_eq_bot h hp hs
    have h2 : s * p = s * (s * p * s⁻¹) := by rw [← h1, inv_mul_cancel_right]
    rw [mul_left_cancel h2]
    exact hp

end CFSG.ComponentClassification.Sol76.Sig

namespace CFSG.TBSBaer
universe u
open scoped Pointwise commutatorElement IsMulCommutative

public theorem commutator_eq_one_of_right_mem_center
    {G : Type u} [Group G] {x z : G} (hz : z ∈ Subgroup.center G) :
    ⁅x, z⁆ = 1 := by
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    ((Subgroup.mem_center_iff.mp hz x))

end CFSG.TBSBaer

namespace CFSG.RankThree.PartTwo.Sec14.Res9Fix
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isPerfect_iSup {ι : Sort*} (K : ι → Subgroup G) (h : ∀ i, Group.IsPerfect (K i)) :
    Group.IsPerfect (⨆ i, K i : Subgroup G) := by
  rw [Subgroup.isPerfect_iff]
  refine le_antisymm (Subgroup.commutator_le_self _) (iSup_le fun i => ?_)
  calc K i = ⁅K i, K i⁆ := (Subgroup.isPerfect_iff.mp (h i)).symm
    _ ≤ ⁅⨆ i, K i, ⨆ i, K i⁆ := Subgroup.commutator_mono (le_iSup K i) (le_iSup K i)

end CFSG.RankThree.PartTwo.Sec14.Res9Fix

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

public lemma perm_eq_one_of_comm_alt {n : ℕ} (hn : 4 ≤ n) (g : Equiv.Perm (Fin n))
    (hg : ∀ y ∈ alternatingGroup (Fin n), g * y = y * g) : g = 1 := by
  refine Equiv.ext fun a => ?_
  rw [Equiv.Perm.one_apply]
  by_contra hne
  obtain ⟨b, hb⟩ : (({a, g a} : Finset (Fin n))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_two (a := a) (b := g a)
    omega
  obtain ⟨c, hc⟩ : (({a, g a, b} : Finset (Fin n))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_three (a := a) (b := g a) (c := b)
    omega
  have hb' : b ≠ a ∧ b ≠ g a := by simpa using hb
  have hc' : c ≠ a ∧ c ≠ g a ∧ c ≠ b := by simpa using hc
  have hab : a ≠ b := fun h => hb'.1 h.symm
  have hac : a ≠ c := fun h => hc'.1 h.symm
  have hxA : Equiv.swap a b * Equiv.swap b c ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab,
      Equiv.Perm.sign_swap (fun h => hc'.2.2 h.symm)]
    decide
  have hxa : (Equiv.swap a b * Equiv.swap b c) a = b := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
  have hxga : (Equiv.swap a b * Equiv.swap b c) (g a) = g a := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hb'.2.symm hc'.2.1.symm,
      Equiv.swap_apply_of_ne_of_ne hne hb'.2.symm]
  have h1 : g ((Equiv.swap a b * Equiv.swap b c) a) = (Equiv.swap a b * Equiv.swap b c) (g a) := by
    have := congrArg (fun π : Equiv.Perm (Fin n) => π a) (hg _ hxA)
    simpa only [Equiv.Perm.mul_apply] using this
  rw [hxa, hxga] at h1
  exact hb'.1 (g.injective h1)

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

namespace CFSG.LocalAnalysis.GLTheoremA.Y10GInnLin
open scoped commutatorElement
variable {G : Type*} {H : Type*} [Group G] [Group H]

public theorem center_quot_equiv_of_surjective (hG : commutator G = ⊤) (f : G →* H)
    (hf : Function.Surjective f) (hker : f.ker ≤ Subgroup.center G) :
    Nonempty (H ⧸ Subgroup.center H ≃* G ⧸ Subgroup.center G) := by
  let φ : G →* H ⧸ Subgroup.center H := (QuotientGroup.mk' (Subgroup.center H)).comp f
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g, rfl⟩ := hf x
    exact ⟨g, rfl⟩
  have hker' : φ.ker = Subgroup.center G := by
    ext x
    constructor
    · intro hx
      rw [MonoidHom.mem_ker] at hx
      have hfx : f x ∈ Subgroup.center H := by
        have hx' : ((f x : H) : H ⧸ Subgroup.center H) = 1 := hx
        exact (QuotientGroup.eq_one_iff (f x)).mp hx'
      apply ggrk_mem_center_of_commutator_mem_center hG
      intro y
      apply hker
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp hfx (f y)).symm
    · intro hx
      rw [MonoidHom.mem_ker]
      have hfx : f x ∈ Subgroup.center H := by
        refine Subgroup.mem_center_iff.mpr fun h => ?_
        obtain ⟨y, rfl⟩ := hf h
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx y]
      exact (QuotientGroup.eq_one_iff (f x)).mpr hfx
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker')⟩

end CFSG.LocalAnalysis.GLTheoremA.Y10GInnLin

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

public theorem nonempty_centralQuotient_mulEquiv {H H' : Type*} [Group H] [Group H']
    (hH : commutator H = ⊤) (ψ : H →* H') (hψ : Function.Surjective ψ)
    (hk : ψ.ker ≤ Subgroup.center H) :
    Nonempty ((H ⧸ Subgroup.center H) ≃* (H' ⧸ Subgroup.center H')) := by
  let χ : H →* H' ⧸ Subgroup.center H' := (QuotientGroup.mk' (Subgroup.center H')).comp ψ
  have hχ : Function.Surjective χ := (QuotientGroup.mk'_surjective _).comp hψ
  have hker : χ.ker = Subgroup.center H := by
    rw [← StandardType.u3main_comap_center_of_surjective hH ψ hψ hk]
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_comap]
    exact QuotientGroup.eq_one_iff (ψ x)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective χ hχ)⟩

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp

namespace CFSG.FeitThompson
open Subgroup
open scoped commutatorElement
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {L : Type*} [Group L]

public theorem mem_normalizer_of_forall_conj {W : Subgroup L} {g : L}
    (h : ∀ x ∈ W, g * x * g⁻¹ ∈ W) (h' : ∀ x ∈ W, g⁻¹ * x * g ∈ W) :
    g ∈ normalizer (W : Set L) :=
  mem_normalizer_iff.2 fun x => ⟨h x, fun hx => by simpa [mul_assoc] using h' _ hx⟩

end CFSG.FeitThompson

namespace CFSG.Quasithin.H13
open scoped commutatorElement Pointwise

public theorem isPerfect_of_isSimpleGroup {Q : Type*} [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hp : ¬ (Nat.card Q).Prime) : Group.IsPerfect Q := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator Q) with h | h
  · exfalso
    have hc : ∀ a b : Q, a * b = b * a := by
      intro a b
      have h1 : ⁅a, b⁆ ∈ commutator Q :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot, commutatorElement_def] at h1
      exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
    let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hc }
    exact hp IsSimpleGroup.prime_card
  · exact ⟨h⟩

end CFSG.Quasithin.H13

namespace CFSG.LocalAnalysis.GLTheoremA.S172B.Cent
variable {Γ : Type*} [Group Γ] {X : Subgroup Γ} {H : Subgroup Γ}

public theorem normal_subgroupOf_of_commutator_le (h : ⁅X, X⁆ ≤ H) : (H.subgroupOf X).Normal :=
  Subgroup.Normal.of_commutator_le ↥X (commutator_le_subgroupOf_of_commutator_le h)

end CFSG.LocalAnalysis.GLTheoremA.S172B.Cent

namespace CFSG.FeitThompson
open Subgroup
open scoped commutatorElement
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem subgroupOf_inf {K J A : Subgroup G} :
    (J ⊓ A).subgroupOf K = J.subgroupOf K ⊓ A.subgroupOf K := Subgroup.comap_inf _ _ _

end CFSG.FeitThompson

namespace CFSG.LocalAnalysis.GLTheoremA.S172B.Cent
variable {Γ : Type*} [Group Γ] {X : Subgroup Γ} {H : Subgroup Γ}

public theorem isSolvable_quotient_of_commutator_le [(H.subgroupOf X).Normal] (h : ⁅X, X⁆ ≤ H) :
    Group.IsSolvable (↥X ⧸ H.subgroupOf X) := by
  have : IsMulCommutative (↥X ⧸ H.subgroupOf X) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.2 (commutator_le_subgroupOf_of_commutator_le h)
  infer_instance

end CFSG.LocalAnalysis.GLTheoremA.S172B.Cent
