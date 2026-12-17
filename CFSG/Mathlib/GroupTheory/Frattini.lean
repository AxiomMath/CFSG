module

public import Mathlib.GroupTheory.Frattini
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Defs.Basic

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Frattini`

Lemmas about notions from `Mathlib.GroupTheory.Frattini` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_frattini_quotient_congr {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) :
    Nat.card (X ⧸ frattini X) = Nat.card (Y ⧸ frattini Y) := by
  have hf : (frattini X).map e.toMonoidHom = frattini Y :=
    OrderIso.map_radical (MulEquiv.mapSubgroup e)
  exact Nat.card_congr (QuotientGroup.congr (frattini X) (frattini Y) e hf).toEquiv

theorem map_frattini_mulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    (frattini H₁).map e.toMonoidHom = frattini H₂ :=
  OrderIso.map_radical (MulEquiv.mapSubgroup e)

section

open scoped commutatorElement
variable {X : Type} [Group X] [Finite X] {D : Subgroup X}

omit [Finite X] in
theorem frattini_map_le (D : Subgroup X) : (frattini D).map D.subtype ≤ D :=
  Subgroup.map_subtype_le _

end

section

theorem exists_frattini_cover {T Γ : Type*} [Group T] [Finite T] [Group Γ] (ψ : T →* Γ)
    (X : Subgroup Γ) (hX : X ≤ ψ.range) :
    ∃ H : Subgroup T, X ≤ H.map ψ ∧ (ψ.comp H.subtype).ker ≤ frattini H := by
  have hne : {H : Subgroup T | X ≤ H.map ψ}.Nonempty :=
    ⟨⊤, show X ≤ (⊤ : Subgroup T).map ψ by rwa [← MonoidHom.range_eq_map]⟩
  obtain ⟨H, hH, hmin⟩ := (wellFounded_lt (α := Subgroup T)).has_min _ hne
  refine ⟨H, hH, ?_⟩
  simp only [frattini, Order.radical, le_iInf_iff, Set.mem_ofPred_eq]
  intro M hM
  by_contra hnot
  set K := (ψ.comp H.subtype).ker
  have hlt : M < M ⊔ K := lt_of_le_of_ne le_sup_left fun h =>
    hnot (le_sup_right.trans h.symm.le)
  have hsup : M ⊔ K = ⊤ := hM.2 _ hlt
  have hKmap : K.map (ψ.comp H.subtype) = ⊥ := (Subgroup.map_eq_bot_iff _).2 le_rfl
  have hMmap : M.map (ψ.comp H.subtype) = H.map ψ := by
    have h1 := congrArg (Subgroup.map (ψ.comp H.subtype)) hsup
    rw [Subgroup.map_sup, hKmap, sup_bot_eq, ← MonoidHom.range_eq_map,
      MonoidHom.range_comp, Subgroup.range_subtype] at h1
    exact h1
  have hgood : X ≤ (M.map H.subtype).map ψ := by
    rw [Subgroup.map_map, hMmap]
    exact hH
  refine hmin _ hgood ⟨Subgroup.map_subtype_le M, fun hle => ?_⟩
  have hM1 : M = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : H.subtype x ∈ M.map H.subtype := hle x.2
    rwa [← Subgroup.comap_map_eq_self_of_injective H.subtype_injective M]
  exact hM.1 hM1

open Subgroup in
theorem frattini_generators_lift {G : Type*} [Group G] [Finite G] (S : Set G)
    (hS : closure (QuotientGroup.mk' (frattini G) '' S) = ⊤) : closure S = ⊤ := by
  have h1 : (closure S).map (QuotientGroup.mk' (frattini G)) = ⊤ := by
    rw [MonoidHom.map_closure, hS]
  have h2 : closure S ⊔ frattini G = ⊤ := by
    have := congrArg (Subgroup.comap (QuotientGroup.mk' (frattini G))) h1
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at this
  exact frattini_nongenerating h2

/-- The p-group specialization of `frattini_nongenerating`: if `H ⊔ Φ(R) = ⊤`,
then `H = ⊤`. -/
theorem frattini_nongenerating_of_isPGroup {R : Type*} [Group R] [Finite R]
    {p : ℕ} [Fact p.Prime]
    [Fact (IsPGroup p R)] : ∀ H : Subgroup R, H ⊔ frattini R = ⊤ → H = ⊤ := by
  intro H hsup
  simpa using (frattini_nongenerating (G := R) hsup)

open scoped commutatorElement in
open Subgroup in
theorem frattini_sylow_normal (K : Type*) [Group K] [Finite K] (p : ℕ) [Fact p.Prime]
    (P : Sylow p (frattini K)) : (P.map (frattini K).subtype).Normal := by
  have frattini_argument := Sylow.normalizer_sup_eq_top P
  have normalizer_P := frattini_nongenerating frattini_argument
  exact normalizer_eq_top_iff.mp normalizer_P

theorem ker_le_frattini_of_forall_map_eq_top {T Q : Type*} [Group T] [Group Q] (ψ : T →* Q)
    (hψ : Function.Surjective ψ) (hmin : ∀ H : Subgroup T, H.map ψ = ⊤ → H = ⊤) :
    ψ.ker ≤ frattini T := by
  refine le_iInf₂ fun H hH => ?_
  have hH' : IsCoatom H := hH
  by_contra hKH
  have hsup : H ⊔ ψ.ker = ⊤ := hH'.2 _ (left_lt_sup.mpr hKH)
  refine hH'.1 (hmin H (eq_top_iff.mpr fun q _ => ?_))
  obtain ⟨t, rfl⟩ := hψ q
  have ht : t ∈ H ⊔ ψ.ker := hsup ▸ Subgroup.mem_top t
  rw [← Subgroup.comap_map_eq] at ht
  exact ht

theorem lemPc_frattini_eq_bot {Q : Type*} [Group Q] [Finite Q] {p : ℕ} (hp : p.Prime)
    (hc : ∀ a b : Q, a * b = b * a) (hexp : ∀ x : Q, x ^ p = 1) : frattini Q = ⊥ := by
  let : CommGroup Q := { ‹Group Q› with mul_comm := hc }
  have : Finite (Subgroup Q) :=
    Finite.of_injective (fun H : Subgroup Q => (H : Set Q)) SetLike.coe_injective
  rw [eq_bot_iff]
  intro v hv
  rw [Subgroup.mem_bot]
  by_contra hv1
  have hne : (⊥ : Subgroup Q) ∈ {W : Subgroup Q | v ∉ W} := by
    show v ∉ (⊥ : Subgroup Q)
    rw [Subgroup.mem_bot]
    exact hv1
  obtain ⟨W, hWS, hWmax⟩ :=
    Set.Finite.exists_maximal (Set.toFinite {W : Subgroup Q | v ∉ W}) ⟨⊥, hne⟩
  have hvW : v ∉ W := hWS
  have hmax : ∀ W' : Subgroup Q, W ≤ W' → v ∉ W' → W' = W := fun W' hle hvW' =>
    le_antisymm (hWmax hvW' hle) hle
  have hcover : ∀ q : Q, q ∈ W ⊔ Subgroup.zpowers v := by
    intro q
    by_cases hq : q ∈ W
    · exact Subgroup.mem_sup_left hq
    have hvq : v ∈ W ⊔ Subgroup.zpowers q := by
      by_contra hvq
      have heq := hmax (W ⊔ Subgroup.zpowers q) le_sup_left hvq
      apply hq
      rw [← heq]
      exact Subgroup.mem_sup_right (Subgroup.mem_zpowers q)
    obtain ⟨u, hu, z, hz, huz⟩ := Subgroup.mem_sup.mp hvq
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have hndvd : ¬ ((p : ℤ) ∣ i) := by
      rintro ⟨k, rfl⟩
      apply hvW
      have hqk : q ^ ((p : ℤ) * k) = 1 := by
        rw [zpow_mul, zpow_natCast, hexp, one_zpow]
      rw [← huz, hqk, mul_one]
      exact hu
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop : IsCoprime (p : ℤ) i := (hprime.irreducible.coprime_iff_not_dvd).mpr hndvd
    obtain ⟨a, b, hab⟩ := hcop
    have hq' : q = (q ^ i) ^ b := by
      calc q = q ^ (a * (p : ℤ) + b * i) := by rw [hab, zpow_one]
        _ = (q ^ (p : ℤ)) ^ a * (q ^ i) ^ b := by rw [zpow_add, zpow_mul', zpow_mul']
        _ = (q ^ i) ^ b := by rw [zpow_natCast, hexp, one_zpow, one_mul]
    have hqi : q ^ i = u⁻¹ * v := by rw [← huz, inv_mul_cancel_left]
    have hu' : u⁻¹ ∈ W ⊔ Subgroup.zpowers v := Subgroup.mem_sup_left (W.inv_mem hu)
    have hv' : v ∈ W ⊔ Subgroup.zpowers v := Subgroup.mem_sup_right (Subgroup.mem_zpowers v)
    have hprod : u⁻¹ * v ∈ W ⊔ Subgroup.zpowers v := (W ⊔ Subgroup.zpowers v).mul_mem hu' hv'
    rw [hq', hqi]
    exact (W ⊔ Subgroup.zpowers v).zpow_mem hprod b
  have hcoat : IsCoatom W := by
    show W ≠ ⊤ ∧ ∀ b : Subgroup Q, W < b → b = ⊤
    refine ⟨fun htop => hvW (by rw [htop]; exact Subgroup.mem_top v), fun b hWb => ?_⟩
    have hvb : v ∈ b := by
      by_contra hvb
      exact hWb.ne (hmax b hWb.le hvb).symm
    have hle : W ⊔ Subgroup.zpowers v ≤ b := sup_le hWb.le (Subgroup.zpowers_le.mpr hvb)
    apply eq_top_iff.mpr
    intro x _
    exact hle (hcover x)
  exact hvW (frattini_le_coatom hcoat hv)

end

end CFSG
