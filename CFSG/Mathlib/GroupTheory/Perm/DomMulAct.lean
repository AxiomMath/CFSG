module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Index
public import Init.Classical
public import Init.Core
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring.RingNF

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Perm.DomMulAct`

Lemmas about notions from `Mathlib.GroupTheory.Perm.DomMulAct` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem le_stabilizer_of_not_dvd_card {G Ω : Type*} [Group G] [MulAction G Ω] (α : Ω)
    {U H : Subgroup G} (hUH : U ≤ H) (hUt : ∀ β γ : Ω, β ≠ α → γ ≠ α → ∃ u ∈ U, u • β = γ)
    (hH : ¬ Nat.card Ω ∣ Nat.card H) : H ≤ MulAction.stabilizer G α := by
  intro m hm
  by_contra hmα
  rw [MulAction.mem_stabilizer_iff] at hmα
  have horbit : MulAction.orbit H α = Set.univ := by
    refine Set.eq_univ_of_forall fun β => ?_
    by_cases hβ : β = α
    · rw [hβ]
      exact MulAction.mem_orbit_self α
    · obtain ⟨u, hu, huβ⟩ := hUt (m • α) β hmα hβ
      refine ⟨⟨u * m, H.mul_mem (hUH hu) hm⟩, ?_⟩
      change (u * m) • α = β
      rw [mul_smul, huβ]
  have hidx := MulAction.index_stabilizer H α
  rw [horbit, Set.ncard_univ] at hidx
  exact hH (hidx ▸ Subgroup.index_dvd_card _)

theorem natCard_eq_card_filter (H : Subgroup (Equiv.Perm (Fin 5))) [DecidablePred (· ∈ H)] :
    Nat.card H = (Finset.univ.filter (· ∈ H)).card := by
  classical
  exact (Nat.card_eq_fintype_card).trans (Fintype.card_subtype (· ∈ H))

section

theorem card_orbit_mul_card_stabilizer {G X : Type*} [Group G] [MulAction G X] (b : X) :
    Nat.card (MulAction.orbit G b) * Nat.card (MulAction.stabilizer G b) = Nat.card G := by
  rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G b)]

theorem dvd_natCard_of_forall_dvd_ncard_orbit {H α : Type*} [Group H] [MulAction H α]
    [Finite α] {n : ℕ} (h : ∀ x : α, n ∣ (MulAction.orbit H x).ncard) : n ∣ Nat.card α := by
  classical
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient H α)
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits' H α), Nat.card_sigma]
  refine Finset.dvd_sum fun ω _ => ?_
  induction ω using Quotient.inductionOn with
  | h x =>
    rw [Nat.card_coe_set_eq]
    change n ∣ (MulAction.orbitRel.Quotient.orbit (Quotient.mk'' x)).ncard
    rw [MulAction.orbitRel.Quotient.orbit_mk (G := H) x]
    exact h x

theorem manning_card_orbit_mul_card_stabilizer {G X : Type*} [Group G] [MulAction G X] [Finite G]
    (x : X) : Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) =
      Nat.card G := by
  rw [← (MulAction.stabilizer G x).card_mul_index, MulAction.index_stabilizer,
    Nat.card_coe_set_eq, mul_comm]

theorem ncard_orbit_dvd {G X : Type*} [Group G] [MulAction G X] (x : X) :
    (MulAction.orbit G x).ncard ∣ Nat.card G := by
  have := Subgroup.card_mul_index (MulAction.stabilizer G x)
  rw [MulAction.index_stabilizer] at this
  exact ⟨Nat.card (MulAction.stabilizer G x), by rw [← this]; ring⟩

theorem ncard_orbit_odd {A X : Type*} [Group A] [MulAction A X] {F y z : X}
    (hsub : ∀ a : A, a • F = F ∨ a • F = y ∨ a • F = z) {κ : A} (hκF : κ • F = F)
    (hκy : κ • y = z) (hκz : κ • z = y) (hyz : y ≠ z) :
    Odd (MulAction.orbit A F).ncard := by
  have hFy : F ≠ y := by
    intro h
    apply hyz
    rw [← hκy, ← h, hκF, h]
  have hFz : F ≠ z := by
    intro h
    apply hyz
    rw [← hκz, ← h, hκF, h]
  by_cases hy : ∃ a : A, a • F = y
  · obtain ⟨a, ha⟩ := hy
    have hz : (κ * a) • F = z := by rw [mul_smul, ha, hκy]
    have : MulAction.orbit A F = {F, y, z} := by
      ext x
      constructor
      · rintro ⟨b, rfl⟩
        rcases hsub b with h | h | h <;> simp [h]
      · intro hx
        rcases hx with rfl | rfl | rfl
        · exact MulAction.mem_orbit_self _
        · exact ⟨a, ha⟩
        · exact ⟨κ * a, hz⟩
    rw [this, Set.ncard_eq_three.mpr ⟨F, y, z, hFy, hFz, hyz, rfl⟩]
    exact ⟨1, rfl⟩
  · push Not at hy
    have hz : ∀ a : A, a • F ≠ z := by
      intro a ha
      apply hy (κ * a)
      rw [mul_smul, ha, hκz]
    have : MulAction.orbit A F = {F} := by
      ext x
      constructor
      · rintro ⟨b, rfl⟩
        rcases hsub b with h | h | h
        · simp [h]
        · exact absurd h (hy b)
        · exact absurd h (hz b)
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact MulAction.mem_orbit_self _
    rw [this, Set.ncard_singleton]
    exact ⟨0, rfl⟩

lemma sec1011_card_orbit_mul_card_stabilizer {G α : Type} [Group G] [MulAction G α]
    (b : α) : Nat.card (MulAction.orbit G b) * Nat.card (MulAction.stabilizer G b) =
      Nat.card G := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G b)

section

open Subgroup MulAction
variable {G : Type*} {α : Type*} [Group G] [MulAction G α]

end

end

end CFSG
