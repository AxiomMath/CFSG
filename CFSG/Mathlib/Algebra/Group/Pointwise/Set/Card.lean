module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.CompletePartialOrder
public import Init.Classical
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.Tactic.FinCases

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Pointwise.Set.Card`

Lemmas about notions from `Mathlib.Algebra.Group.Pointwise.Set.Card` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_dvd_ncard_of_free {G α : Type*} [Group G] [MulAction G α] [Finite G] {S : Set α}
    (hfin : S.Finite) (hS : ∀ g : G, ∀ a ∈ S, g • a ∈ S)
    (hfree : ∀ g : G, ∀ a ∈ S, g • a = a → g = 1) : Nat.card G ∣ S.ncard := by
  classical
  let act : MulAction G S :=
    { smul := fun g a => ⟨g • (a : α), hS g a a.2⟩
      one_smul := fun a => Subtype.ext (one_smul G (a : α))
      mul_smul := fun g h a => Subtype.ext (mul_smul g h (a : α)) }
  have : Finite S := hfin.to_subtype
  let _ : Fintype (MulAction.orbitRel.Quotient G S) := Fintype.ofFinite _
  have hstab : ∀ a : S, MulAction.stabilizer G a = ⊥ := fun a => by
    rw [eq_bot_iff]
    intro g hg
    rw [MulAction.mem_stabilizer_iff] at hg
    exact (Subgroup.mem_bot).mpr (hfree g a a.2 (congrArg Subtype.val hg))
  have horb : ∀ a : S, Nat.card (MulAction.orbit G a) = Nat.card G := fun a => by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G a), hstab a,
      ← Subgroup.index, Subgroup.index_bot]
  rw [← Nat.card_coe_set_eq, Nat.card_congr (MulAction.selfEquivSigmaOrbits G S),
    Nat.card_sigma]
  exact Finset.dvd_sum fun ω _ => (horb _).symm ▸ dvd_rfl

theorem free_action_card_dvd {K Y : Type*} [Group K] [Finite K] [MulAction K Y] [Finite Y]
    (hfree : ∀ (k : K) (y : Y), k • y = y → k = 1) : Nat.card K ∣ Nat.card Y := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Fintype Y := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    MulAction.card_eq_sum_card_group_div_card_stabilizer K Y]
  refine Finset.dvd_sum fun ω _ => ?_
  have hstab : Fintype.card (MulAction.stabilizer K ω.out) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨1, fun k => Subtype.ext ?_⟩
    exact hfree k ω.out (MulAction.mem_stabilizer_iff.mp k.2)
  rw [hstab, Nat.div_one]

section

theorem free_card_dvd {G X : Type*} [Group G] [Finite G] [MulAction G X] [Finite X]
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x) : Nat.card G ∣ Nat.card X := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype X := Fintype.ofFinite X
  have hsum := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have hfixed : ∀ g : G, Fintype.card (MulAction.fixedBy X g) =
      if g = 1 then Fintype.card X else 0 := by
    intro g
    by_cases hg : g = 1
    · subst hg
      rw [ite_eq_left rfl]
      have hone : MulAction.fixedBy X (1 : G) = Set.univ := by
        ext x
        simp
      exact Fintype.card_congr ((Set.equivOfEq hone).trans (Equiv.Set.univ X))
    · rw [ite_eq_right hg]
      have hempty : MulAction.fixedBy X g = ∅ := by
        ext x
        constructor
        · intro hx
          exact (hfree g hg x ((MulAction.mem_fixedBy).mp hx)).elim
        · intro hx
          simp at hx
      have : IsEmpty ↥(MulAction.fixedBy X g) := by
        refine ⟨fun x => ?_⟩
        have hx : (x : X) ∈ (∅ : Set X) := hempty ▸ x.2
        simp at hx
      exact Fintype.card_eq_zero_iff.mpr inferInstance
  rw [Finset.sum_congr rfl (fun g _ => hfixed g)] at hsum
  rw [Finset.sum_ite_eq' Finset.univ (1 : G) (fun _ => Fintype.card X)] at hsum
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [Finset.mem_univ, ite_true] at hsum
  exact ⟨_, by rw [hsum, mul_comm]⟩

theorem sharpTriple_of_card_eq_descFactorial
    {G Omega : Type*} [Group G] [Finite G] [MulAction G Omega]
    [Fintype Omega]
    (hcard : Nat.card G = (Fintype.card Omega).descFactorial 3)
    (hatMostTwoFixedPoints :
      ∀ g : G, g ≠ 1 →
        ∀ a b c : Omega,
          a ≠ b → a ≠ c → b ≠ c →
            ¬ (g • a = a ∧ g • b = b ∧ g • c = c)) :
    ∀ a b c a' b' c' : Omega,
      a ≠ b → a ≠ c → b ≠ c →
        a' ≠ b' → a' ≠ c' → b' ≠ c' →
          ∃! g : G,
            g • a = a' ∧ g • b = b' ∧ g • c = c' := by
  classical
  intro a b c a' b' c' hab hac hbc ha'b' ha'c' hb'c'
  let source : Fin 3 ↪ Omega :=
    ⟨![a, b, c], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
  let target : Fin 3 ↪ Omega :=
    ⟨![a', b', c'], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
  let orbit : G → (Fin 3 ↪ Omega) := fun g =>
    source.trans (MulAction.toPermHom G Omega g).toEmbedding
  have horbitInjective : Function.Injective orbit := by
    intro g h hgh
    have hga : g • a = h • a := by
      have hcoord := congrArg (fun e : Fin 3 ↪ Omega => e 0) hgh
      change g • a = h • a at hcoord
      exact hcoord
    have hgb : g • b = h • b := by
      have hcoord := congrArg (fun e : Fin 3 ↪ Omega => e 1) hgh
      change g • b = h • b at hcoord
      exact hcoord
    have hgc : g • c = h • c := by
      have hcoord := congrArg (fun e : Fin 3 ↪ Omega => e 2) hgh
      change g • c = h • c at hcoord
      exact hcoord
    have hfixa : (h⁻¹ * g) • a = a := by
      rw [mul_smul, hga, inv_smul_smul]
    have hfixb : (h⁻¹ * g) • b = b := by
      rw [mul_smul, hgb, inv_smul_smul]
    have hfixc : (h⁻¹ * g) • c = c := by
      rw [mul_smul, hgc, inv_smul_smul]
    have hone : h⁻¹ * g = 1 := by
      by_contra hne
      exact hatMostTwoFixedPoints (h⁻¹ * g) hne a b c hab hac hbc
        ⟨hfixa, hfixb, hfixc⟩
    exact (inv_mul_eq_one.mp hone).symm
  have horbitCard : Nat.card G = Nat.card (Fin 3 ↪ Omega) := by
    calc
      Nat.card G = (Fintype.card Omega).descFactorial 3 := hcard
      _ = Fintype.card (Fin 3 ↪ Omega) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin]
      _ = Nat.card (Fin 3 ↪ Omega) := Nat.card_eq_fintype_card.symm
  have horbitSurjective : Function.Surjective orbit :=
    ((Nat.bijective_iff_injective_and_card orbit).2
      ⟨horbitInjective, horbitCard⟩).2
  rcases horbitSurjective target with ⟨g, hg⟩
  refine ⟨g, ?_, ?_⟩
  · have h0 := congrArg (fun e : Fin 3 ↪ Omega => e 0) hg
    have h1 := congrArg (fun e : Fin 3 ↪ Omega => e 1) hg
    have h2 := congrArg (fun e : Fin 3 ↪ Omega => e 2) hg
    change g • a = a' at h0
    change g • b = b' at h1
    change g • c = c' at h2
    exact ⟨h0, ⟨h1, h2⟩⟩
  · intro h hh
    have hg0 : g • a = a' := by
      have hcoord := congrArg (fun e : Fin 3 ↪ Omega => e 0) hg
      change g • a = a' at hcoord
      exact hcoord
    have hg1 : g • b = b' := by
      have hcoord := congrArg (fun e : Fin 3 ↪ Omega => e 1) hg
      change g • b = b' at hcoord
      exact hcoord
    have hg2 : g • c = c' := by
      have hcoord := congrArg (fun e : Fin 3 ↪ Omega => e 2) hg
      change g • c = c' at hcoord
      exact hcoord
    apply horbitInjective
    ext i
    fin_cases i
    · have hcoord := hh.1.trans hg0.symm
      change h • a = g • a at hcoord
      exact hcoord
    · have hcoord := hh.2.1.trans hg1.symm
      change h • b = g • b at hcoord
      exact hcoord
    · have hcoord := hh.2.2.trans hg2.symm
      change h • c = g • c at hcoord
      exact hcoord

theorem step7_card_actor_dvd_of_fixedPointFree
    {A Omega : Type*} [Group A] [Finite A] [Finite Omega] [MulAction A Omega]
    (hfree : ∀ a : A, a ≠ 1 → ∀ x : Omega, a • x = x → False) :
    Nat.card A ∣ Nat.card Omega := by
  classical
  have hstab : ∀ x : Omega, MulAction.stabilizer A x = ⊥ := by
    intro x
    rw [eq_bot_iff]
    intro a ha
    have hax : a • x = x := by
      simpa [MulAction.mem_stabilizer_iff] using ha
    by_contra ha1
    have hane : a ≠ 1 := by
      intro h
      apply ha1
      simp [h]
    exact hfree a hane x hax
  have hcard := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hstab)
  rw [Nat.card_prod] at hcard
  exact ⟨Nat.card (Quotient (MulAction.orbitRel A Omega)), by
    rw [mul_comm]
    exact hcard⟩

end

end CFSG
