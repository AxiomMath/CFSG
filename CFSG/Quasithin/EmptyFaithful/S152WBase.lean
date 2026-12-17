module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

public section

namespace CFSG.Quasithin.S152W

open CFSG.ComponentClassification.OuterAutomorphisms

@[expose] def AtlasClauses (Γ : Type) [Group Γ] : Prop :=
  (∀ α : MulAut Γ, α ^ 3 = 1 → ∃ g : Γ, α = MulAut.conj g) ∧
    ∀ t : Γ, orderOf t = 2 →
      2 ^ (Nat.card Γ).factorization 2 ∣ Nat.card (Subgroup.centralizer ({t} : Set Γ)) →
        ¬ 9 ∣ Nat.card (Subgroup.centralizer ({t} : Set Γ))

theorem AtlasClauses.of_equiv {Γ M : Type} [Group Γ] [Group M] (e : Γ ≃* M) (h : AtlasClauses M) :
    AtlasClauses Γ := by
  refine ⟨out_of_equiv e h.1, fun t ht h2 => ?_⟩
  have hcard : Nat.card Γ = Nat.card M := Nat.card_congr e.toEquiv
  have hC := card_centralizer_congr e t
  rw [hC]
  refine h.2 (e t) (by rw [MulEquiv.orderOf_eq]; exact ht) ?_
  rw [← hcard, ← hC]
  exact h2

theorem out_of_card_outer_le_two {M : Type*} [Group M] [Finite M] (h : Nat.card (Outer M) ≤ 2) :
    ∀ β : MulAut M, β ^ 3 = 1 → ∃ g : M, β = MulAut.conj g := by
  intro β hβ
  have := finite_mulAut_of_finite M
  let x : Outer M := QuotientGroup.mk β
  have h3 : x ^ 3 = 1 := by
    show (QuotientGroup.mk β : Outer M) ^ 3 = 1
    rw [← QuotientGroup.mk_pow, hβ, QuotientGroup.mk_one]
  have hpos : 0 < Nat.card (Outer M) := Nat.card_pos
  have hN : x ^ Nat.card (Outer M) = 1 := pow_card_eq_one'
  have hx : x = 1 := by
    have h12 : Nat.card (Outer M) = 1 ∨ Nat.card (Outer M) = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1, pow_one] at hN
      exact hN
    · rw [h2] at hN
      calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
        _ = 1 := by rw [h3, hN]; group
  have hmem : β ∈ inner M := (QuotientGroup.eq_one_iff β).1 hx
  obtain ⟨g, hg⟩ := hmem
  exact ⟨g, hg.symm⟩

theorem card_fixed_conj {G : Type*} [Group G] (g : G) :
    Nat.card {x : G // MulAut.conj g x = x} = Nat.card (Subgroup.centralizer ({g} : Set G)) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
  simp only [MulAut.conj_apply]
  rw [mul_inv_eq_iff_eq_mul, eq_comm]

theorem conj_involution {G : Type*} [Group G] (hZ : Subgroup.center G = ⊥) {t : G}
    (ht : orderOf t = 2) : MulAut.conj t * MulAut.conj t = 1 ∧ MulAut.conj t ≠ 1 := by
  have ht2 : t * t = 1 := by
    have := pow_orderOf_eq_one t
    rwa [ht, pow_two] at this
  refine ⟨by rw [← map_mul, ht2, map_one], fun h => ?_⟩
  have hc : t ∈ Subgroup.center G := by
    refine Subgroup.mem_center_iff.mpr fun y => ?_
    have := congrArg (fun f : MulAut G => f y) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    calc y * t = (t * y * t⁻¹) * t := by rw [this]
      _ = t * y := by group
  rw [hZ, Subgroup.mem_bot] at hc
  have h1 : orderOf t = 1 := by rw [hc, orderOf_one]
  omega

theorem two_pow_dvd_of_sylow {Γ : Type*} [Group Γ] [Finite Γ] (t : Γ)
    (h : ∃ S : Sylow 2 Γ, ∀ x ∈ S, x * t = t * x) :
    2 ^ (Nat.card Γ).factorization 2 ∣ Nat.card (Subgroup.centralizer ({t} : Set Γ)) := by
  obtain ⟨S, hS⟩ := h
  have hle : (S : Subgroup Γ) ≤ Subgroup.centralizer ({t} : Set Γ) := fun x hx =>
    Subgroup.mem_centralizer_singleton_iff.2 (hS x hx)
  have := Subgroup.card_dvd_of_le hle
  rwa [Sylow.card_eq_multiplicity] at this

theorem cent_clause_of_values {Γ : Type*} [Group Γ] (L : List ℕ)
    (hL : ∀ t : Γ, orderOf t = 2 → Nat.card (Subgroup.centralizer ({t} : Set Γ)) ∈ L)
    (hbad : ∀ c ∈ L, 9 ∣ c → ¬ 2 ^ (Nat.card Γ).factorization 2 ∣ c) :
    ∀ t : Γ, orderOf t = 2 →
      2 ^ (Nat.card Γ).factorization 2 ∣ Nat.card (Subgroup.centralizer ({t} : Set Γ)) →
        ¬ 9 ∣ Nat.card (Subgroup.centralizer ({t} : Set Γ)) :=
  fun t ht h2 h9 => hbad _ (hL t ht) h9 h2

theorem hbad_of_not_dvd {Γ : Type*} [Group Γ] (L : List ℕ) (h : ∀ c ∈ L, ¬ 9 ∣ c) :
    ∀ c ∈ L, 9 ∣ c → ¬ 2 ^ (Nat.card Γ).factorization 2 ∣ c :=
  fun c hc h9 _ => h c hc h9

theorem atlasClauses_of_data {M : Type} [Group M] [Finite M] (hout : Nat.card (Outer M) ≤ 2)
    (L : List ℕ)
    (hL : ∀ t : M, orderOf t = 2 → Nat.card (Subgroup.centralizer ({t} : Set M)) ∈ L)
    (hbad : ∀ c ∈ L, 9 ∣ c → ¬ 2 ^ (Nat.card M).factorization 2 ∣ c) : AtlasClauses M :=
  ⟨out_of_card_outer_le_two hout, cent_clause_of_values L hL hbad⟩

theorem atlas_statement_of_clauses {Γ : Type} [Group Γ] [Finite Γ] (h : AtlasClauses Γ) :
    (∀ α : MulAut Γ, α ^ 3 = 1 → ∃ g : Γ, α = MulAut.conj g) ∧
      ∀ t : Γ, orderOf t = 2 → (∃ S : Sylow 2 Γ, ∀ x ∈ S, x * t = t * x) →
        ¬ 9 ∣ Nat.card (Subgroup.centralizer ({t} : Set Γ)) :=
  ⟨h.1, fun t ht hS => h.2 t ht (two_pow_dvd_of_sylow t hS)⟩

end CFSG.Quasithin.S152W
