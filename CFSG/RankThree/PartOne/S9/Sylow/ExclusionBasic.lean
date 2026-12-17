module

public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Foundations.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.RankThree.PartOne.Sec9Excl

open Subgroup CFSG
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem commutator_inv_mem_centralizer_zpowers {x₀ g h : G}
    (hg : g ∈ normalizer ((zpowers x₀ : Subgroup G) : Set G))
    (hh : h ∈ normalizer ((zpowers x₀ : Subgroup G) : Set G)) :
    ⁅g⁻¹, h⁻¹⁆ ∈ centralizer ((zpowers x₀ : Subgroup G) : Set G) := by
  have hconj : ∀ k : G, k ∈ normalizer ((zpowers x₀ : Subgroup G) : Set G) →
      ∃ i : ℤ, k * x₀ * k⁻¹ = x₀ ^ i := by
    intro k hk
    have := (Subgroup.mem_normalizer_iff.mp hk x₀).mp (Subgroup.mem_zpowers x₀)
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp this
    exact ⟨i, hi.symm⟩
  obtain ⟨i, hi⟩ := hconj g hg
  obtain ⟨j, hj⟩ := hconj h hh
  have e1 : (g * h) * x₀ * (g * h)⁻¹ = x₀ ^ (i * j) := by
    have : (g * h) * x₀ * (g * h)⁻¹ = g * (h * x₀ * h⁻¹) * g⁻¹ := by group
    rw [this, hj, ← conj_zpow, hi, ← zpow_mul]
  have e2 : (h * g) * x₀ * (h * g)⁻¹ = x₀ ^ (j * i) := by
    have : (h * g) * x₀ * (h * g)⁻¹ = h * (g * x₀ * g⁻¹) * h⁻¹ := by group
    rw [this, hi, ← conj_zpow, hj, ← zpow_mul]
  have key : (h * g)⁻¹ * (g * h) * x₀ = x₀ * ((h * g)⁻¹ * (g * h)) := by
    calc (h * g)⁻¹ * (g * h) * x₀ = (h * g)⁻¹ * ((g * h) * x₀ * (g * h)⁻¹) * (g * h) := by group
      _ = (h * g)⁻¹ * ((h * g) * x₀ * (h * g)⁻¹) * (g * h) := by rw [e1, e2, mul_comm i j]
      _ = x₀ * ((h * g)⁻¹ * (g * h)) := by group
  have hcomm : Commute x₀ ((h * g)⁻¹ * (g * h)) := key.symm
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have : ⁅g⁻¹, h⁻¹⁆ = (h * g)⁻¹ * (g * h) := by
    rw [commutatorElement_def]
    group
  rw [this]
  exact ((hcomm.zpow_left k).eq)

theorem commutator_mem_centralizer_zpowers {x₀ g h : G}
    (hg : g ∈ normalizer ((zpowers x₀ : Subgroup G) : Set G))
    (hh : h ∈ normalizer ((zpowers x₀ : Subgroup G) : Set G)) :
    ⁅g, h⁆ ∈ centralizer ((zpowers x₀ : Subgroup G) : Set G) := by
  have := commutator_inv_mem_centralizer_zpowers (Subgroup.inv_mem _ hg) (Subgroup.inv_mem _ hh)
  simpa using this

theorem commutator_le_centralizer_of_isCyclic {Φ R A : Subgroup G} (hΦ : IsCyclic Φ)
    (hR : R ≤ normalizer (Φ : Set G)) (hA : A ≤ normalizer (Φ : Set G)) :
    ⁅R, A⁆ ≤ centralizer (Φ : Set G) := by
  obtain ⟨x₀, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq Φ).mp hΦ
  rw [Subgroup.commutator_le]
  intro r hr a ha
  exact commutator_mem_centralizer_zpowers (hR hr) (hA ha)

theorem mul_comm_of_inf_eq_bot {N₁ N₂ : Subgroup G} (h : N₁ ⊓ N₂ = ⊥) {x y : G} (hx : x ∈ N₁)
    (hy : y ∈ N₂) (hxN : x ∈ normalizer (N₂ : Set G)) (hyN : y ∈ normalizer (N₁ : Set G)) :
    x * y = y * x := by
  have h1 : x * y * x⁻¹ * y⁻¹ ∈ N₂ :=
    N₂.mul_mem ((Subgroup.mem_normalizer_iff.mp hxN y).mp hy) (N₂.inv_mem hy)
  have h2 : x * y * x⁻¹ * y⁻¹ ∈ N₁ := by
    have h3 : x * y * x⁻¹ * y⁻¹ = x * (y * x * y⁻¹)⁻¹ := by group
    rw [h3]
    exact N₁.mul_mem hx (N₁.inv_mem ((Subgroup.mem_normalizer_iff.mp hyN x).mp hx))
  have h4 : x * y * x⁻¹ * y⁻¹ ∈ N₁ ⊓ N₂ := ⟨h2, h1⟩
  rw [h, Subgroup.mem_bot] at h4
  exact commutatorElement_eq_one_iff_mul_comm.mp h4

theorem inf_eq_bot_of_isPGroup {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    {N₁ N₂ : Subgroup G} (h₁ : IsPGroup p N₁) (h₂ : IsPGroup r N₂) : N₁ ⊓ N₂ = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  exact (IsPGroup.disjoint_of_ne p r hpr N₁ N₂ h₁ h₂).eq_bot

theorem commutator_le_of_le_normalizer {T X W : Subgroup G} (hX : X ≤ normalizer (T : Set G))
    (hW : W ≤ T) : ⁅X, W⁆ ≤ T := by
  rw [Subgroup.commutator_le]
  intro x hx w hw
  exact commutator_mem_of_mem_normalizer (hX hx) (hW hw)

theorem normalizer_ne_top_of_simple [Finite G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) {q : ℕ} (hq : q.Prime) {Y : Subgroup G}
    (hY : Nat.card Y = q) : normalizer (Y : Set G) ≠ ⊤ := by
  intro h
  have hn : Y.Normal := normalizer_eq_top_iff.mp h
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal Y with hb | ht
  · rw [hb, Subgroup.card_bot] at hY
    exact hq.one_lt.ne hY
  · rw [ht, Subgroup.card_top] at hY
    have : Fact q.Prime := ⟨hq⟩
    have hcyc : IsCyclic G := isCyclic_of_prime_card hY
    obtain ⟨a, b, hab⟩ := hnonab
    exact hab (IsCyclic.commGroup.mul_comm a b)

end CFSG.RankThree.PartOne.Sec9Excl
