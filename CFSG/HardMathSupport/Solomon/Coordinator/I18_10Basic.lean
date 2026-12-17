module

public import CFSG.GroupTheory.BurnsideNormalComplement
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator

open scoped commutatorElement

theorem i1810_card_sylow_eq_one_of_le_center {H : Type*} [Group H] [Finite H]
    [hperf : Group.IsPerfect H] {p : ℕ} [Fact p.Prime] (P : Sylow p H)
    (hP : (P : Subgroup H) ≤ Subgroup.center H) : Nat.card P = 1 := by
  have hPN : Subgroup.normalizer (P : Set H) ≤ Subgroup.centralizer (P : Set H) := by
    intro g _
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    exact (Subgroup.mem_center_iff.1 (hP hx) g).symm
  obtain ⟨K, hKn, -, hidx, -, -, -, -, -, -, hab⟩ :=
    CFSG.GroupTheory.burnside_normal_complement P hPN
  have hK : K = ⊤ := by
    rw [eq_top_iff, ← hperf.commutator_eq_top, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    have h : (QuotientGroup.mk' K) ⁅a, b⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hab _ _
    exact (QuotientGroup.eq_one_iff _).1 h
  rw [← hidx, hK, Subgroup.index_top]

theorem i1810_sup_normal_of_conj {G : Type*} [Group G] {H N : Subgroup G} [hN : N.Normal]
    (h : ∀ g : G, ∀ x ∈ H, g * x * g⁻¹ ∈ H ⊔ N) : (H ⊔ N).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hle : H ⊔ N ≤ (H ⊔ N).comap (MulAut.conj g).toMonoidHom := by
    refine sup_le (fun x hx => ?_) (fun m hm => ?_)
    · rw [Subgroup.mem_comap]
      exact h g x hx
    · rw [Subgroup.mem_comap]
      exact Subgroup.mem_sup_right (hN.conj_mem m hm g)
  exact hle hn

end CFSG.HardMathSupport.Solomon.Coordinator
