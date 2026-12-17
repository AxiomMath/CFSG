module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Permutation.AlternatingAutomorphism.JohnsonGraphAction
import CFSG.Permutation.AlternatingAutomorphism.JohnsonGraphIso
import CFSG.Permutation.AlternatingAutomorphism.ThreeCycle
import CFSG.Permutation.AlternatingAutomorphism.ThreeCyclesPreserved
import CFSG.Mathlib.GroupTheory.Perm.Cycle.Type

public section

namespace CFSG

namespace AlternatingAutomorphism

open Equiv Equiv.Perm Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private theorem eq_of_forall_map_eq {σ τ : Perm α} (hα : 4 ≤ Fintype.card α)
    (h : ∀ s : Finset α, #s = 3 → s.map σ.toEmbedding = s.map τ.toEmbedding) : σ = τ := by
  classical
  ext x
  by_contra hne
  have hx : x ≠ τ.symm (σ x) := fun hx => hne ((symm_apply_eq τ).mp hx.symm)
  obtain ⟨s, hxs, hsy, hs⟩ := exists_subsuperset_card_eq (s := {x}) (n := 3)
    (t := univ.erase (τ.symm (σ x))) (by simpa using hx) (by simp)
    (by rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
  have : σ x ∈ s.map τ.toEmbedding := h s hs ▸ mem_map_of_mem _ (hxs (mem_singleton_self x))
  exact (mem_erase.mp (hsy (mem_map_equiv.mp this))).1 rfl

theorem exists_perm_conj (hα : Fintype.card α = 5 ∨ 7 ≤ Fintype.card α)
    (f : MulAut (alternatingGroup α)) :
    ∃ σ : Perm α, ∀ g : alternatingGroup α, (f g : Perm α) = σ * g * σ⁻¹ := by
  obtain ⟨F, hF⟩ := exists_johnsonGraph_iso (isThreeCycle_map_iff hα f)
  obtain ⟨σ, hσ⟩ := johnsonGraph.exists_perm_of_iso (by omega) F
  have hsupp {c : alternatingGroup α} (hc : (c : Perm α).IsThreeCycle) :
      (f c : Perm α).supportFinset = (c : Perm α).supportFinset.map σ.toEmbedding :=
    (hF c hc).symm.trans (hσ _)
  refine ⟨σ, fun g => eq_mul_inv_iff_mul_eq.mpr (eq_of_forall_map_eq (by omega) fun s hs => ?_)⟩
  obtain ⟨c, hc, rfl⟩ := exists_alternatingGroup_isThreeCycle_support_eq hs
  have := hsupp (c := g * c * g⁻¹) (by simpa using isThreeCycle_conj hc g)
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, supportFinset_conj, hsupp hc,
    map_map] at this
  convert this using 2 <;> ext <;> simp

theorem exists_perm_conj_of_degree_eq_five_or_seven_le {n : ℕ} (hn : n = 5 ∨ 7 ≤ n)
    (f : MulAut (alternatingGroup (Fin n))) :
    ∃ σ : Perm (Fin n), ∀ g : alternatingGroup (Fin n),
      (f g : Perm (Fin n)) = σ * (g : Perm (Fin n)) * σ⁻¹ :=
  exists_perm_conj (by simpa using hn) f

end AlternatingAutomorphism

end CFSG

end

namespace CFSG.ComponentClassification.UnbalancedGS.AlternatingModel
open Equiv
open Equiv.Perm

public theorem _root_.CFSG.mem_alt8_of_two_swaps {a b c d : Fin 8} (hab : a ≠ b) (hcd : c ≠ d) :
    swap a b * swap c d ∈ alternatingGroup (Fin 8) := by
  rw [mem_alternatingGroup, map_mul, sign_swap hab, sign_swap hcd]
  decide

end CFSG.ComponentClassification.UnbalancedGS.AlternatingModel

namespace CFSG.ComponentClassification.CatFactsL4U4.Idx
open CFSG
open Subgroup
open Equiv
open Equiv.Perm
open scoped commutatorElement
variable {m : ℕ}

public theorem card_centralizer_inv {π : Perm (Fin m)} (hπ2 : π * π = 1) (hπ1 : π ≠ 1) :
    Nat.card (centralizer ({π} : Set (Perm (Fin m)))) =
      (m - 2 * Multiset.card π.cycleType).factorial * 2 ^ Multiset.card π.cycleType *
        (Multiset.card π.cycleType).factorial := by
  have hct := cycleType_involution hπ2
  set k := Multiset.card π.cycleType with hk
  have hk0 : k ≠ 0 := by
    intro h0
    apply hπ1
    rw [← cycleType_eq_zero, hct, h0, Multiset.replicate_zero]
  rw [nat_card_centralizer, hct, Multiset.sum_replicate, Multiset.prod_replicate,
    Multiset.toFinset_replicate]
  simp only [hk0, ↓reduceIte, Finset.prod_singleton, Multiset.count_replicate_self,
    Fintype.card_fin, smul_eq_mul]
  rw [mul_comm k 2]

end CFSG.ComponentClassification.CatFactsL4U4.Idx

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L617P
open Subgroup
open scoped commutatorElement

public theorem exists_zpowers_eq {G : Type} [Group G] [Finite G] {T : Subgroup G}
    (hT : Nat.card T = 3) : ∃ t : G, orderOf t = 3 ∧ T = zpowers t := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnt : Nontrivial ↥T := Finite.one_lt_card_iff_nontrivial.mp (by rw [hT]; norm_num)
  obtain ⟨t, ht1⟩ := exists_ne (1 : ↥T)
  have hord : orderOf t = 3 := by
    have h1 : orderOf t ∣ 3 := hT ▸ orderOf_dvd_natCard t
    rcases (Nat.dvd_prime Nat.prime_three).mp h1 with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) ht1
    · exact h
  have hordG : orderOf (t : G) = 3 := by
    rw [Subgroup.orderOf_coe]
    exact hord
  refine ⟨(t : G), hordG, ?_⟩
  symm
  exact Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr t.2) (by rw [Nat.card_zpowers, hordG, hT])

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L617P
