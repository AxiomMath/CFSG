module

public import CFSG.GroupTheory.AbelianNormalCoprimeComplementLifting
public import CFSG.Alternating.Multipliers.Small
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Shared.Mathlib.GroupTheory.Index

public section

namespace CFSG.Quasithin.EmptyFaithful.Stellmacher.OrdinaryProofs.L3YC

open Subgroup
open scoped commutatorElement

section Central

variable {G : Type*} [Group G]

theorem comm_mul_central_right {z c d : G} (hz : z ∈ Subgroup.center G) :
    ⁅d, z * c⁆ = ⁅d, c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, StandardType.commutatorElement_center_right hz d, one_mul, center_conj_eq hz]

theorem inf_ne_bot_of_perfect [Finite G] [Group.IsPerfect G] {N E : Subgroup G}
    (hN : N ≤ Subgroup.center G) (hN3 : Nat.card N = 3) (m : ℕ) (hG : Nat.card G = 27 * m)
    (hm : Nat.Coprime m 3) (hE : Nat.card E = 9) : N ⊓ E ≠ ⊥ := by
  intro h
  have : N.Normal := Subgroup.normal_of_le_center hN
  have : IsMulCommutative N :=
    ⟨⟨fun a b => Subtype.ext (central_comm (hN a.2) (b : G))⟩⟩
  have hcard := card_sup_eq_mul h
  rw [hN3, hE] at hcard
  have hidx : (N ⊔ E).index = m := by
    have h1 := card_mul_index (N ⊔ E)
    rw [hcard, hG] at h1
    omega
  have hcop : Nat.Coprime (N ⊔ E).index (Nat.card N) := by
    rw [hidx, hN3]
    exact hm
  obtain ⟨D, -, hND, hsup⟩ :=
    CFSG.GroupTheory.abelian_normal_coprime_index_complement_lifting N (N ⊔ E) E hcop h rfl
  have hcomm : commutator G ≤ D := by
    show ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ D
    rw [commutator_le]
    intro g _ g' _
    have hg : g ∈ N ⊔ D := by
      rw [hsup]
      exact Subgroup.mem_top g
    have hg' : g' ∈ N ⊔ D := by
      rw [hsup]
      exact Subgroup.mem_top g'
    obtain ⟨n, hn, d, hd, rfl⟩ := mem_sup_of_normal_left.mp hg
    obtain ⟨n', hn', d', hd', rfl⟩ := mem_sup_of_normal_left.mp hg'
    rw [comm_central_mul_left (hN hn), comm_mul_central_right (hN hn')]
    simp only [commutatorElement_def]
    exact D.mul_mem (D.mul_mem (D.mul_mem hd hd') (D.inv_mem hd)) (D.inv_mem hd')
  rw [Group.IsPerfect.commutator_eq_top] at hcomm
  have hDtop : D = ⊤ := top_le_iff.mp hcomm
  rw [hDtop, inf_top_eq] at hND
  rw [hND, card_bot] at hN3
  omega

end Central

section A7

open CFSG.RankThree.PerfectCover CFSG.Alternating.Multipliers

end A7

end CFSG.Quasithin.EmptyFaithful.Stellmacher.OrdinaryProofs.L3YC

end
