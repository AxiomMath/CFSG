module

public import Mathlib.GroupTheory.OrderOfElement
public import CFSG.LocalAnalysis.OddStandard.HigherRank.YamadaG23.Y6Q8a

public section

namespace CFSG.OddStandard.HigherRank.YamadaG23

open Subgroup
open scoped commutatorElement

structure Y6Cfg {G : Type} [Group G] (A C0 V : Subgroup G) (a₁ b₁ a₂ b₂ z t u : G) : Prop where
  hA : A = closure {a₁, b₁, a₂, b₂}
  hC0 : C0 = closure {u, t}
  hV : V = zpowers u
  rel : Y6ARel a₁ b₁ a₂ b₂ z
  z_ne : z ≠ 1
  card_A : Nat.card ↥A = 32
  t_ord : orderOf t = 2
  u_ord : orderOf u = 4
  u_sq : u ^ 2 = z
  t_inv : t * u * t⁻¹ = u⁻¹
  t_cent : ∀ a ∈ A, a * t = t * a
  u_cent : ∀ a ∈ A, a * u = u * a

end CFSG.OddStandard.HigherRank.YamadaG23

end

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] {A : Subgroup G} {C0 : Subgroup G} {V : Subgroup G} {a₁ : G} {b₁ : G} {a₂ : G} {b₂ : G} {z : G} {t : G} {u : G}

public lemma _root_.CFSG.OddStandard.HigherRank.YamadaG23.y6_conj_t_eq_inv (h : Y6Cfg A C0 V a₁ b₁ a₂ b₂ z t u) {v : G} (hv : v ∈ V) :
    t * v * t⁻¹ = v⁻¹ := by
  rw [h.hV] at hv
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  rw [← conj_zpow, h.t_inv, inv_zpow]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] {A : Subgroup G} {C0 : Subgroup G} {V : Subgroup G} {a₁ : G} {b₁ : G} {a₂ : G} {b₂ : G} {z : G} {t : G} {u : G}

public lemma _root_.CFSG.OddStandard.HigherRank.YamadaG23.y6_A_comm_V (h : Y6Cfg A C0 V a₁ b₁ a₂ b₂ z t u) :
    ∀ a ∈ A, ∀ v ∈ V, a * v = v * a := by
  intro a ha v hv
  rw [h.hV] at hv
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  have hcomm : Commute a u := h.u_cent a ha
  exact (hcomm.zpow_right k).eq

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {A : Subgroup G} {C0 : Subgroup G} {V : Subgroup G} {a₁ : G} {b₁ : G} {a₂ : G} {b₂ : G} {z : G} {t : G} {u : G}

omit [Finite G] in
public lemma y6_z_inv (h : Y6Cfg A C0 V a₁ b₁ a₂ b₂ z t u) : z⁻¹ = z :=
  inv_eq_of_mul_eq_one_right (by simpa [pow_two] using h.rel.z_sq)

end CFSG.OddStandard.HigherRank.YamadaG23
