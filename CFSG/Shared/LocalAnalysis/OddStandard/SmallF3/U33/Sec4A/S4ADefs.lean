module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Sec4A.S4ADefs
import CFSG.Mathlib.GroupTheory.Index

namespace CFSG.OddStandard.SmallF3.HarrisU33.L34Z
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_eq_ncard_conjIn_mul (H : Subgroup G) (s : G) :
    Nat.card H = (conjIn H s).ncard * Nat.card (H ⊓ centralizer ({s} : Set G) : Subgroup G) := by
  have hrange : conjIn H s = Set.range (fun c : H => (c : G) * s * (c : G)⁻¹) := by
    ext u
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, k.2, rfl⟩
  have h1 : Nat.card ↥(Set.range fun c : H => (c : G) * s * (c : G)⁻¹) =
      ((centralizer ({s} : Set G)).comap H.subtype).index := S4A.card_conj_orbit H.subtype s
  have h2 := Subgroup.card_mul_index ((centralizer ({s} : Set G)).comap H.subtype)
  have h3 : Nat.card ↥((centralizer ({s} : Set G)).comap H.subtype) =
      Nat.card ↥(H ⊓ centralizer ({s} : Set G)) := by
    have e := Subgroup.inf_subgroupOf_left (centralizer ({s} : Set G)) H
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (inf_le_left : H ⊓ centralizer ({s} : Set G) ≤ H)).toEquiv, e]
    rfl
  rw [hrange, ← _root_.Nat.card_coe_set_eq (Set.range fun c : H => (c : G) * s * (c : G)⁻¹),
    h1, ← h2, ← h3]
  exact mul_comm _ _

end CFSG.OddStandard.SmallF3.HarrisU33.L34Z
