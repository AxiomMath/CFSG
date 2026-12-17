module

public import Mathlib.GroupTheory.PGroup

public section

namespace CFSG.OddStandard.AltStdSmall4.Tower

open Subgroup

@[expose] def PInv {X : Type*} [Group X] (S : Subgroup X) : Prop :=
  Nat.card S = 2 ^ 8 ∧ Nat.card {x : S // x ^ 2 = 1 ∧ x ≠ 1} = 87

structure CentHyp {G : Type*} [Group G] (t : G) : Prop where
  card_le : ∀ S : Subgroup G, S ≤ centralizer {t} → IsPGroup 2 S → Nat.card S ≤ 2 ^ 8
  pinv : ∀ S : Subgroup G, S ≤ centralizer {t} → IsPGroup 2 S → Nat.card S = 2 ^ 8 → PInv S

end CFSG.OddStandard.AltStdSmall4.Tower

end

namespace CFSG.OddStandard.AltStdSmall4.Tower
open Subgroup
open Equiv
variable {X : Type*} {Y : Type*} [Group X] [Group Y]

public theorem PInv.of_mulEquiv {S : Subgroup X} {S' : Subgroup Y} (e : S ≃* S') (h : PInv S) :
    PInv S' := by
  refine ⟨(Nat.card_congr e.toEquiv).symm.trans h.1, Eq.trans ?_ h.2⟩
  refine (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)).symm
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ne_eq]
  rw [← map_pow, MulEquiv.map_eq_one_iff, MulEquiv.map_eq_one_iff]

end CFSG.OddStandard.AltStdSmall4.Tower
