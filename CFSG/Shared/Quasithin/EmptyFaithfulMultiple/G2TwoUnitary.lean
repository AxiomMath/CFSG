module

public import CFSG.Blueprint.Chevalley
import CFSG.Adapters.StatedClassicalUnitaryOrders
import CFSG.ClassicalGroups.Unitary.Simple
import CFSG.Quasithin.EmptyFaithfulMultiple.G2TwoUnitary

namespace CFSG.QuasithinUnique.Id2519
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem g2Two_derived
    {k : Type} [Field k] [Finite k] (hk : Nat.card k = 2) :
    IsSimpleGroup ↥(commutator ↥(adjointGroup .G2 k)) ∧
      Nat.card ↥(commutator ↥(adjointGroup .G2 k)) = 6048 := by
  have hLie := CFSG.Quasithin.EmptyFaithfulMultiple.g2TwoDerivedUnitaryTransport_holds k hk
  rcases hLie with ⟨-, hM⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  · obtain ⟨-, hsimple⟩ := CFSG.ClassicalGroups.Unitary.fam_PSU_simplicity _ 3 3 1 hM
    have hcard := Open.StatedAPI.card_of_statedClassicalModel_psu_three_three hM
    have hDM : (commutator ↥(adjointGroup .G2 k)).map (adjointGroup .G2 k).subtype =
        ⁅adjointGroup .G2 k, adjointGroup .G2 k⁆ := by
      rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
        Subgroup.range_subtype]
    let eD : ↥(commutator ↥(adjointGroup .G2 k)) ≃*
        ↥⁅adjointGroup .G2 k, adjointGroup .G2 k⁆ :=
      ((commutator ↥(adjointGroup .G2 k)).equivMapOfInjective _
        (adjointGroup .G2 k).subtype_injective).trans (MulEquiv.subgroupCongr hDM)
    have := hsimple
    exact ⟨eD.isSimpleGroup, by rw [Nat.card_congr eD.toEquiv, hcard]⟩
  all_goals exact absurd h0 (by norm_num)

end CFSG.QuasithinUnique.Id2519
