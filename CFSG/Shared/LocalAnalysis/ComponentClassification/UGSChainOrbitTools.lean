module

public import CFSG.LocalAnalysis.ComponentInitial.KProperPumpUpStatement
public import CFSG.LocalAnalysis.SectionRank.NativeKGroup
import CFSG.LocalAnalysis.ComponentClassification.UGSChainKGroupTwoLayer
import CFSG.LocalAnalysis.ComponentClassification.UGSChainOrbitTools

namespace CFSG.ComponentClassification.TBLit
open CFSG
open Subgroup
open CFSG.Blueprint
open scoped commutatorElement Pointwise
variable {X : Type} [Group X] [Finite X]

public theorem le_pLayer_of_isPComponent_inf (hS : LocalAnalysis.ComponentInitial.SchreierFor Catalog)
    {H : Subgroup X} (hK : SectionRank.IsKGroupCat H) {e : X} (heH : e ∈ H) (he : orderOf e = 2)
    {T : Subgroup X} (hT : T ≤ centralizer ({e} : Set X) ⊓ H)
    (hTpc : IsPComponent 2 (T.subgroupOf (centralizer ({e} : Set X) ⊓ H))) :
    T ≤ (pLayer H 2).map H.subtype := by
  have he' : orderOf (⟨e, heH⟩ : H) = 2 := by rw [Subgroup.orderOf_mk]; exact he
  have hcena := UGSChain.centralizer_mk_eq_subgroupOf heH
  have hT'C : T.subgroupOf H ≤ centralizer ({(⟨e, heH⟩ : H)} : Set H) := by
    rw [hcena]
    intro y hy
    exact mem_subgroupOf.mpr (hT (mem_subgroupOf.mp hy))
  have hT'pc : IsPComponent 2 ((T.subgroupOf H).subgroupOf
      (centralizer ({(⟨e, heH⟩ : H)} : Set H))) := by
    rw [hcena, UnbalancedCorr.isPComponent_subgroupOf_subgroupOf_iff' inf_le_right 2
      Nat.prime_two]
    exact hTpc
  have h := (UGSChain.kGroup_involution_fixed_two_layer_containment_of_schreier hS hK he').1
    _ hT'C hT'pc
  intro t ht
  exact ⟨⟨t, (hT ht).2⟩, h (show (⟨t, (hT ht).2⟩ : H) ∈ T.subgroupOf H from ht), rfl⟩

end CFSG.ComponentClassification.TBLit
