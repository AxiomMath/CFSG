module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSporadicCasesB
public import CFSG.LocalAnalysis.ComponentInitial.FrontierAssembly
public import CFSG.Sporadic.Schreier.J4SCatalog
public import CFSG.Sporadic.Schreier.Co1CatalogSchreier
public import CFSG.Sporadic.Co2Schreier.Model
public import CFSG.LocalAnalysis.ComponentClassification.CatalogSchreierCases
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSporadicCases
import CFSG.Shared.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch
import CFSG.Shared.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch_2
import CFSG.Shared.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch_3
import CFSG.Shared.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch_4
import CFSG.Shared.Sporadic.Schreier.J4SCatalog

public section

namespace CFSG.LocalAnalysis.ComponentInitial

open CFSG.ComponentClassification.SporadicSchreierDispatch
open CFSG.ComponentClassification.CatalogSchreierCases
open CFSG.ComponentClassification.OuterAutomorphisms

theorem sporadicRep_schreier_of_five
    (hHN : SporadicSchreierCase .HN)
    (hLy : SporadicSchreierCase .Ly) (hTh : SporadicSchreierCase .Th)
    (hB : SporadicSchreierCase .B) (hM : SporadicSchreierCase .M) (S : Type) [Group S]
    [Finite S] [IsSimpleGroup S] (hnonab : ∃ a b : S, a * b ≠ b * a)
    (hS : CFSG.Blueprint.NativeSporadic.SporadicRep S) : Group.IsSolvable (Outer S) :=
  sporadicRep_schreier_of_remaining sporadicSchreierCase_J2 sporadicSchreierCase_J3
    ComponentClassification.CatalogSchreierCases.sporadicSchreierCase_J4 ComponentClassification.CatalogSchreierCases.sporadicSchreierCase_Co1 ComponentClassification.CatalogSchreierCases.sporadicSchreierCase_Co2
    sporadicSchreierCase_Co3 sporadicSchreierCase_Fi22 sporadicSchreierCase_Fi23
    sporadicSchreierCase_Fi24 sporadicSchreierCase_HS sporadicSchreierCase_McL
    sporadicSchreierCase_He sporadicSchreierCase_Ru sporadicSchreierCase_Suz
    sporadicSchreierCase_ON hHN hLy hTh hB hM S hnonab hS

theorem initial_standard_component_frontier_of_five_sporadic
    (hHN : SporadicSchreierCase .HN) (hLy : SporadicSchreierCase .Ly)
    (hTh : SporadicSchreierCase .Th) (hBM : SporadicSchreierCase .B)
    (hM : SporadicSchreierCase .M) (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) (hK : CFSG.Assembly.KProper CFSG.Blueprint.Catalog G)
    (hrank : 3 ≤ CFSG.Assembly.twoRank G) (hcomp : CFSG.Assembly.IsComponentType G)
    (hB : CFSG.Assembly.ComponentType.LocalBProperty G) :
    (∃ t : G, orderOf t = 2 ∧ ∃ L : Subgroup G,
        CFSG.Assembly.IsComponentOf L (Subgroup.centralizer ({t} : Set G)) ∧
          CFSG.Assembly.ComponentType.IsStandardSubgroup L) ∨
      (∃ z : G, orderOf z = 2 ∧ ∃ J : Subgroup G,
        CFSG.Assembly.IsComponentOf J (Subgroup.centralizer ({z} : Set G)) ∧ z ∈ J ∧
          ∃ r : ℕ, 3 ≤ r ∧ ∃ S : Sylow 2 J,
            Nonempty ((S : Subgroup J) ≃* QuaternionGroup (2 ^ (r - 2)))) :=
  initial_standard_component_frontier_of_tits_sporadic tits_model_outer_solvable
    (fun S _ _ _ hnonab hS => sporadicRep_schreier_of_five hHN hLy hTh hBM hM S hnonab hS)
    G hnonab hK hrank hcomp hB

end CFSG.LocalAnalysis.ComponentInitial
