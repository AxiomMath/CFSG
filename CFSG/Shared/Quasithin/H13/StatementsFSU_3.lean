module

public import CFSG.Quasithin.H13.StatementsFSU
import CFSG.Quasithin.Background.BlueprintB2Reduced

namespace CFSG.Quasithin.H13
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem pCoreOf_le_centralizer_reducedAggregate (X : Subgroup G) :
    pCoreOf 2 X ≤ Subgroup.centralizer (reducedAggregate X : Set G) := by
  intro p hp
  obtain ⟨p', hp', rfl⟩ := hp
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  obtain ⟨y', hy', rfl⟩ := hy
  have hp'C : p' ∈ CFSG.pCore 2 ↥X := by assumption
  have h1 := Subgroup.mem_centralizer_iff.mp
    (pCore_le_centralizer_of_isPrimeReduced
      (isPrimeReduced_primeReducedAggregate (E := ↥X) 2) hp'C) y' hy'
  exact congrArg Subtype.val h1

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13.Lem3228
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem le_normalizer_reducedAggregate' (X : Subgroup G) :
    X ≤ Subgroup.normalizer (reducedAggregate X : Set G) := by
  obtain ⟨hN, -, -⟩ := primeReducedAggregate_normal_elementaryAbelian (E := ↥X) 2
  have hsub : (reducedAggregate X).subgroupOf X = primeReducedAggregate (↥X) 2 :=
    Subgroup.comap_map_eq_self_of_injective X.subtype_injective _
  have : ((reducedAggregate X).subgroupOf X).Normal := by
    rw [hsub]
    exact hN
  exact Subgroup.le_normalizer_of_normal_subgroupOf (Subgroup.map_subtype_le _)

end CFSG.Quasithin.H13.Lem3228

namespace CFSG.Quasithin.H13
open CFSG.Open
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem reducedAggregate_le_pCoreOf (X : Subgroup G) : reducedAggregate X ≤ pCoreOf 2 X := by
  unfold reducedAggregate pCoreOf
  apply Subgroup.map_mono
  exact le_pCore_of_isPrimeReduced (isPrimeReduced_primeReducedAggregate 2)

end CFSG.Quasithin.H13
