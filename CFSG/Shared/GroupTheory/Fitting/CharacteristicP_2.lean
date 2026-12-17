module

public import CFSG.Foundations.Basic
import CFSG.GroupTheory.Fitting.CharacteristicP
import CFSG.GroupTheory.LocalCores.Components

namespace CFSG.ProperTwoGeneratedCore.Lemma37.QuasisimpleCore.BaseConfig
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.ClassicalInvolution.Asc77.AscThmA.normal_layer : (CFSG.layer X).Normal := by
  rw [CFSG.layer_eq_componentClassification]
  exact CFSG.ComponentClassification.Layer.normal X

end CFSG.ProperTwoGeneratedCore.Lemma37.QuasisimpleCore.BaseConfig

namespace CFSG.SeitzReduction.RankOne
open Subgroup

public theorem centralizer_layer_eq_bot_of_pCore_eq_bot {K : Type} [Group K] [Finite K]
    (hO : CFSG.pPrimeCore 2 K = ⊥) (h2 : CFSG.pCore 2 K = ⊥) :
    centralizer ((CFSG.layer K : Subgroup K) : Set K) = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF : CFSG.fittingSubgroup K = ⊥ := (CFSG.Fitting_eq_pcore K 2 hO).trans h2
  have hgen : CFSG.generalizedFitting K = CFSG.layer K := by
    rw [CFSG.generalizedFitting, hF, bot_sup_eq]
  have hle : centralizer ((CFSG.layer K : Subgroup K) : Set K) ≤ CFSG.layer K :=
    hgen ▸ CFSG.centralizer_generalizedFitting_le K
  set Z := centralizer ((CFSG.layer K : Subgroup K) : Set K) with hZ
  have hEc : (CFSG.layer K).Characteristic := CFSG.LocalCores.layer_characteristic (G := K)
  have hEn : (CFSG.layer K).Normal := inferInstance
  have hZn : Z.Normal := inferInstance
  have hZc : IsMulCommutative Z := ⟨⟨fun a b => Subtype.ext <| by
    have hb : (b : K) ∈ CFSG.layer K := hle b.2
    exact (mem_centralizer_iff.mp a.2 b hb).symm⟩⟩
  have hZnil : Group.IsNilpotent Z := inferInstance
  have hZF : Z ≤ CFSG.fittingSubgroup K := le_sSup ⟨hZn, hZnil⟩
  rw [hF] at hZF
  exact le_bot_iff.mp hZF

end CFSG.SeitzReduction.RankOne

namespace CFSG.OddStandard.AltStdSec
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem centralizer_layer_eq_bot (hF : CFSG.fittingSubgroup X = ⊥) :
    centralizer (CFSG.layer X : Set X) = ⊥ := by
  have hFL : CFSG.generalizedFitting X = CFSG.layer X := by
    simp only [CFSG.generalizedFitting.eq_sup]
    rw [hF, bot_sup_eq]
  rw [eq_bot_iff]
  intro x hx
  have hxL : x ∈ CFSG.layer X := by
    have h1 := CFSG.centralizer_generalizedFitting_le X (by rw [hFL]; exact hx)
    rwa [hFL] at h1
  have hmem : x ∈ (center (CFSG.layer X)).map (CFSG.layer X).subtype := by
    refine ⟨⟨x, hxL⟩, Subgroup.mem_center_iff.2 (fun g => Subtype.ext ?_), rfl⟩
    exact (mem_centralizer_iff.1 hx g g.2)
  have h2 := center_layer_le_fitting (X := X) hmem
  rw [hF] at h2
  exact h2

end CFSG.OddStandard.AltStdSec

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open Subgroup
open CFSG
open scoped commutatorElement

public theorem centralizer_generalizedFitting_le_fitting' (A : Type) [Group A] [Finite A] :
    centralizer ((generalizedFitting A : Subgroup A) : Set A) ≤ fittingSubgroup A :=
  Quasithin.G8.centralizer_generalizedFitting_le_fitting A

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.ComponentClassification.CatalogueU
open Subgroup

public theorem centralizer_generalizedFitting_eq_bot_of_simple {X : Type*} [Group X] [Finite X]
    (hsimple : IsSimpleGroup (CFSG.generalizedFitting X))
    (hnab : ∃ a b : CFSG.generalizedFitting X, a * b ≠ b * a) :
    centralizer (CFSG.generalizedFitting X : Set X) = ⊥ := by
  set F := CFSG.generalizedFitting X
  have hle : centralizer (F : Set X) ≤ F := CFSG.centralizer_generalizedFitting_le X
  have hcenter : center F = ⊥ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal (center F) with h | h
    · exact h
    · obtain ⟨a, b, hab⟩ := hnab
      exact absurd (mem_center_iff.mp (h ▸ mem_top b) a) hab
  refine eq_bot_iff.2 fun x hx => ?_
  have hxF := hle hx
  have hxZ : (⟨x, hxF⟩ : F) ∈ center F := by
    rw [mem_center_iff]
    intro g
    exact Subtype.ext (mem_centralizer_iff.mp hx g g.2)
  rw [hcenter, mem_bot] at hxZ
  exact (mem_bot).2 (congrArg Subtype.val hxZ)

end CFSG.ComponentClassification.CatalogueU
