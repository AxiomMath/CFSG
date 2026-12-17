module

public import CFSG.RankThree.LocalRank.SolvablePrimeComplementCore
import CFSG.SignalizerFunctorTheorem.Nonsolvable.SolComponent.Radical
import CFSG.LocalAnalysis.ComponentClassification.Components

public section

namespace CFSG.RankThree

open CFSG CFSG.RankThree.LocalRank

variable {G : Type*} [Group G] [Finite G]

theorem solvable_radical_subnormal_intersection {H : Subgroup G} (hH : H.IsSubnormal) :
    inSubgroup solvableRadical H = H ⊓ solvableRadical G ∧
      (Group.IsSolvable H → H ≤ solvableRadical G) :=
  ⟨CFSG.SignalizerFunctorTheorem.Nonsolvable.map_subtype_solvableRadical_eq_inf hH,
    CFSG.SignalizerFunctorTheorem.Nonsolvable.le_solvableRadical_of_isSubnormal hH⟩

omit [Finite G] in
theorem aschbacherSolvableCore_map_mulEquiv {A B : Type*} [Group A] [Group B] [Finite A]
    {p : ℕ} (hp : p.Prime) (φ : A ≃* B) :
    (aschbacherSolvableCore p A).map φ.toMonoidHom = aschbacherSolvableCore p B := by
  have : Finite B := Finite.of_equiv A φ.toEquiv
  rw [aschbacherSolvableCore_eq_solvablePrimeComplementCore hp,
    aschbacherSolvableCore_eq_solvablePrimeComplementCore hp]
  exact CFSG.RankThreeEvenClassification.Helpers.solvablePrimeComplementCore_map_equiv p hp φ

theorem inSubgroup_aschbacherSolvableCore_top {p : ℕ} (hp : p.Prime) :
    inSubgroup (aschbacherSolvableCore p) (⊤ : Subgroup G) = aschbacherSolvableCore p G :=
  aschbacherSolvableCore_map_mulEquiv hp Subgroup.topEquiv

theorem solvable_prime_complement_core_subnormal_intersection {p : ℕ} (hp : p.Prime)
    {H : Subgroup G} (hH : H.IsSubnormal) :
    inSubgroup (aschbacherSolvableCore p) H = H ⊓ aschbacherSolvableCore p G := by
  rw [inSubgroup_aschbacherSolvableCore_eq_thetaCoreOf hp,
    CFSG.RankThreeEvenClassification.Helpers.thetaCoreOf_subnormal_intersection p hp
      (Open.IsSubnormal.of_mathlib hH),
    ← inSubgroup_aschbacherSolvableCore_eq_thetaCoreOf hp, inSubgroup_aschbacherSolvableCore_top hp]

end CFSG.RankThree

end

namespace CFSG.RankThree.Theta
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

public theorem center_map_le_pCore_three (hθ : aschbacherSolvableCore 3 G = ⊥) {K : Subgroup G}
    (hK : IsComponent K) : (center K).map K.subtype ≤ pCore 3 G := by
  have hr : ∀ r : ℕ, r.Prime → r ≠ 3 → pCore r G = ⊥ := fun r hr hr3 => le_bot_iff.1
    (hθ ▸ (solvable_prime_complement_core_characterization Nat.prime_three).2.2.2.2.2.2 r hr hr3)
  have hF : fittingSubgroup G ≤ pCore 3 G := by
    rw [LocalCores.fittingSubgroup_eq_iSup_pCore]
    refine iSup_le fun r => ?_
    by_cases h : (r : ℕ) = 3
    · rw [h]
    · rw [hr r (Nat.prime_of_mem_primeFactors r.2) h]
      exact bot_le
  have : (layer G).Characteristic := LocalCores.layer_characteristic
  set N : Subgroup G := layer G ⊓ centralizer (layer G : Set G) with hN
  have hNc : IsMulCommutative N :=
    ⟨⟨fun a b => Subtype.ext (mem_centralizer_iff.1 b.2.2 a a.2.1)⟩⟩
  have hNF : N ≤ fittingSubgroup G :=
    LocalCores.fitting_characteristic.2.2 N inferInstance inferInstance
  refine le_trans ?_ (hNF.trans hF)
  intro z hz
  exact (LocalCores.mem_map_center_iff (layer G)).1
    (LocalCores.center_component_le_center_layer hK hz)

end CFSG.RankThree.Theta

namespace CFSG.RankThree.PartOne.ThetaFreeEmbedding
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open scoped commutatorElement
variable {H : Type*} [Group H] [Finite H]

end CFSG.RankThree.PartOne.ThetaFreeEmbedding

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R3.Thm90
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank

public theorem isQuasisimple_thetaQuot_of_mulEquiv {A B : Type*} [Group A] [Group B] [Finite A]
    (e : A ≃* B) (hA : CFSG.IsQuasisimple (A ⧸ aschbacherSolvableCore 3 A)) :
    CFSG.IsQuasisimple (B ⧸ aschbacherSolvableCore 3 B) :=
  LocalCores.isQuasisimple_of_mulEquiv
    (QuotientGroup.congr _ _ e
      (CFSG.RankThree.aschbacherSolvableCore_map_mulEquiv Nat.prime_three e)) hA

end CFSG.RankThree.PartTwo.Sec15.Sylow155R3.Thm90
