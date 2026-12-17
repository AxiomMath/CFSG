module

public import CFSG.LocalAnalysis.StandardType.GGSixTCPSUYModel
public import CFSG.LocalAnalysis.StandardType.GGSixTCPSUComp
public import CFSG.LocalAnalysis.ComponentClassification.PerfectCentralQuotient
import CFSG.LocalAnalysis.ComponentClassification.HarrisLitN36L4Twin
import CFSG.LocalAnalysis.ComponentClassification.BlockTwoProductAction
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBHigherLinearFieldDeterminant
import CFSG.LocalAnalysis.ComponentClassification.GSThmBCatalog7L4EForms
import CFSG.LocalAnalysis.ComponentClassification.NormalizedProductSylow
import CFSG.LocalAnalysis.ComponentClassification.OddSelectorInner
import CFSG.LocalAnalysis.ComponentClassification.OutcomeLocalCTILinearSocle
import CFSG.LocalAnalysis.ComponentClassification.TwoActionFixedInvolution
import CFSG.LocalAnalysis.ComponentClassification.TwoActionInvariantSylow
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogSLAllInvolutions
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogSUFieldOddCore
import CFSG.LocalAnalysis.ComponentInitial.ProjectiveEigenspaceComponent
import CFSG.LocalAnalysis.ProperTwoGeneratedCore.CentralInvolutionStructure
import CFSG.Walter.ReeOrder.JT.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.StandardType.TableCRes

open CFSG.Assembly CFSG.Blueprint CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.Assembly.LowTwoRank CFSG.StandardType CFSG.StandardType.ClassicalPosition

section PerfectSubgroups

open scoped commutatorElement

end PerfectSubgroups

section AverageY

open CFSG.StandardType.ClassicalPosition.Geo

variable {X : Type} [Group X] {n g p : ℕ} {ψ : ↥(Unitary.SU (PSUσ g) n) →* X} {B : Subgroup X}

theorem PSUYsd_isComponentOf {T : Matrix (Fin n) (Fin n) (PSUF g)}
    (hT : formAdj (PSUσ g).toRingHom (Unitary.antidiag n) T = T)
    {s : GL (Fin n) (PSUF g)} (hsT : (s : Matrix (Fin n) (Fin n) (PSUF g)) * T = T)
    (hTs : T * (s : Matrix (Fin n) (Fin n) (PSUF g)) = T)
    (hTc : ∀ c : GL (Fin n) (PSUF g), c ∈ Subgroup.centralizer ({s} : Set (GL (Fin n) (PSUF g))) →
      (c : Matrix (Fin n) (Fin n) (PSUF g)) * T = T * (c : Matrix (Fin n) (Fin n) (PSUF g)))
    (hYq : CFSG.Assembly.IsQuasisimple ↥(PSUYsd n g T)) :
    IsComponentOf (PSUYsd n g T)
      ((Subgroup.centralizer ({s} : Set (GL (Fin n) (PSUF g)))).comap (PSUj n g)) :=
  have hle := PSUYsd_le_centralizer hT hsT hTs
  ⟨hle, IsSubnormal.step hle (PSUYsd_normal_subgroupOf_centralizer hTc) (IsSubnormal.refl _),
    hYq⟩

theorem lieModel_map_PSUYsd {ψ : ↥(Unitary.SU (PSUσ g) n) →* X}
    (hker : ψ.ker ≤ Subgroup.center ↥(Unitary.SU (PSUσ g) n))
    {T : Matrix (Fin n) (Fin n) (PSUF g)} (hT : IsIdempotentElem T)
    (hTa : formAdj (PSUσ g).toRingHom (Unitary.antidiag n) T = T) (hr : 3 ≤ Matrix.rank T)
    (hrq : (Matrix.rank T, 2 ^ (g + 1)) ≠ (3, 2)) :
    CFSG.Blueprint.LieModel
      (↥((PSUYsd n g T).map ψ) ⧸ Subgroup.center ↥((PSUYsd n g T).map ψ))
      .PSU (Matrix.rank T) 2 (g + 1) := by
  have hYq := isQuasisimple_PSUYsd hT hTa hr hrq
  have : Group.IsPerfect ↥(PSUYsd n g T) := ⟨hYq.1⟩
  let f : ↥(PSUYsd n g T) →* ↥((PSUYsd n g T).map ψ) := ψ.subgroupMap (PSUYsd n g T)
  have hsurj : Function.Surjective f := ψ.subgroupMap_surjective (PSUYsd n g T)
  have hfker : f.ker ≤ Subgroup.center ↥(PSUYsd n g T) := by
    intro u hu
    have hu' : (u : ↥(Unitary.SU (PSUσ g) n)) ∈ ψ.ker := by
      rw [MonoidHom.mem_ker] at hu ⊢
      have := congrArg Subtype.val hu
      exact this
    rw [Subgroup.mem_center_iff]
    intro w
    exact Subtype.ext ((Subgroup.mem_center_iff.mp (hker hu')) w.1)
  exact blueprintLieModel_PSU_of_mulEquiv
    (CFSG.ComponentClassification.PerfectCentralQuotient.equivalence f hsurj hfker)
    (lieModel_PSUYsd hT hTa hr hrq)

theorem PSULiftHyp.exists_avgY [Finite X] (hH : PSULiftHyp n g ψ p B)
    (hpq : ¬ p ∣ 2 ^ (g + 1) + 1) (hpF : ¬ p ∣ Nat.card (PSUF g)ˣ)
    {S : Set (GL (Fin n) (PSUF g))} {ε e : Matrix (Fin n) (Fin n) (PSUF g)}
    (hb : PSUBlock ψ B S ε e) {D J : Subgroup X} (hDB : D ≤ B) (hDcard : Nat.card D = p ^ 2)
    (hjc : B ⊓ Subgroup.centralizer (J : Set X) = D)
    (hSD : ∀ d ∈ D, ∀ s ∈ psuE ψ B, IsGLLift (PSUj n g) ψ s d → s ∈ S)
    {J' : Subgroup ↥(Unitary.SU (PSUσ g) n)}
    (hJ'g : IsComponentOf J'
      ⁅glBlockCentralizer (PSUj n g) S ε, glBlockCentralizer (PSUj n g) S ε⁆)
    (hJ'm : J'.map ψ = J)
    (hd : 2 ≤ blockDegree (Algebra.adjoin (PSUF g) (Units.val '' S)) e)
    {y : X} (hyD : y ∈ D)
    (hye : ((hH.lam hpq ⟨y, hDB hyD⟩ : GL (Fin n) (PSUF g)) : Matrix (Fin n) (Fin n) (PSUF g)) *
      e = e) :
    ∃ T : Matrix (Fin n) (Fin n) (PSUF g), IsIdempotentElem T ∧
      formAdj (PSUσ g).toRingHom (Unitary.antidiag n) T = T ∧
      (∀ c : GL (Fin n) (PSUF g),
        c * (hH.lam hpq ⟨y, hDB hyD⟩ : GL (Fin n) (PSUF g)) =
          (hH.lam hpq ⟨y, hDB hyD⟩ : GL (Fin n) (PSUF g)) * c →
        (c : Matrix (Fin n) (Fin n) (PSUF g)) * T = T * (c : Matrix (Fin n) (Fin n) (PSUF g))) ∧
      6 ≤ Matrix.rank T ∧ J' ≤ PSUYsd n g T ∧
      IsComponentOf ((PSUYsd n g T).map ψ) (ψ.range ⊓ Subgroup.centralizer ({y} : Set X)) ∧
      J ≤ (PSUYsd n g T).map ψ ∧ CFSG.Assembly.IsQuasisimple ↥(PSUYsd n g T) ∧
      CFSG.Blueprint.LieModel
        (↥((PSUYsd n g T).map ψ) ⧸ Subgroup.center ↥((PSUYsd n g T).map ψ))
        .PSU (Matrix.rank T) 2 (g + 1) := by
  classical
  obtain ⟨-, hTidem, hTadj, hsT, hTs, -, hεT, hrk⟩ := hb.avg_spec hH hpq hDB hSD hyD hye
  set s : GL (Fin n) (PSUF g) := (hH.lam hpq ⟨y, hDB hyD⟩ : GL (Fin n) (PSUF g)) with hs
  set T : Matrix (Fin n) (Fin n) (PSUF g) := avgPow s p with hT
  have hblock := hb.three_mul_blockDegree_le_rank hH hDcard hjc hJ'g hJ'm
  have hrank : 6 ≤ Matrix.rank T := by omega
  have hr3 : 3 ≤ Matrix.rank T := by omega
  have hrq : (Matrix.rank T, 2 ^ (g + 1)) ≠ (3, 2) := by
    intro h
    have := congrArg Prod.fst h
    simp only at this
    omega
  have hYq := isQuasisimple_PSUYsd hTidem hTadj hr3 hrq
  have hTc : ∀ c : GL (Fin n) (PSUF g), c ∈ Subgroup.centralizer ({s} : Set (GL (Fin n) (PSUF g))) →
      (c : Matrix (Fin n) (Fin n) (PSUF g)) * T = T * (c : Matrix (Fin n) (Fin n) (PSUF g)) := by
    intro c hc
    rw [Subgroup.mem_centralizer_iff] at hc
    have hcs : c * s = s * c := (hc s (Set.mem_singleton s)).symm
    exact commute_avgPow hcs p
  have hY := PSUYsd_isComponentOf hTadj hsT hTs hTc hYq
  have hJ'Y : J' ≤ PSUYsd n g T := by
    have hG : ⁅glBlockCentralizer (PSUj n g) S ε, glBlockCentralizer (PSUj n g) S ε⁆ ≤
        glBlockCentralizer (PSUj n g) S ε :=
      Subgroup.commutator_le.mpr fun a ha b hb' =>
        (glBlockCentralizer (PSUj n g) S ε).mul_mem
          ((glBlockCentralizer (PSUj n g) S ε).mul_mem
            ((glBlockCentralizer (PSUj n g) S ε).mul_mem ha hb')
            ((glBlockCentralizer (PSUj n g) S ε).inv_mem ha))
          ((glBlockCentralizer (PSUj n g) S ε).inv_mem hb')
    exact hJ'g.1.trans (hG.trans (glBlockCentralizer_le_PSUYsd hεT))
  have hmapC := hH.map_centralizer_lam hpq hpF (hDB hyD)
  have hYm : IsComponentOf ((PSUYsd n g T).map ψ)
      (ψ.range ⊓ Subgroup.centralizer ({y} : Set X)) := by
    rw [← hmapC]
    exact CFSG.ComponentClassification.HarrisLit.N36.isComponentOf_map_of_ker_le_center ψ hH.ker hY
  refine ⟨T, hTidem, hTadj, fun c hc => commute_avgPow hc p, hrank, hJ'Y, hYm, ?_, hYq, ?_⟩
  · rw [← hJ'm]
    exact Subgroup.map_mono hJ'Y
  · exact lieModel_map_PSUYsd hH.ker hTidem hTadj hr3 hrq

end AverageY

end CFSG.StandardType.TableCRes
