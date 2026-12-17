module

public import CFSG.RankThree.PartOne.S9.MinTwoAction.QuotientBridge
public import CFSG.Foundations.HigherElementaryThompson
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic

public section

namespace CFSG.GH74.GLS.C3.Layer1.Back

open Subgroup CFSG

variable {G : Type} [Group G]

@[expose] noncomputable def conjugateEquiv (H : Subgroup G) (g : G) : ↥H ≃* ↥(conjugate H g) :=
  (Subgroup.equivMapOfInjective H (MulAut.conj g⁻¹).toMonoidHom (MulAut.conj g⁻¹).injective)

theorem pRank_conjugate' [Finite G] (H : Subgroup G) (g : G) :
    pRank 2 ↥(conjugate H g) = pRank 2 ↥H :=
  (CFSG.RankThree.PartOne.Quotient36.pRank_congr_mulEquiv one_lt_two (conjugateEquiv H g)).symm

end CFSG.GH74.GLS.C3.Layer1.Back

end

namespace CFSG.GH74.GLS.C3.Layer1.Thm1G33
open Subgroup
open CFSG
open CFSG.GH74.GLS
open CFSG.GH74.GLS.C3.Layer1
variable {G : Type} [Group G] [Finite G]

end CFSG.GH74.GLS.C3.Layer1.Thm1G33

namespace CFSG.GH74.GLS
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem pRank_le_top' [Finite G] (A : Subgroup G) : pRank 2 ↥A ≤ pRank 2 G := by
  have h1 := C3.Layer1.Back.pRank_mono' (le_top : A ≤ ⊤)
  have h2 : pRank 2 ↥(⊤ : Subgroup G) = pRank 2 G :=
    CFSG.RankThree.PartOne.Quotient36.pRank_congr_mulEquiv one_lt_two (Subgroup.topEquiv (G := G))
  rw [h2] at h1
  exact h1

end CFSG.GH74.GLS
