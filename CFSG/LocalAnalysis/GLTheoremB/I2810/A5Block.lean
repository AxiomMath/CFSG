module

public import CFSG.LocalAnalysis.GLTheoremB.I2810.Defs
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellNatActual
import CFSG.LocalAnalysis.GLTheoremB.I2810.A5BlockAlt
import CFSG.LocalAnalysis.GLTheoremB.I2810.A5BlockFrame
import CFSG.LocalAnalysis.GLTheoremB.I2810.A5BlockHom
import CFSG.LocalAnalysis.GLTheoremB.I2810.A5BlockLift
import CFSG.LocalAnalysis.GLTheoremB.I2810.A5BlockPure
import CFSG.LocalAnalysis.GLTheoremB.I2810.A5BlockS

public section

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.LocalAnalysis.GLTheoremB.Prop95Iv
open scoped commutatorElement

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810

section CaseThree
variable {X : Type} [Group X] [Finite X] {W K S : Subgroup X} [W.Normal]
section A5Leaves
variable {e : (↥(bar W K) ⧸ Subgroup.center ↥(bar W K)) ≃* ↥(alternatingGroup (Fin 7))}
  {V₄ B : Subgroup ↥(alternatingGroup (Fin 7))} {Ik : Subgroup X}

theorem a5_S_dec (h : Setup28 W K S) (_hR : Red28 W K S)
    {e : (↥(bar W K) ⧸ Subgroup.center ↥(bar W K)) ≃* ↥(alternatingGroup (Fin 7))}
    (hroot : ActsLikeRootFourCQ (bar W S) (bar W K) 7 e)
    (hS4 : Nat.card ↥(bar W S ⊓ bar W K) = 4) (hind : Nat.card ↥(indAut W K S) = 4) :
    ∃ V₄ : Subgroup ↥(alternatingGroup (Fin 7)), IsRootFour V₄ ∧ SOverV4 W K S (piOf e) V₄ :=
  A5S.a5_S_dec_aux h hroot hS4 hind

theorem a5_NK (h : Setup28 W K S) (hR : Red28 W K S)
    {e : (↥(bar W K) ⧸ Subgroup.center ↥(bar W K)) ≃* ↥(alternatingGroup (Fin 7))}
    {V₄ : Subgroup ↥(alternatingGroup (Fin 7))} (hsv : SOverV4 W K S (piOf e) V₄) :
    ∀ g ∈ Subgroup.normalizer (V₄ : Set ↥(alternatingGroup (Fin 7))),
      ∃ k : ↥K, (k : X) ∈ Subgroup.normalizer (S : Set X) ∧ piOf e k = g :=
  A5S.a5_NK_aux h hR hsv

end A5Leaves

end CaseThree

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810
