module

public import CFSG.HardMathSupport.Lang.E6Descent.OuterFixed27TwistedE6Core
import CFSG.HardMathSupport.Malle.E27Lie.ExcCross.TwE6Core

namespace CFSG.StandardType.SCFourCover
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Lang.E6Descent
open CFSG.RankThree.Classical2
variable {Ω : Type} [Field Ω] (Fr : Ω →+* Ω)

public theorem conj_weylElt_mem_Rgrp {g0 : ModGL Tag.E6 Ω} (hg0 : g0 ∈ adjointGroup Tag.E6 Ω)
    (hgn : g0⁻¹ * twistE6 Ω Fr g0 = TwistedDiag.n0 Ω) (i : Fin Tag.E6.rank) :
    g0 * weylElt Tag.E6 Ω i 1 * g0⁻¹ ∈ TwistedDiag.Rgrp Ω Fr := by
  refine (TwistedDiag.mem_thetaFixed_iff_conj Fr hg0 hgn _).1
    ⟨weylElt_mem_adjointGroup (τ := Tag.E6) i 1, ?_⟩
  change TwistedDiag.theta Fr (weylElt Tag.E6 Ω i 1) = weylElt Tag.E6 Ω i 1
  rw [TwistedDiag.theta_apply]
  exact CFSG.HardMathSupport.Malle.E27Lie.ExcCross.weylElt_twistFixed6 (L := Ω) Fr
    (fun u => twE6W0_smul u) i

end CFSG.StandardType.SCFourCover
