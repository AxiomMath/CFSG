module

public import CFSG.LocalAnalysis.GLTheoremB.I2810.Defs
public import CFSG.LieType.ChevTwo.Defs
import CFSG.LocalAnalysis.GLTheoremB.I2810.StronglyRealV
import CFSG.LocalAnalysis.GLTheoremB.I2810.StronglyRealAut
import CFSG.LocalAnalysis.GLTheoremB.I2810.StronglyRealInd
import CFSG.LocalAnalysis.GLTheoremB.I2810.StronglyRealFour
import CFSG.Assembly.ComponentTypeDefs

public section

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.LocalAnalysis.GLTheoremB.Prop95Iv
open CFSG.LieType.ChevTwo
open scoped commutatorElement

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810

section ActionOnV
variable {X : Type} [Group X] [Finite X] {W K S : Subgroup X} [W.Normal]

theorem strongly_real_small {V : Type} [Group V] [Finite V]
    (hc : ∀ a b : V, a * b = b * a)
    (h2 : ∀ v : V, v * v = 1) {τ y : MulAut V} (hτ : τ * τ = 1) (hinv : τ * y * τ⁻¹ = y⁻¹)
    (hy : Odd (orderOf y)) (hidx : (fixV' (Subgroup.zpowers τ)).index ≤ 4) :
    orderOf y = 1 ∨ orderOf y = 3 ∨ orderOf y = 5 := by
  let : CommGroup V := { ‹Group V› with mul_comm := hc }
  exact strongly_real_small_comm h2 hτ hinv hy hidx

end ActionOnV

section CaseFour
variable {X : Type} [Group X] [Finite X] {W K S : Subgroup X} [W.Normal]

end CaseFour

section CaseOneRank
variable {X : Type} [Group X] [Finite X] {W K S : Subgroup X} [W.Normal]

end CaseOneRank

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810
