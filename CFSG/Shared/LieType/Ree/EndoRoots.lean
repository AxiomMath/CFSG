module

public import CFSG.LieType.Chevalley.NativeHolds
public import CFSG.LieType.Ree.Duality
import CFSG.LieType.Ree.EndoRoots
import CFSG.LieType.Simplicity.TitsBits

namespace CFSG.AGLEmbedding
open CFSG.RankThree.PartOne.SEITZX
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Ree
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [CharP K 2]

public theorem yElement_one_eq (i : Fin ReeTag.F4.tag.rank) :
    yElement (τ := ReeTag.F4.tag) (K := K) i 1 =
      xElement i 1 * weylElement ReeTag.F4.tag K i * xElement i 1 := by
  have hn : weylElement ReeTag.F4.tag K i =
      xElement (τ := ReeTag.F4.tag) (K := K) i 1 * yElement i 1 * xElement i 1 := by
    have h := ReeTag.weylElementOf_eq (t := ReeTag.F4) (K := K) i 1
    simp only [inv_one, Units.val_one, CharTwo.neg_eq] at h
    exact h
  rw [hn]
  have hx := RankThree.PartOne.SEITZX.xElement_one_mul_self (K := K) i
  calc yElement (τ := ReeTag.F4.tag) (K := K) i 1
      = (xElement i 1 * xElement i 1) * yElement i 1 * (xElement i 1 * xElement i 1) := by
        rw [hx]; simp
    _ = xElement i 1 * (xElement i 1 * yElement i 1 * xElement i 1) * xElement i 1 := by group

end CFSG.AGLEmbedding
