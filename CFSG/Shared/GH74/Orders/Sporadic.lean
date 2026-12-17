module

public import CFSG.GH74.E2.Shapes
import CFSG.CharacterTheory.Semidihedral.GL2Recognition.M11Order
import CFSG.F3.Spec

namespace CFSG.GH74.AS16.E2
open CFSG
open CFSG.GH74.E2 hiding Hyp

public theorem card_of_shapeM11
    {K : Type} [Group K] (h : ShapeM11 K) : Nat.card K = 7920 :=
  EvenSporadicStandard.Induction.Fi.card_of_isSporadic (s := .M11) CFSG.Semidihedral.GL2Recognition.card_nativeM11 h

end CFSG.GH74.AS16.E2
