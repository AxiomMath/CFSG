module

public import CFSG.GH74.E2.Shapes
import CFSG.GH74.Orders.LieType

namespace CFSG.GH74.AS16.E2
open CFSG
open CFSG.GH74.E2 hiding Hyp

public theorem card_of_shapeU33 {K : Type} [Group K] (h : ShapeU33 K) : Nat.card K = 6048 := by
  rw [CFSG.GH74.card_of_lieModel_PSU (by norm_num) (by norm_num) h]
  decide

end CFSG.GH74.AS16.E2

namespace CFSG.GH74.AS16.E2
open CFSG
open CFSG.GH74.E2 hiding Hyp

public theorem card_of_shapeL28 {K : Type} [Group K] (h : ShapeL28 K) : Nat.card K = 504 := by
  rw [CFSG.GH74.card_of_lieModel_PSL (by norm_num) h]
  decide

end CFSG.GH74.AS16.E2

namespace CFSG.GH74.AS16.E2
open CFSG
open CFSG.GH74.E2 hiding Hyp

public theorem card_of_shapeSz8
    {K : Type} [Group K] (h : ShapeSz8 K) : Nat.card K = 29120 := by
  rw [CFSG.GH74.card_of_lieModel_twistedB2 h]
  decide

end CFSG.GH74.AS16.E2

namespace CFSG.GH74.AS16.E2
open CFSG
open CFSG.GH74.E2 hiding Hyp

public theorem card_of_shapeL33 {K : Type} [Group K] (h : ShapeL33 K) : Nat.card K = 5616 := by
  rw [CFSG.GH74.card_of_lieModel_PSL (by norm_num) h]
  decide

end CFSG.GH74.AS16.E2
