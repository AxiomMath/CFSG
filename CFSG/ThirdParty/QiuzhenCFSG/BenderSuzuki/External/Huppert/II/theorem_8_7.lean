module

public import Mathlib.FieldTheory.Finite.GaloisField

namespace CFSG
end CFSG
open CFSG

/-!
# Huppert II.8.7

The source proves that the norm of a finite extension of finite fields is
surjective.  We record the units-valued form used in Huppert II.10.12.
-/

namespace CFSG.BenderSuzuki
namespace External

universe u v

end External
end CFSG.BenderSuzuki

namespace CFSG

public theorem _root_.CFSG.Quasithin.F112R.St84.Sp44.card_units_galoisField :
    Nat.card (GaloisField 2 2)ˣ = 3 := by
  have hF : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 (by norm_num)]
    norm_num
  rw [Nat.card_units, hF]

end CFSG
