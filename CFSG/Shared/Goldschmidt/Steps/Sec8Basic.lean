module

public import CFSG.Open.LocalVocabulary
import CFSG.Goldschmidt.Steps.Sec8Basic
import CFSG.Quasithin.Background.P4InspEndAbs

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open CFSG.Quasithin
open Subgroup

public theorem w183KleinData {Y : Type*} [Group Y] [Finite Y] {A : Subgroup Y}
    (h4 : Nat.card A = 4) (hel : IsElemAbelian 2 A) :
    ∃ a b : Y, a ∈ A ∧ b ∈ A ∧ a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ a * a = 1 ∧ b * b = 1 ∧
      a * b = b * a ∧ ∀ x ∈ A, x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  obtain ⟨x, y, hx1, hy1, hxy⟩ :=
    CFSG.Quasithin.G11.P4InspEnd.p4inspend_two_ne_one (P := A) (by omega)
  have ha1 : (x : Y) ≠ 1 := fun h => hx1 (Subtype.ext h)
  have hb1 : (y : Y) ≠ 1 := fun h => hy1 (Subtype.ext h)
  have hab : (x : Y) ≠ y := fun h => hxy (Subtype.ext h)
  exact ⟨x, y, x.2, y.2, ha1, hb1, hab, Sporadic.Co2Heavy.mul_self_of_isElemAbelian hel x.2,
    Sporadic.Co2Heavy.mul_self_of_isElemAbelian hel y.2, CFSG.Goldschmidt.Sec8.comm hel x.2 y.2,
    fun z hz => Asch1413.a1413SpEndLift_mem_four hel h4 x.2 y.2 hz ha1 hb1 hab⟩

end CFSG.LocalAnalysis.WeakClosure81
