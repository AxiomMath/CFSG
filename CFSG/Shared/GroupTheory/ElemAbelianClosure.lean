module

public import CFSG.Open.LocalVocabulary
import CFSG.GroupTheory.ElemAbelianClosure

namespace CFSG.QuasithinUnique.DoubleA3
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_three_sup_of_commute {X Y : Subgroup G} (hX : IsElemAbelian 3 X)
    (hY : IsElemAbelian 3 Y) (hXY : ∀ x ∈ X, ∀ y ∈ Y, x * y = y * x) :
    IsElemAbelian 3 (X ⊔ Y) := CFSG.Open.IsElemAbelian.sup_of_commute hX hY hXY

end CFSG.QuasithinUnique.DoubleA3

namespace CFSG.Quasithin
open CFSG.Open
open scoped Pointwise
variable {p : ℕ} {G : Type*} [Group G]

public theorem zmComm {A : Subgroup G} (hA : IsElemAbelian p A) {a b : G} (ha : a ∈ A) (hb : b ∈ A) :
    a * b = b * a := CFSG.Open.IsElemAbelian.comm hA ha hb

end CFSG.Quasithin
