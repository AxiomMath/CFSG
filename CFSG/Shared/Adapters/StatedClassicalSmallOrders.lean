module

public import CFSG.Blueprint.Catalog
import CFSG.Adapters.StatedClassicalSmallOrders

namespace CFSG.ComponentClassification.GSThmB.CF23I.Sp4
open CFSG.Blueprint

public theorem card_mul_two_of_lieModel {Y : Type} [Group Y] {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : LieModel Y .PSL 2 p f) : Nat.card Y * 2 = p ^ f * ((p ^ f) ^ 2 - 1) :=
  CFSG.Open.StatedAPI.card_mul_two_of_statedClassicalModel_psl_two_odd hp hp2 (hm.statedClassicalModel (by decide))

end CFSG.ComponentClassification.GSThmB.CF23I.Sp4

namespace CFSG.ComponentClassification.GSThmB.X11

public theorem card_of_lieModel_psl_two_nine {X : Type} [Group X]
    (h : Blueprint.LieModel X .PSL 2 3 2) : Nat.card X = 360 :=
  CFSG.Open.StatedAPI.card_of_statedClassicalModel_psl_two_nine (h.statedClassicalModel (by decide))

end CFSG.ComponentClassification.GSThmB.X11
