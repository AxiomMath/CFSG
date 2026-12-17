module

public import CFSG.Quasithin.Background.A3StructureDefs
import CFSG.Sporadic.J4
import CFSG.Sporadic.Mathieu.M22

namespace CFSG.SectionRank.QTK.Insp443
open CFSG.Quasithin
open CFSG.Blueprint
open scoped IsMulCommutative

public theorem not_isSporadic_J4_of_M22 :
    ¬ IsSporadic .J4 (NativeSporadic.Carrier .M22) := by
  intro hJ
  obtain ⟨e⟩ := hJ
  have h1 : Nat.card (NativeSporadic.Carrier .M22) = Nat.card NativeSporadic.J4 :=
    Nat.card_congr e.toEquiv
  rw [CFSG.Sporadic.J4.card_J4] at h1
  have h2 : Nat.card (NativeSporadic.Carrier .M22) = 443520 := by
    change Nat.card ↥NativeSporadic.M22 = 443520
    exact CFSG.Sporadic.Mathieu.card_M22
  rw [h2] at h1
  norm_num at h1

end CFSG.SectionRank.QTK.Insp443

namespace CFSG.Quasithin.H13.Ch4.NoJ4

public theorem isSimpleGroup_of_isSporadic {X : Type} [Group X]
    (hX : IsSporadic .J4 X) : IsSimpleGroup X := by
  obtain ⟨e⟩ := hX
  have : IsSimpleGroup (CFSG.Blueprint.NativeSporadic.Carrier .J4) :=
    CFSG.Sporadic.J4.isSimpleGroup_J4
  exact MulEquiv.isSimpleGroup e

end CFSG.Quasithin.H13.Ch4.NoJ4
