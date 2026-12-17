module

public import CFSG.Quasithin.Background.A3Structure312Transport
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.Quasithin.Vol2.Ch3Sec3Lem3312C

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.QuasithinUnique
open scoped Pointwise

namespace L3312

theorem oddNorm_of_isHat {Q X : Type} [Group Q] [Group X] (hQ : IsHat Q X)
    (hX : ∀ (W : Type) [Group W] [Finite W], Nonempty (W ≃* X) → AutSylowSelfNorm W)
    [Finite Q] (B : Subgroup Q) : OddNorm Q B := by
  obtain ⟨hq, -, ⟨e⟩⟩ := hQ
  exact AutSylowSelfNorm.oddNorm (autSylowSelfNorm_of_quotCenter hq.1 (hX _ ⟨e⟩)) B

variable {X : Type} [Group X]

theorem oddNorm_lie2 (hLie : FactLie2Norm3312) [Finite X] {B L : Subgroup X}
    (hc : A312C2 B L) : OddNorm ↥L (B.subgroupOf L) := by
  obtain ⟨-, hL, P, hP, rfl⟩ := hc
  rw [← perfectCore_subgroupOf hP.1.1]
  intro A S hA hS hSB d hd hodd
  exact hLie _ hL A S _ hA hS (isMaxParabolic2_subgroupOf hP) hSB d hd hodd

end L3312

end CFSG.Quasithin.H13
