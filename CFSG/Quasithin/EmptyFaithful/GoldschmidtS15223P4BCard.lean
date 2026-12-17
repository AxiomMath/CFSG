module

import CFSG.GroupTheory.PCore.OpenTransport
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.QuasithinUnique.GammaFamiliesBasic
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.Quasithin.Vol2.Ch1Sec3Basic
public import CFSG.Sporadic.Schreier.J4SSylowBase
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits

namespace S15223P4

namespace B

variable {G : Type} [Group G] [Finite G]

theorem card_sylow_eq {A X : Subgroup G} (hA : IsSylowTwoOf A X) {q k m : ℕ}
    (hq : ∃ b : ℕ, q = 2 ^ b) (hm : ¬ 2 ∣ m) (hX : Nat.card X = q * (2 ^ k * m)) :
    Nat.card A = q * 2 ^ k := by
  obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := 2)).mp hA.isPGroup
  obtain ⟨b, rfl⟩ := hq
  have h1 := Subgroup.relIndex_mul_card A X
  rw [inf_eq_left.2 hA.le] at h1
  have hodd : ¬ 2 ∣ A.relIndex X := hA.2.2
  have h2 : 2 ^ a * A.relIndex X = 2 ^ (b + k) * m := by
    rw [← ha, mul_comm, h1, hX, pow_add]
    ring
  have := pow_two_eq_of_odd hodd hm h2
  rw [ha, this, pow_add]

omit [Finite G] in
theorem card_eq_pCoreOf_mul_quot (X : Subgroup G) :
    Nat.card X = Nat.card (pCoreOf 2 X) * Nat.card (↥X ⧸ CFSG.pCore 2 ↥X) := by
  rw [← relIndex_pCoreOf_eq_card_quot]
  exact card_eq_card_pCoreOf_mul_relIndex X

end B

end S15223P4

end CFSG.Quasithin
