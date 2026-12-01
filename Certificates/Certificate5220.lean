module

public import CFSG.Sporadic.Ly.Setup
import CFSG.Sporadic.Ly.ThreeBSpec

public section

namespace Certificates

open CFSG.Sporadic.Ly in
theorem certificate5220 : ∃ (hseed : LySeed), ∃ y : J hseed, orderOf y = 3 ∧
    Nat.card ↥(Subgroup.centralizer ({y} : Set (J hseed))) ≤ 174960 :=
  ⟨inferInstance, CFSG.Sporadic.Ly.exists_threeB_element⟩

end Certificates
