module

public import CFSG.Monster.B.Fischer.InducedOrbitChecks
public meta import CFSG.Monster.B.Fischer.InducedOrbitChecks
public import Certificates.Certificate3036

public section

namespace CFSG.Monster.B.Fischer

open CFSG.Monster.Code CFSG.Monster.B.TwoA.Census

theorem red_coord : ∀ x : Fin 22, red 12 pivK rowK (2 ^ (x : ℕ)) ≠ 0 := by decide +kernel

theorem red_coord_pair : ∀ x y : Fin 22, x ≠ y →
    red 12 pivK rowK (2 ^ (x : ℕ) ^^^ 2 ^ (y : ℕ)) ≠ 0 := by
  decide +kernel

theorem popc_coord : ∀ x : Fin 22, popc 22 (2 ^ (x : ℕ)) = 1 := by decide +kernel

end CFSG.Monster.B.Fischer
