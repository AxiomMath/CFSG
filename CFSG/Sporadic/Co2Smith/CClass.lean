module

public import CFSG.Sporadic.Co2Smith.CCFacts
public import CFSG.Sporadic.Co2Smith.HPCore

public section

namespace CFSG.Sporadic.Co2Smith

open CFSG.Sporadic.Co2Cert CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix
open scoped Matrix

attribute [local irreducible] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

theorem cE_eq_mul
    (e n : ℕ) : cE e n = ⟨sElt n, S0_le_Cz (sElt_mem_S0 n)⟩ * (qE e : Cz) := rfl

theorem rho_cE
    (e n : ℕ) : cfgCz.rho (cE e n) = ⟨sElt n, sElt_mem_S0 n⟩ := by
  rw [cE_eq_mul, map_mul, rho_S0, cfgCz.rho_E (qE e), mul_one]

theorem cz_classes
    (hc : CCFacts) :
    (∀ y : Cz, y * y = 1 → y = 1 ∨ y = zCz ∨ ∃ i : Fin 9, ∃ h : Cz, h * y * h⁻¹ = cR i) ∧
      ∀ i : Fin 9, (conjSet (cR i)).ncard = Native.ccCls[(i : ℕ)]! :=
  ⟨hc.classes, hc.cls⟩

end CFSG.Sporadic.Co2Smith
