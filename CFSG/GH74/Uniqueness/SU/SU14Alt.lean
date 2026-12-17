module

public import CFSG.GH74.Uniqueness.SU.KInputs
public import CFSG.GH74.Uniqueness.SU.SU8Stmts
public import CFSG.LocalAnalysis.ComponentInitial.LocalComponents
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.GH74.Uniqueness.SU.SU14

open Subgroup

theorem isTwoAlt_of_pPrimeCore_eq_bot {G : Type} [Group G] (C : Subgroup G)
    (hC : pPrimeCore 2 ↥C = ⊥) {n : ℕ} (h : K.IsTwoAlt (SU8.Hbar C) n) : K.IsTwoAlt ↥C n :=
  SU10.isTwoAlt_of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq hC).trans QuotientGroup.quotientBot) h

end CFSG.GH74.Uniqueness.SU.SU14
