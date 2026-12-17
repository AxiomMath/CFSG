module

public import CFSG.Sporadic.Schreier.Co3Outer
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public meta import CFSG.Sporadic.Schreier.Co3Outer
public meta import Mathlib.Data.Matrix.Block
public import CFSG.Sporadic.Schreier.Co3Sp6CheckInputs
import Certificates.Kernel.Sporadic.Co3.Sp6Facts

public section

namespace CFSG.Sporadic.Schreier.Co3

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Sporadic.Schreier.Co3.Native Matrix

@[expose] def co3J6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2) := fromBlocks 0 1 (-1) 0

@[expose] def co3TransvMat (v : Co3V6) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2) :=
  1 + vecMulVec v (co3J6 *ᵥ v)

theorem co3Sp36_check :
    rawChainOK 36 (co3Sp36Arrs.extract 0 co3Sp36GenCount) co3Sp36Arrs co3Sp36BaseArr
      (wordsArr co3Sp36GenCount co3Sp36StrongCount co3Sp36Derivations) 4 = true ∧
    rawOrbitSizes 36 co3Sp36Arrs co3Sp36BaseArr = [36, 35, 18, 8, 4, 2] ∧
    ((rawLevels 36 co3Sp36Arrs co3Sp36BaseArr)[0]!).pts.size = 36 ∧
    (∀ c < 36, 1 ≤ c → ∃ j < 63, (co3Sp36Arrs[j]!)[0]! = 0 ∧ (co3Sp36Arrs[j]!)[c]! ≠ c) :=
  CertificateChecks.KernelSpor.Co3Sp6.facts.2.2.2

end CFSG.Sporadic.Schreier.Co3
