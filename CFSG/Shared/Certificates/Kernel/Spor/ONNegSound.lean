module

public import Certificates.Kernel.Sporadic.ON.Data
import CFSG.Certificates.Kernel.Spor.ONNegSound
import Certificates.Kernel.Sporadic.ON.Final
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

namespace CertificateChecks.KernelSpor.ON
open CFSG.KS
open CFSG.KS.ON
open CFSG.F3.Native
open CFSG.Sporadic.Fi23.Native
open CFSG.Sporadic.ON.Native
open CFSG.ONSchreier.Native
set_option maxRecDepth 400000

public theorem keys_eq : (vorbit (digitsW CFSG.ONSchreier.Data.rootDigits)).keys =
    Array.ofFn (n := 245520) fun i => wOfK (key ONV.K i.val) := by
  have hla := list_eq ONV.LA ONV.CA (allN_spec listA)
  have hlb := list_eq ONV.LB ONV.CB (allN_spec listB)
  have hA : (CFSG.Sporadic.ON.Native.colsA ()).size = 154 ∧ ONV.LA.length = 154 ∧
      ∀ j < 154, (CFSG.Sporadic.ON.Native.colsA ())[j]! = wOfK (ONV.LA.getD j 0) := by
    unfold CFSG.Sporadic.ON.Native.colsA rowsA
    exact cols_of ONSeedA.eq colsAK hla rfl
  have hB : (CFSG.Sporadic.ON.Native.colsB ()).size = 154 ∧ ONV.LB.length = 154 ∧
      ∀ j < 154, (CFSG.Sporadic.ON.Native.colsB ())[j]! = wOfK (ONV.LB.getD j 0) := by
    unfold CFSG.Sporadic.ON.Native.colsB rowsB
    exact cols_of ONSeedB.eq colsBK hlb rfl
  unfold vorbit
  rw [ONRoot.eq, digitsK_sound rootK]
  exact bfsK_keys (SL := 240) (NS := 1023) (SO := ONV.SO) (SOI := ONV.SOI) (NX := ONV.NX)
    (K := ONV.K) hA hB (canon_of colsAK hla) (canon_of colsBK hlb) rfl (by norm_num)
    (pt_of mvAll fun _ => rfl) (by norm_num) (Nat.eq_of_beq_eq_true nx0) (Nat.eq_of_beq_eq_true nx1)
    ordAll (pt_of sortAll fun _ => rfl)

end CertificateChecks.KernelSpor.ON
