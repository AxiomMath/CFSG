module

public meta import Lean

open Lean

public section

namespace CFSG.KC

meta def addThmDecl (v : TheoremVal) : CoreM Unit := do
  let v := if (← getOptions).getBool `debug.proofAsSorry && (← getEnv).contains ``sorryAx then
    { v with value := mkApp2 (mkConst ``sorryAx [_root_.Lean.Level.zero]) v.type (mkConst ``Bool.false) } else v
  addDecl <| .thmDecl v

end CFSG.KC

end

namespace CertificateChecks.KernelSpor.ONVec

public theorem _root_.CertificateChecks.KernelSporSch.RuCt.toArray_getD {L : List Nat} {t : Nat} (ht : t < L.length) : L.toArray[t]! = L.getD t 0 := by
  rw [getElem!_pos _ t (by rw [List.size_toArray]; exact ht), List.getElem_toArray,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  rfl

end CertificateChecks.KernelSpor.ONVec

namespace CertificateChecks.KernelSuzOut.T2G

public theorem toArray_get (l : List (List Int)) (i : Nat) : l.toArray[i]! = l.getD i [] := by
  rw [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl

end CertificateChecks.KernelSuzOut.T2G

namespace CertificateChecks.KernelSporSch.McL2285K

public theorem _root_.CertificateChecks.KernelSporSch.McLSylK.tot2246 {N : Nat} (h : 22275 * N * 11 = 898128000 * 22) : N = 80640 := by
  omega

end CertificateChecks.KernelSporSch.McL2285K
