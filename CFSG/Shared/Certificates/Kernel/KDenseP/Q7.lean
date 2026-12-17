module

public import CFSG.YGroups.Y443.Native.EdgeNoncommInputs
public import Certificates.Data.TabMSevenQ
import Certificates.Kernel.KDenseP.Q7

namespace CertificateChecks.KernelKDenseP.Q7
open CFSG.KC
open CFSG.KC.KDenseP
open CFSG.KC.KDenseP.Q7
open CertificateChecks.KernelKDenseP.TwoPoint
open CFSG.Monster.AxisCount
open CFSG.YGroups.Y443
open CFSG.YGroups.Y443Native
open CFSG.HardMathSupport.Dickson.I271.TabMSeven
set_option maxRecDepth 100000

open Certificates in
open CFSG.YGroups.Y443 in
open CFSG.YGroups.Y443Native in
open CFSG.HardMathSupport.Dickson.I271.TabMSeven in
public theorem c17487 :
    qAt (aV ()) = true ∧ qAt (bV ()) = true ∧ qAt (wV ()) = true ∧
      EdgeNoncomm.moveCheck qZ (aV ()) = true ∧ EdgeNoncomm.moveCheck qF (aV ()) = true ∧
      EdgeNoncomm.moveCheck qT (wV ()) = true := by
  have s0 := seps (j := 0) (x := 0) (by norm_num) rfl
  have s1 := seps (j := 1) (x := 0) (by norm_num) rfl
  have s2 := seps (j := 2) (x := 2) (by norm_num) rfl
  have e0 : KernelKDense.wit 0 = aV () := rfl
  have e2 : KernelKDense.wit 2 = wV () := rfl
  rw [e0] at s0 s1
  rw [e2] at s2
  refine ⟨qAt_of_ops KernelKDenseP.size_aV, qAt_of_ops KernelKDenseP.size_bV,
    qAt_of_ops KernelKDenseP.size_wV, ?_, ?_, ?_⟩
  · exact moveCheck_of_suffix (w := qZ) (s := [.xi, .tau]) s0.1 s0.2.1 s0.2.2
  · exact moveCheck_of_suffix (w := qF) (s := [.xi, .tau]) s1.1 s1.2.1 s1.2.2
  · exact moveCheck_of_suffixW (w := qT) (s := [.tau]) s2.1 s2.2.1 s2.2.2

end CertificateChecks.KernelKDenseP.Q7
