module

public import Certificates.Kernel.RootOrbit.Checks
public import Certificates.Kernel.RootOrbit.FoldChecks
public import CFSG.Certificates.Kernel.RootOrbit.Fold

public section

open CFSG.KC.RootOrbit CFSG.KD.RootOrbit CFSG.HardMathSupport.Timmesfeld.LangTorus

namespace CertificateChecks.KernelRootOrbit

/-! The type `D` certificate data is in Bourbaki numbering. Mathlib's `CartanMatrix.D n` is its
reindexing by `Fin.rev`, so its certificates reverse every root and map each simple reflection
`i` of a witness to `n - 1 - i`; the fork leaves `n - 2, n - 1` become `1, 0`. -/

theorem dGraphOK_D5 : dGraphOK (CartanMatrix.D 5) 0 1 40 = true :=
  dGraphOK_of_certs (P := (pD5.map List.reverse)) (W := wD5.map fun w => (w.1, w.2.1, 4 - w.2.2))
    (F := fD5.map fun w =>
      (w.1, w.2.1, if w.1 = 0 then 4 - w.2.2 else if w.2.2 = 0 then 0 else 6 - w.2.2)) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem dGraphOK_D6 : dGraphOK (CartanMatrix.D 6) 0 1 60 = true :=
  dGraphOK_of_certs (P := (pD6.map List.reverse)) (W := wD6.map fun w => (w.1, w.2.1, 5 - w.2.2))
    (F := fD6.map fun w =>
      (w.1, w.2.1, if w.1 = 0 then 5 - w.2.2 else if w.2.2 = 0 then 0 else 7 - w.2.2)) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem dGraphOK_D7 : dGraphOK (CartanMatrix.D 7) 0 1 84 = true :=
  dGraphOK_of_certs (P := (pD7.map List.reverse)) (W := wD7.map fun w => (w.1, w.2.1, 6 - w.2.2))
    (F := fD7.map fun w =>
      (w.1, w.2.1, if w.1 = 0 then 6 - w.2.2 else if w.2.2 = 0 then 0 else 8 - w.2.2)) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem dGraphOK_D8 : dGraphOK (CartanMatrix.D 8) 0 1 112 = true :=
  dGraphOK_of_certs (P := (pD8.map List.reverse)) (W := wD8.map fun w => (w.1, w.2.1, 7 - w.2.2))
    (F := fD8.map fun w =>
      (w.1, w.2.1, if w.1 = 0 then 7 - w.2.2 else if w.2.2 = 0 then 0 else 9 - w.2.2)) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CertificateChecks.KernelRootOrbit
