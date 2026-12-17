module

public import CFSG.Monster.AxisCount.HSIdentSmall
public import Certificates.Certificate16018
import Certificates.Kernel.KDenseP.Axis.C6010
import Certificates.Kernel.KDenseP.Axis.C6011
import Certificates.Kernel.KDenseP.Axis.C6012
import Certificates.Kernel.KDenseP.Axis.C6013
import Certificates.Kernel.KDenseP.Axis.C6014
import Certificates.Kernel.KDenseP.Axis.C6015
import Certificates.Kernel.KDenseP.Axis.C6016
import Certificates.Kernel.KDenseP.Axis.C6017

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Monster.AxisCount.HS

open CFSG.Monster CFSG.Monster.Griess CFSG.Monster.B.Short

theorem recShards_ok :
    ∀ s ∈ recShards, ∀ r, s.2.1 ≤ r → r < s.2.2 → ∀ ε, RecSpec s.1 r ε := by
  intro s hs
  simp only [recShards, List.mem_append] at hs
  rcases hs with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · exact CertificateChecks.KernelKDenseP.Axis.c6010 s h
  · exact CertificateChecks.KernelKDenseP.Axis.c6011 s h
  · exact CertificateChecks.KernelKDenseP.Axis.c6012 s h
  · exact CertificateChecks.KernelKDenseP.Axis.c6013 s h
  · exact CertificateChecks.KernelKDenseP.Axis.c6014 s h
  · exact CertificateChecks.KernelKDenseP.Axis.c6015 s h
  · exact CertificateChecks.KernelKDenseP.Axis.c6016 s h
  · exact CertificateChecks.KernelKDenseP.Axis.c6017 s h

theorem hs_rec
    (i : Fin 12) (r : Nat) (hr : r < Cert.nW i) (ε : Bool) : RecSpec i r ε := by
  obtain ⟨s, hs, rfl, h1, h2⟩ := Certificates.certificate16018 i r hr
  exact recShards_ok s hs r h1 h2 ε

theorem hs_trans
    (i : Fin 12) (r : Nat) (hr : r < Cert.nW i) (ε : Bool) :
    wordLin (xW i r ε) (vv i) = vv (Cert.tFin i r ε) := (hs_rec i r hr ε).1

theorem hs_e1L
    (i : Fin 12) (r : Nat) (hr : r < Cert.nW i) (ε : Bool) :
    bbL i r ε < 10 ∧ wordLin (xW i r ε) (wordLin (Cert.gammaW i) aStarMinus) =
      wordLin (hppL i r ε ++ Cert.gammaW (Cert.tFin i r ε))
        (wordLin (babyW (bbL i r ε)) aStarMinus) := (hs_rec i r hr ε).2.1

theorem hs_e2L
    (i : Fin 12) (r : Nat) (hr : r < Cert.nW i) (ε : Bool) :
    wordLin (hppL i r ε) aStar = aStar := (hs_rec i r hr ε).2.2

end CFSG.Monster.AxisCount.HS
