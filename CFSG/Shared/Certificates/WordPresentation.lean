module

public import CFSG.Certificates.WordPresentation
public import CFSG.Sporadic.Schreier.TitsBasic

namespace CertificateChecks.KernelCosetJ.SuzTab
open CFSG.Certificates
open CFSG.Sporadic.Schreier.Tits
open CFSG.Monster.B.Co2 (Rep eqA_iff rep_idA getElem!_ofFn_nat allLt_iff toLetters)
set_option maxRecDepth 400000

public theorem wordIn_eq {G : Type*} [Group G] (k : ℕ) (gs : ℕ → G) (w : List ℤ) :
    wordIn k gs w = signedProd (fun h : Fin k => gs h) (toLetters k w) := by
  rw [wordIn, Quiver.SchreierGraph.evalWord, lift_mk_eq_signedProd]

end CertificateChecks.KernelCosetJ.SuzTab
