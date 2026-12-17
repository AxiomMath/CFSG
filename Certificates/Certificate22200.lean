module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34FactsParabolicFacts
import Certificates.Kernel.LocalComp.L34Para.Final
import CFSG.Shared.Certificates.Kernel.LocalComp.L34Para.Final

public section

namespace Certificates

open CertificateChecks

end Certificates

end

namespace CFSG.ComponentClassification.GrSLit.L34Facts
open CFSG.PSL3Four
open CFSG.PSL3Four.Native
open CFSG.ComponentClassification.PSL3Four
open scoped Pointwise

public theorem tabRep_rep_inv {k : ℕ} (hk : k < wReps.length) :
    TabRep (invTab 42 (wordTab (wReps.getD k []))) (wordPerm (wReps.getD k []))⁻¹ := by
  have hk' : k < (wordTabs wReps).size := by rw [size_wordTabs]; exact hk
  have hrep := tabRep_wordTabs wReps hk
  rw [← List.getD_eq_getElem _ [] hk] at hrep
  have h := invsOK_spec CertificateChecks.KernelLC.L34Para.facts22200.invs hk' hrep
  have he : ((wordTabs wReps).map (invTab 42))[k]! = invTab 42 (wordTab (wReps.getD k [])) := by
    rw [getElem!_pos _ k (by simpa using hk'), Array.getElem_map,
      ← getElem!_pos (wordTabs wReps) k hk', wordTabs_getElem! wReps hk,
      List.getD_eq_getElem _ [] hk]
  rwa [he] at h

end CFSG.ComponentClassification.GrSLit.L34Facts
