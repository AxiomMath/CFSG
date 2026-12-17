module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.CoreE1PermSound
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.CoreD2Tits
import CFSG.GroupTheory.GL52.SylowTools
import Certificates.Kernel.CoreD2K.Tits.Glue
import Certificates.Kernel.LocalComp.TitsE1.Glue
public import Certificates.Data.CoreE1Tits
import CFSG.Shared.Mathlib.GroupTheory.Sylow_2

public section

namespace CFSG.AGLEmbeddingD2

open CFSG.Sporadic.Schreier.Tits Certificates.CoreE1Perm
open CFSG.ComponentClassification.PSL3Four (TabRep)

theorem tits_e1_tab_a : TabRep (titsE1Data ()).aT (titsDGen 0) := by
  have h : (titsE1Data ()).aT = Certificates.CoreD2Perm.titsData.aT := rfl
  rw [h]
  exact tits_core_tab_a

theorem tits_e1_tab_b : TabRep (titsE1Data ()).bT (titsDGen 1) := by
  have h : (titsE1Data ()).bT = Certificates.CoreD2Perm.titsData.bT := rfl
  rw [h]
  exact tits_core_tab_b

theorem coreE1Datum_titsD :
    CFSG.AGLEmbedding.CoreE1.Datum ↥titsD :=
  CFSG.AGLEmbedding.CoreE1.datum_of_check (D := titsE1Data ()) (a := titsDGen 0) (b := titsDGen 1)
    CertificateChecks.KernelCoreD2K.Tits.titsD_eq_pair rfl tits_e1_tab_a tits_e1_tab_b
    (fun P => by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact sylow_card_of (n := 3) (m := 665600)
        (by rw [card_titsD]; norm_num) (by norm_num) P)
    CertificateChecks.KernelLC.TitsE1.tits_e1

end CFSG.AGLEmbeddingD2
