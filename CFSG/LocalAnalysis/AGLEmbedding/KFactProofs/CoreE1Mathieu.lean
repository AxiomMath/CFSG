module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.CoreE1PermSound
import CFSG.Sporadic.Mathieu.M12
import CFSG.GroupTheory.GL52.SylowTools
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.CoreD2MathieuBase
import Certificates.Kernel.LocalComp.M12E1.Glue
public import Certificates.Data.CoreE1Mathieu
import CFSG.Shared.Mathlib.GroupTheory.Sylow_2

public section

namespace CFSG.AGLEmbedding

open CFSG.Blueprint Certificates.CoreE1Perm
open CFSG.ComponentClassification.PSL3Four (TabRep)

theorem m12_e1_tab_a : TabRep m12E1Data.aT m12CoreA := ⟨rfl, by decide⟩

theorem m12_e1_tab_b : TabRep m12E1Data.bT m12CoreB := ⟨rfl, by decide⟩

theorem coreE1Datum_M12 :
    CoreE1.Datum ↥NativeSporadic.M12 :=
  CoreE1.datum_of_check (a := m12CoreA) (b := m12CoreB) rfl rfl m12_e1_tab_a m12_e1_tab_b
    (fun P => by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact sylow_card_of (n := 3) (m := 3520)
        (by rw [CFSG.Sporadic.Mathieu.card_M12]; norm_num) (by norm_num) P)
    CertificateChecks.KernelLC.M12E1.m12_e1

end CFSG.AGLEmbedding
