module

public import Certificates.Certificate1037102
public import Certificates.Data.W4RowFi22
public import CFSG.Sporadic.FischerOddCore.Fi22Ext
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
import Certificates.Kernel.Sporadic.Fi22.C3039

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.W4Row

open CFSG.QuasithinUnique.Setup.X1 CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
  CFSG.Sporadic.RuSchreier CFSG.Monster.B.Fischer CFSG.Sporadic.FischerOddCore CFSG.Certificates
  CFSG.HardMathSupport.Meierfrankenfeld.FFToolkit

theorem regIn_fi22P : RegIn 3510 fi22P [fi22A0P, fi22A1P] := by
  have gen : ∀ k < 2, ∃ g ∈ fi22P,
      PRep 3510 (fi22ChainGen k, invCand 3510 (fi22ChainGen k)) g := by
    intro k hk
    have hmem : fi22Chain.original.get ⟨k, hk⟩ ∈ fi22P :=
      Subgroup.subset_closure (schreier_vector_get_mem_toList fi22Chain.original ⟨k, hk⟩)
    rw [fi22Chain_original_get] at hmem
    refine ⟨fi22GenPerm k, hmem, ?_, ?_⟩
    · dsimp only
      exact rep_fi22Gen hk
    · dsimp only
      exact rep_inv_of_isInvA (rep_fi22Gen hk) (CertificateChecks.KernelSpor.Fi22C3039.facts3039.2.1 k hk)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact gen 0 (by norm_num)
  · exact gen 1 (by norm_num)

theorem pRep_fi22RepP {k : ℕ}
    (hk : k < 6) : PRep 3510 (fi22RepP k) (fi22ExtRep k) :=
  PRep.of_sq (rep_fi22ExtRep hk) (Certificates.certificate1037102.1 k hk)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.W4Row
