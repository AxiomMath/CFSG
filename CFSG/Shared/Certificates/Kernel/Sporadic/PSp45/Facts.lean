module

public import CFSG.LocalAnalysis.ComponentClassification.CatFactsSmallPSp43ModelData
import Certificates.Kernel.Sporadic.PSp45.Facts

namespace CertificateChecks.KernelSpor.PSp45
open CFSG
open CFSG.Sporadic
open CFSG.Sporadic.Schreier
open CFSG.Certificates
open CFSG.ComponentClassification.CatFactsSmall.PSp43
set_option maxRecDepth 400000

public theorem c6129P_le_A : QP45.originalSubgroup ≤ QA45.originalSubgroup := by
  have hA : QA45.originalSubgroup = Subgroup.closure {g | g ∈ [tab x45, tab y45, tab f45]} := by
    rw [qa_eq, certificate_originalSubgroup]
  rw [qp_eq, certificate_originalSubgroup, Subgroup.closure_le, hA]
  intro g hg
  have hg' : g ∈ [tab x45, tab y45] := hg
  apply Subgroup.subset_closure
  change g ∈ [tab x45, tab y45, tab f45]
  rcases List.mem_cons.1 hg' with h | h
  · rw [h]
    exact List.mem_cons_self
  · rcases List.mem_cons.1 h with h | h
    · rw [h]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact absurd h List.not_mem_nil

end CertificateChecks.KernelSpor.PSp45
