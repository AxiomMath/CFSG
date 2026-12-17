module

public import CFSG.Sporadic.Schreier.J4SLocal
import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.NormalizerAction.J4CentralizerH11Base
import Certificates.Kernel.J4Count.KFacts
import Certificates.Kernel.SporSch.J4S.H11P

namespace CFSG.AGLEmbeddingD2.Wilson.NormalizerAction
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4Schreier
open CFSG.Sporadic.SmallF2.Native
open scoped Matrix

public theorem four_le_card_centralizer_three
    {h : J} (hh : h ∈ H) (ho : orderOf h = 3) :
    4 ≤ Nat.card (Subgroup.centralizer {h} ⊓ N : Subgroup J) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine le_card_centralizer_of_sylow (Q3_le_K.trans K_le_H) CertificateChecks.KernelJ4Count.card_Q3_sylow'
    conj_mem_N_of_mem_H (fun q hq h1 => ?_) hh ho
  obtain ⟨k, hk, rfl⟩ := CertificateChecks.KernelJ4Count.mem_Q3_iff'.1 hq
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd CertificateChecks.KernelJ4Count.q3Elt_zero' h1
    · exact h
  rw [card_centralizer_N_of_actsBy (q3Elt_spec hk).2 (fun j hj => by
    rw [← KS.SporSch.J4B.get!_eq]; exact (q3_all k hk).2.1 j hj)]
  exact CertificateChecks.KernelSporSch.J4H11.facts.2.2.2.2.1 k hk hk0

end CFSG.AGLEmbeddingD2.Wilson.NormalizerAction
