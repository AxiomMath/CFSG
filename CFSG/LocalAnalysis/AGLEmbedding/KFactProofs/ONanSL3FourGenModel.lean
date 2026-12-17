module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanSL3FourGenSylow
public import CFSG.LocalAnalysis.ComponentClassification.PSL3FourInvolutions
import Certificates.Kernel.LocalComp.L34Fix.Final

public section

namespace CFSG.AGLEmbedding.KFactProofs.CoverThree.SL3FourGen

open CFSG.PSL3Four.Native CFSG.ComponentClassification.PSL3Four

theorem perm_gen
    {F : Subgroup (Equiv.Perm (Fin 42))} (hFR : F ≤ R) (hF : CFSG.Open.IsElemAbelian 3 F)
    (hFcard : Nat.card F = 9) :
    F ≤ S ∨ Subgroup.closure {s | s ∈ S ∧ ∃ r ∈ F, r ≠ 1 ∧ r * s * r⁻¹ = s} = S := by
  obtain ⟨H₀, M, hH₀R, hH₀, hM, hpair, hM0, hgen⟩ := CertificateChecks.KernelLC.L34Fix.facts9695
  exact model_gen R S H₀ M (fun g hg s hs => conj_mem_S hg hs) card_R hH₀R hH₀ hM hpair hM0 hgen
    hFR hF hFcard

end CFSG.AGLEmbedding.KFactProofs.CoverThree.SL3FourGen
