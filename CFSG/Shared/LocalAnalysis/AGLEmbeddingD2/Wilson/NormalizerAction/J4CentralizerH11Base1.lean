module

public import CFSG.Sporadic.Schreier.J4SOdd276Base
import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.NormalizerAction.J4CentralizerH11Base1
import Certificates.Kernel.J4Count.KFacts
import Certificates.Kernel.SporSch.J4S.H11P

namespace CFSG.AGLEmbeddingD2.Wilson.NormalizerAction
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4Schreier
open CFSG.Sporadic.SmallF2.Native
open scoped Matrix

public theorem pow_1024_of_commute
    {k : J} (hk : k ∈ K) (hc : k * a276 = a276 * k) : k ^ 1024 = k := by
  obtain ⟨w, hw, hA⟩ := exists_actsBy_h11X hk hc
  have h1 := actsBy_pow 1024 hA
  rw [CertificateChecks.KernelSporSch.J4H11.facts.2.2.1 w hw] at h1
  exact CertificateChecks.KernelJ4Count.eq_of_actsBy' (K.pow_mem hk 1024) hk h1 hA

end CFSG.AGLEmbeddingD2.Wilson.NormalizerAction

namespace CFSG.AGLEmbeddingD2.Wilson.NormalizerAction
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4Schreier
open CFSG.Sporadic.SmallF2.Native
open scoped Matrix

public theorem eq_one_or_card_lt_of_pow_three
    {k : J} (hk : k ∈ K) (hc : k * a276 = a276 * k) (h3 : k ^ 3 = 1) :
    k = 1 ∨ Nat.card (Subgroup.centralizer {k} ⊓ N : Subgroup J) < 4 := by
  obtain ⟨w, hw, hA⟩ := exists_actsBy_h11X hk hc
  have hXb := bounded_h11X hw
  have h1 := actsBy_pow 3 hA
  rw [h3] at h1
  have hp : powCols (h11X w) 3 = idRows 11 :=
    eq_of_actsBy_bounded h1 actsBy_one (CFSG.Sporadic.J4Schreier.bounded_powCols 3 hXb)
      CertificateChecks.KernelSporSch.J4H11.facts.2.2.2.2.2
  rcases CertificateChecks.KernelSporSch.J4H11.facts.2.2.2.1 w hw hp with hid | hlt
  · left
    rw [hid] at hA
    exact CertificateChecks.KernelJ4Count.eq_one_of_actsBy_id' hk hA
  · right
    rw [card_centralizer_N_of_actsBy hA (bounded_getD hXb)]
    exact hlt

end CFSG.AGLEmbeddingD2.Wilson.NormalizerAction
