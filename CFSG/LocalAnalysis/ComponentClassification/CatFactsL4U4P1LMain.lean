module

public import CFSG.LocalAnalysis.EvenSmallLie.SympSix.Child3SelL39Out
public import Certificates.Certificate22242
public import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4P1LBridge
public import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4P1Transport
import Certificates.Kernel.P1L43.Model
import CFSG.Shared.LocalAnalysis.ComponentInitial.LinearCoverModel_2

public section

namespace CFSG.ComponentClassification.HarrisLit.P1.L43

open Matrix Subgroup CFSG.LocalAnalysis.ComponentInitial.LinearFlag CFSG.Sporadic.SmallOddCore
  CFSG.Sporadic.Th.Native

theorem p1ModelFacts_of_lieModel_psl {S : Type} [Group S]
    (h : Blueprint.LieModel S .PSL 4 3 1) : P1ModelFacts S := by
  obtain ⟨K, hK, hfin, hcard, ⟨e⟩⟩ :=
    CFSG.LocalAnalysis.ComponentInitial.LinearCover.exists_mulEquiv_projectiveSL_of_lieModel h
  have : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card, hcard, pow_one]
  exact P1ModelFacts.of_mulEquiv (e.trans
    (CFSG.EvenSmallLie.Child3.SelL39.projectiveSLCongr
      (ZMod.ringEquivOfPrime K Nat.prime_three hc).symm)) CertificateChecks.KernelP1L43.l43_p1ModelFacts

end CFSG.ComponentClassification.HarrisLit.P1.L43
