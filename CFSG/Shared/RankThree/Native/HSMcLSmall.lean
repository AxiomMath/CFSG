module

public import CFSG.LocalAnalysis.ComponentClassification.PSL3FourEnumSpec
public import CFSG.RankThree.Native.HSMcLSmallData
public import Certificates.Data.HSFiveTables
import CFSG.RankThree.Native.HSMcLSmall
import Certificates.Certificate19830

namespace CFSG.AGLEmbeddingD2
open CFSG.PSL3Four.Native
open CFSG.ComponentClassification.PSL3Four
open CFSG.RankThree.Native
open Certificates.MaxD2Heis

public theorem hs_tab_a :
    TabRep hsTabA hs100A := by
  have h := rep_hs100A
  rw [Certificates.certificate19830.1] at h
  exact ⟨Certificates.certificate19830.2.2.2.1, fun i => h i⟩

end CFSG.AGLEmbeddingD2

namespace CFSG.AGLEmbeddingD2
open CFSG.PSL3Four.Native
open CFSG.ComponentClassification.PSL3Four
open CFSG.RankThree.Native
open Certificates.MaxD2Heis

public theorem hs_tab_b :
    TabRep hsTabB hs100B := by
  have h := rep_hs100B
  rw [Certificates.certificate19830.2.1] at h
  exact ⟨Certificates.certificate19830.2.2.2.2.1, fun i => h i⟩

end CFSG.AGLEmbeddingD2
