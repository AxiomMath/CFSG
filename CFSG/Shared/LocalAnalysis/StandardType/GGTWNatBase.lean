module

public import CFSG.LocalAnalysis.StandardType.GGTWNatBase
public import Certificates.Data.TwoDepSmallLow

namespace CFSG.StandardType.TWLK
open Certificates.TwoDepSmall
open Certificates.DepASmall
open Certificates.TwoDepSmallLow
open CFSG.StandardType

public lemma kHK_news_mem {p N : ℕ} (pos : GGTWPos) {news : List GGDepANPair}
    {q : GGDepANPair} (hq : q ∈ news) : q ∈ ggTWLOGens p N (ggTWPosNat pos) news :=
  List.mem_append.mpr (Or.inr hq)

end CFSG.StandardType.TWLK

namespace CFSG.StandardType.TWLK
open Certificates.TwoDepSmall
open Certificates.DepASmall
open Certificates.TwoDepSmallLow
open CFSG.StandardType

public lemma kHK_jgens_mem {p N : ℕ} (pos : GGTWPos) {news : List GGDepANPair} {c : ℕ}
    (hc : c < N - 1) (hinj : ggTWNInJ N (ggTWPosNat pos) c = true) :
    (ggTWNH p N c, ggTWNA p N c) ∈ ggTWLOGens p N (ggTWPosNat pos) news :=
  List.mem_append.mpr (Or.inl
    (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr hc, hinj⟩, rfl⟩))

end CFSG.StandardType.TWLK
