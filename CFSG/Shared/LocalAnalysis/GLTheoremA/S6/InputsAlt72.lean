module

public import CFSG.HardMathSupport.Timmesfeld.ComponentBalance.I_11_3_Defs
public import CFSG.LocalAnalysis.GLTheoremA.S6.InputsAlt72
import CFSG.Adapters.LinearCatalog
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

namespace CFSG.LocalAnalysis.GLTheoremA.D4XN
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.HardMathSupport.Timmesfeld.ComponentBalance

public theorem weakExc_of_isL2TwoPowOdd {Y : Type} [Group Y] (h : IsL2TwoPowOdd Y) :
    catalogIs Y weakExcIndex := by
  obtain ⟨n, hn, hn1, ⟨e⟩⟩ := h
  have hpos : 0 < n := by omega
  have hv := valid_A_one_two_pow n hn hn1 hpos
  refine ⟨TauCeti.CFSGIndex.lie ⟨.A 1 ⟨2, n, Nat.prime_two, hpos⟩, hv⟩, ?_,
    ⟨e.trans (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 ⟨2, n, Nat.prime_two, hpos⟩
      hv).symm⟩⟩
  exact Or.inr ⟨rfl, hn, hn1⟩

end CFSG.LocalAnalysis.GLTheoremA.D4XN
