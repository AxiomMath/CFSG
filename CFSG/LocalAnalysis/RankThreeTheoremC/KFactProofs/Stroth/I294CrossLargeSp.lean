module

public import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.I294CrossLargeTransfer
public import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.I294CrossLargeModelDefs
import CFSG.LocalAnalysis.RankThreeTheoremC.KFacts.WeakClosureHeis.CrossPSL
import CFSG.GroupTheory.WeirSylow.Symplectic

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.Bal3

open CFSG.Open CFSG.GroupTheory.WeirSylow CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis

theorem i294LargeModelPSp_holds : I294LargeModelPSp := by
  intro r hr h5 F _ _ hrF n hn hS
  have : Fact r.Prime := ⟨hr⟩
  have : Fintype F := Fintype.ofFinite F
  have hrF' : ¬ r ∣ Fintype.card F := by rwa [← Nat.card_eq_fintype_card]
  have hodd : Odd r := hr.odd_of_ne_two (by omega)
  have hSp : I294Large.CommOrRank r (StatedSp n F) :=
    I294Large.CommOrRank.of_sylow_sigmaModel hr (PSLCross.one_le_padicValNat_card hr hrF')
      (fun P => sylow_Sp hodd F hrF' n P)
  have hPSp : I294Large.CommOrRank r (StatedProj (StatedSp n F)) :=
    I294Large.CommOrRank.of_surjective_coprime_ker hr (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _) (WeakClosureHeis.not_dvd_card_ker_statedSp hr h5 hn) hSp
  obtain ⟨S, hS'⟩ := hS
  rcases hPSp with hc | hrk
  · exact (hS' (hc S)).elim
  · omega

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.Bal3
