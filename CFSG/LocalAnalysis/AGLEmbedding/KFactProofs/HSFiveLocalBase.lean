
module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.TorusLocal
public import Certificates.Certificate19830
public import Certificates.Data.HSFiveLocalR
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.RankThree.Native.HSMcLAut
import CFSG.Shared.RankThree.Native.HSMcLSmall

@[expose] public section

namespace CFSG.AGLEmbeddingD2

open CFSG.PSL3Four.Native CFSG.ComponentClassification.PSL3Four CFSG.AGLEmbedding.MaxD2
open CFSG.RankThree.Native Certificates.MaxD2Heis
open CFSG.ComponentClassification.OuterAutomorphisms

theorem hs_tab_u :
    TabRep hsTabU hs100U := by
  have h := rep_hs100U
  rw [Certificates.certificate19830.2.2.1] at h
  exact ⟨Certificates.certificate19830.2.2.2.2.2, fun i => h i⟩

theorem hsS_three {a b c : Tab} {A B C : Equiv.Perm (Fin 100)} (ha : TabRep a A)
    (hb : TabRep b B) (hc : TabRep c C) :
    ∀ j, TabRep ((#[a, b, c] : Array Tab).getD j (idTab 100)) ([A, B, C].getD j 1) :=
  rep_getD_of_forall (L := [a, b, c]) (P := [A, B, C]) rfl (by
    intro i hi
    have hi' : i < 3 := hi
    interval_cases i
    · exact ha
    · exact hb
    · exact hc)

theorem hsFiveDataP_hS :
    ∀ j, TabRep (hsFiveDataP.gT.getD j (idTab 100)) ([hs100A, hs100B].getD j 1) :=
  hsS_two hs_tab_a hs_tab_b

theorem hsFiveDataR_hS :
    ∀ j, TabRep (hsFiveDataR.gT.getD j (idTab 100)) ([hs100A, hs100B, hs100U].getD j 1) :=
  hsS_three hs_tab_a hs_tab_b hs_tab_u

theorem hsP_closure_eq :
    Subgroup.closure {g | g ∈ [hs100A, hs100B]} = hs100P := by
  unfold hs100P
  congr 1
  ext g
  simp

theorem hsR_closure_eq :
    Subgroup.closure {g | g ∈ [hs100A, hs100B, hs100U]} = hs100R := by
  unfold hs100R
  congr 1
  ext g
  simp

theorem orderOf_three_zmod_five_hs : orderOf ((3 : ℕ) : ZMod 5) = 5 - 1 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

end CFSG.AGLEmbeddingD2
