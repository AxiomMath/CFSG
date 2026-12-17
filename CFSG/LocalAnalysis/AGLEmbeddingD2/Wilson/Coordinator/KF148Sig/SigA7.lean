module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.Coordinator.KF148Sig.Reduction
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.Coordinator.KF148Sig.A7
public import CFSG.Quasithin.H13.NQCatT3A7
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.AGLEmbeddingD2.Wilson.Coordinator.KF148Sig

open Equiv Subgroup CFSG.RankThree.LocalRank

theorem kf148SigA7 :
    CFSG.RankThree.PartTwo.Sec14.KF148SigA7 := by
  intro Γ _ _ A L K e h hker ⟨ψ⟩
  have : IsSimpleGroup (alternatingGroup (Fin 7)) := alternatingGroup.isSimpleGroup (by simp)
  obtain ⟨K', hK', ⟨φ⟩⟩ := exists_of_inspect (GorensteinWalter.Helpers.center_eq_bot_of_noncommutative alt7_nonab)
    GorensteinWalter.gw_lemma_3_2_ix_a7_no_outer_automorphisms_odd_order A7.inspectSig148_alt7
    (fun K' hK' => hK' ▸ aschbacherSolvableCore_top_eq_bot alt7_nonab) h hker ψ
  subst hK'
  exact ⟨φ.trans Subgroup.topEquiv⟩

end CFSG.AGLEmbeddingD2.Wilson.Coordinator.KF148Sig
