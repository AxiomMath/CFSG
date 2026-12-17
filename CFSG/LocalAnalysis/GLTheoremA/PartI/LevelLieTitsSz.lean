module

public import CFSG.LocalAnalysis.GLTheoremA.PartI.LevelLieTits
import CFSG.RankThree.PartOne.KE.SuzukiFinal
import CFSG.RankThree.PartTwo.Sec4.Census.BridgeSuzuki
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.FactorSRT
import CFSG.HardMathSupport.Dickson.SuzukiReeB.Helpers
import CFSG.Shared.HardMathSupport.Solomon.Coordinator.LieComp.SRTGeneric

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup)
open CFSG.Blueprint (suzukiGroup)
open CFSG.ComponentClassification.OuterAutomorphisms (inner)
open CFSG.SignalizerFunctorTheorem.NearModels.Suzuki (szFieldAut)
open CFSG.HardMathSupport.Dickson.SuzukiReeB (exists_eq_conj_of_mem_range)

section SzRow


theorem kdLieRowSzFive_holds : KDLieRowSzFive := by
  unfold KDLieRowSzFive
  intro hv
  obtain ⟨-, a, ha, K, _, _, hf, hK', ⟨θ⟩⟩ :=
    CFSG.RankThree.PartTwo.Sec4.Census.suzukiModel_of_index 2 hv
  have ha2 : a = 2 := by omega
  subst ha2
  obtain ⟨hfin, hsimp, hncSz⟩ :=
    CFSG.HardMathSupport.Solomon.Coordinator.LieComp.suzukiGroup_simple_nonab (b := 2)
      (by norm_num) hK'
  have : Finite (suzukiGroup 2 K) := hfin
  have : IsSimpleGroup (suzukiGroup 2 K) := hsimp
  have : Finite (TauCeti.CFSGIndex.lie ⟨.suzuki 2, hv⟩).Group :=
    Finite.of_equiv _ θ.symm.toEquiv
  have : IsSimpleGroup (TauCeti.CFSGIndex.lie ⟨.suzuki 2, hv⟩).Group :=
    (MulEquiv.isSimpleGroup_congr θ).mpr hsimp
  have hnc : ∃ a b : (TauCeti.CFSGIndex.lie ⟨.suzuki 2, hv⟩).Group, a * b ≠ b * a := by
    obtain ⟨x, y, hxy⟩ := hncSz
    exact ⟨θ.symm x, θ.symm y, fun h => hxy (by simpa using congrArg θ h)⟩
  have hk : catalogIs (TauCeti.CFSGIndex.lie ⟨.suzuki 2, hv⟩).Group (k2 5) :=
    ⟨TauCeti.CFSGIndex.lie ⟨.suzuki 2, hv⟩, by simp [k2, k2Lie], ⟨MulEquiv.refl _⟩⟩
  refine lieRowTits_downLe_two_of_solvable (p := 5) (by norm_num) hnc hk ?_
  intro β hβ hβ1
  refine CFSG.HardMathSupport.Solomon.Coordinator.LieComp.SRT.isSolvable_fixSubgroup_of_congr
    θ β ?_
  refine lieRowSz_fixSubgroup_solvable hK' ?_ ?_
  · rw [← map_pow, hβ, map_one]
  · intro h
    exact hβ1 ((MulAut.congr θ).map_eq_one_iff.mp h)

end SzRow

end CFSG.LocalAnalysis.GLTheoremA
