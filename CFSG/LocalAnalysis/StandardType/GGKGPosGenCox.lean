module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveKGPosBridge
public import CFSG.LocalAnalysis.StandardType.GGSecFivePresTags

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Assembly.LowTwoRank CFSG.Blueprint CFSG.LieType.Universal
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.WeakCT

section GenCox

theorem ggSecFiveGenCoxInput_of_kgPos (hKG : GGSecFiveKGPosInput) : GGSecFiveGenCoxInput := by
  intro G _ _ p B Bs x L D J 𝒦 hcfg hL ι M e hpres h3 X hX hXs
  obtain ⟨t, n, f, ψ, hadm, h3t, hker, hrange, ht, hdvd, hpos⟩ :=
    hKG G p B Bs x L D J 𝒦 hcfg hL ι M e hpres h3 X hX hXs
  unfold GGTableBPos at hpos
  obtain ⟨ε, hεrefl, hεlevi, _⟩ := hpos
  have hdiv : (ggU t n f).D.divisible = ∅ := ggU_divisible_eq_empty ht
  have hgen : ggSub (ggU t n f).D (ggU t n f).D.roots = ⊤ :=
    (ggTagFacts_of_admissible hadm h3t).2.2.1
  refine le_antisymm ?_ ?_
  ·
    conv_lhs => rw [← hrange]
    rw [MonoidHom.range_eq_map, ← hgen, ggSub]
    simp only [Subgroup.map_iSup]
    refine iSup₂_le fun γ hγ => ?_
    obtain ⟨w, i, rfl⟩ := exists_weylAction_of_mem_roots (ggU t n f).D hdiv hγ
    have hlevi := hεlevi w i
    simp only [ggRootLevi] at hlevi
    refine le_trans (Subgroup.map_mono (le_sup_left : (ggU t n f).D.rootGroup
      (weylAction (ggU t n f).D.isFiniteType w (Pi.single i 1)) ≤
      (ggU t n f).D.rootGroup (weylAction (ggU t n f).D.isFiniteType w (Pi.single i 1)) ⊔
      (ggU t n f).D.rootGroup (-(weylAction (ggU t n f).D.isFiniteType w (Pi.single i 1))))) ?_
    rw [← hlevi]
    refine le_iSup₂ (f := fun r (_ : r ∈ {r : MulAut ↥Bs |
        r ∈ ggAutomizer X Bs ∧ r ∈ ggCoxRefl M e}) => ggRankOneIn X Bs r) _ ⟨?_, ?_⟩
    · exact (ε (w * (coxeterMatrix (ggU t n f).D.isFiniteType).simple i * w⁻¹)).2
    · refine ggCoxRefl_of_cfg hcfg (ggAutomizerJoin_le_top L Bs 𝒦) hpres h3
        (ggAutomizer_le_ggAutomizerJoin hX
          (ε (w * (coxeterMatrix (ggU t n f).D.isFiniteType).simple i * w⁻¹)).2) ?_
      have hconj : ((ε (w * (coxeterMatrix (ggU t n f).D.isFiniteType).simple i * w⁻¹) :
            ↥(ggAutomizer X Bs)) : MulAut ↥Bs) =
          ((ε w : ↥(ggAutomizer X Bs)) : MulAut ↥Bs) *
            ((ε ((coxeterMatrix (ggU t n f).D.isFiniteType).simple i) :
              ↥(ggAutomizer X Bs)) : MulAut ↥Bs) *
            ((ε w : ↥(ggAutomizer X Bs)) : MulAut ↥Bs)⁻¹ := by
        simp [map_mul, map_inv]
      rw [hconj]
      exact (hεrefl i).conj ((ε w : ↥(ggAutomizer X Bs)) : MulAut ↥Bs)
  ·
    refine iSup₂_le fun r _ => (ggOTwoPrime_le _).trans inf_le_left

end GenCox

end CFSG.StandardType
