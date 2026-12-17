module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setting
import CFSG.LocalAnalysis.QuasithinUnique.GammaFamilies

namespace CFSG.QuasithinUnique.A3Dich
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {M : Subgroup G} {H : Subgroup G} {S : Subgroup G} {L : Subgroup G}

public theorem _root_.CFSG.QuasithinUnique.ConstrainedSetting.isSylowTwoOf_normalizer (hcs : ConstrainedSetting G T M H S L) {S₀ : Subgroup G}
    (hS₀ : S₀ ≠ ⊥) (hS₀S : S₀ ≤ S) (hHN : H ≤ normalizer (S₀ : Set G)) :
    IsSylowTwoOf S (normalizer (S₀ : Set G)) := by
  have hS₀2 : IsPGroup 2 S₀ := hcs.sylow.isPGroup.to_le hS₀S
  have hΓ : IsGamma M (normalizer (S₀ : Set G)) := by
    refine ⟨fun hbot => hS₀ ?_, ?_⟩
    · have : S₀ ≤ pCoreOf 2 (normalizer (S₀ : Set G)) :=
        GroupTheory.le_pCoreOf_of_le_normalizer' Subgroup.le_normalizer le_rfl hS₀2
      rw [hbot] at this
      exact le_bot_iff.mp this
    · obtain ⟨-, U, HU, hp, hle⟩ := hcs.gamma0.isGamma
      exact ⟨U, HU, hp, hle.trans hHN⟩
  exact (hcs.gamma0.overgroup_of_le hcs.setting hcs.sylow_inf hΓ hHN).2.1

end CFSG.QuasithinUnique.A3Dich
