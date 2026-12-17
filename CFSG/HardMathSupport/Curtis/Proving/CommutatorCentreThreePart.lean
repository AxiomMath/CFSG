module

public import CFSG.LocalAnalysis.AGLEmbedding.WeakBlockDefs
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.HardMathSupport.Curtis.Proving

open CFSG.AGLEmbedding

theorem isPGroup_three_barM {G : Type} [Group G] {M Q : Subgroup G} (hQ : IsPGroup 3 Q) :
    IsPGroup 3 ↥(barM M Q) := by
  have hQM' : IsPGroup 3 (Q.subgroupOf M) := by
    intro x
    obtain ⟨n, hn⟩ := hQ ⟨x.1, (Subgroup.mem_subgroupOf).1 x.2⟩
    refine ⟨n, ?_⟩
    ext
    have := congrArg Subtype.val hn
    simpa using this
  exact hQM'.map (QuotientGroup.mk' (CFSG.pCore 2 ↥M))

theorem commutator_inf_centre_eq_bot_of_coprime {G : Type} [Group G] [Finite G]
    {M L Q : Subgroup G} (hQ : IsPGroup 3 Q)
    (hcop : Nat.Coprime 3 (Nat.card ↥(barM M L ⊓
      Subgroup.centralizer (barM M L : Set (↥M ⧸ CFSG.pCore 2 ↥M))))) :
    ⁅barM M Q, barM M Q⁆ ⊓
      (barM M L ⊓ Subgroup.centralizer (barM M L : Set (↥M ⧸ CFSG.pCore 2 ↥M))) = ⊥ := by
  have hA : IsPGroup 3 ↥⁅barM M Q, barM M Q⁆ :=
    (isPGroup_three_barM (M := M) hQ).to_le (sd_commutator_self_le (barM M Q))
  exact inf_eq_bot_of_pGroup_coprime hA hcop

end CFSG.HardMathSupport.Curtis.Proving

end
