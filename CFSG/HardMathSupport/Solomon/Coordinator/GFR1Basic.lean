module

public import CFSG.HardMathSupport.Solomon.Coordinator.GapFinalDefs
public import CFSG.HardMathSupport.Solomon.Coordinator.ON25Layer

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.LocalBalance
open scoped commutatorElement

theorem gfr1_component_ne_bot {G : Type} [Group G] [Finite G] {p : ℕ} {X J : Subgroup G}
    (hJ : GLAPComponent p X J) : J ≠ ⊥ := by
  intro hbot
  obtain ⟨-, -, ⟨-, -, hq⟩, -⟩ := hJ
  obtain ⟨-, hs⟩ := hq
  have : Subsingleton ↥(barX p X J) := by
    rw [barX, hbot, Subgroup.bot_subgroupOf, Subgroup.map_bot]
    infer_instance
  have h2 : Subsingleton (↥(barX p X J) ⧸ Subgroup.center ↥(barX p X J)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [Subsingleton.elim a b]
  obtain ⟨a, b, hab⟩ := hs.toNontrivial.exists_pair_ne
  exact hab (h2.elim a b)

end CFSG.HardMathSupport.Solomon.Coordinator
