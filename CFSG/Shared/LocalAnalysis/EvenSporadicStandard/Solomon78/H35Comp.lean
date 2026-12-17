module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.FStar
public import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.H35Comp
import CFSG.Mathlib.GroupTheory.IsSubnormal

namespace CFSG.EvenSporadicStandard.Induction.Hyp
open Subgroup
open CFSG.EvenSporadicStandard.Solomon78
variable {H : Type} [Group H] {N : Subgroup H}

public theorem _root_.CFSG.EvenSporadicStandard.Induction.FStarSimple.eq_bot_of_isCompIn [Finite H] (hN : FStarSimple N) {T : Subgroup H}
    (hT : IsCompIn N (centralizer (T : Set H))) : T = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hxC : x ∈ centralizer (N : Set H) := mem_centralizer_iff.2 fun m hm =>
    (mem_centralizer_iff.1 (hT.1 hm) x hx).symm
  have hxN : x ∈ N := hN.centralizer_le hxC
  have hz : (⟨x, hxN⟩ : ↥N) ∈ center ↥N := by
    rw [mem_center_iff]
    intro g
    exact Subtype.ext (mem_centralizer_iff.1 hxC g g.2)
  have hc : center ↥N = ⊥ := center_eq_bot_of_simple' hN.isSimpleGroup hN.nonabelian
  rw [hc, Subgroup.mem_bot] at hz
  exact Subgroup.mem_bot.2 (congrArg Subtype.val hz)

end CFSG.EvenSporadicStandard.Induction.Hyp
