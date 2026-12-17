module

public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis
open CFSG.Open
open scoped commutatorElement

public theorem isElemAbelian_map_iff_of_injective {p : ℕ} {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (E : Subgroup G) :
    IsElemAbelian p (E.map f) ↔ IsElemAbelian p E := by
  unfold IsElemAbelian
  rw [isMulCommutative_map_iff_of_injective f hf E]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h x hx
    apply hf
    rw [map_pow, map_one]
    exact h _ (Subgroup.mem_map_of_mem f hx)
  · rintro h _ ⟨x, hx, rfl⟩
    rw [← map_pow, h x hx, map_one]

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis
