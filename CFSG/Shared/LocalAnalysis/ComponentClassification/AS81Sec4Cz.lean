module

public import CFSG.LocalAnalysis.ComponentClassification.AS81Sec4Defs
import CFSG.LocalAnalysis.ComponentClassification.AS81Sec4Cz
import CFSG.RankThree.Literature.FSmithForm

namespace CFSG.ComponentClassification.AS81.Sec4Q
open Subgroup
variable {G : Type} [Group G] [Finite G] {A : Subgroup G} {R : Subgroup G} {g : G} {E : Subgroup G} {F : Subgroup G} {S₁ : Subgroup G} {Q : Subgroup G} {z : G}

public theorem sq_mem (hQ : Sec4Q G A R g E F S₁ Q z) {q : G} (hq : q ∈ Q) : q ^ 2 ∈ zpowers z := by
  rw [← hQ.center_Q]
  have h1 := CFSG.RankThree.Literature.FSmith.sq_mem_center hQ.extraspecial ⟨q, hq⟩
  refine mem_centerIn.mpr ⟨Q.pow_mem hq 2, mem_centralizer_iff.mpr fun w hw => ?_⟩
  exact congrArg Subtype.val ((mem_center_iff.mp h1) ⟨w, hw⟩)

end CFSG.ComponentClassification.AS81.Sec4Q
