module

public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank62zDefs
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank62zH1XLayer
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank62zH1XProject
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank62zMSylow
public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83Generic5KFacts

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

open CFSG.Open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G] {f : ℕ} {X Q : Subgroup G}

theorem k631_comp_inner (hInn : KFactInnerAction) (hL : LayerHyp f X Q) {J : Subgroup G}
    (hJ : GLAPComponent f X J) {q : G} (hq : q ∈ Q) :
    ∃ s ∈ Q ⊓ J, q * s⁻¹ ∈ k631Triv (GLAPPrimeCoreOf f X) J :=
  k631a_comp_inner hInn (k631a_hyp_of_layer hL) hJ hq

theorem k631_comp_triv_inf (hL : LayerHyp f X Q) {J : Subgroup G} (hJ : GLAPComponent f X J) :
    Q ⊓ J ⊓ k631Triv (GLAPPrimeCoreOf f X) J = ⊥ :=
  k631a_triv_inf (k631a_hyp_of_layer hL) hJ

theorem k631_comp_sylow (hL : LayerHyp f X Q) {J : Subgroup G} (hJ : GLAPComponent f X J) :
    ¬ f ∣ ((Q ⊓ J).subgroupOf J).index :=
  k631a_comp_sylow (k631a_hyp_of_layer hL) hJ

theorem k631_decomp (hInn : KFactInnerAction) (hL : LayerHyp f X Q) {J : Subgroup G}
    (hJ : GLAPComponent f X J) :
    Q ≤ (Q ⊓ J) ⊔ (Q ⊓ k631Triv (GLAPPrimeCoreOf f X) J) :=
  k631a_decomp hInn (k631a_hyp_of_layer hL) hJ

end CFSG.LocalAnalysis.RankThreeTheoremC
