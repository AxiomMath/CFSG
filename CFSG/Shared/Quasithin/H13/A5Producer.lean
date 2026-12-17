module

public import CFSG.Quasithin.H13.A5Setting
import CFSG.Quasithin.H13.A5Producer

namespace CFSG.GH74.QTGen4.U42.Setting
open CFSG.Quasithin
open CFSG.Quasithin.H13
open CFSG.Quasithin.H13.A5
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {L : Subgroup G} {V : Subgroup G} (S : A5.Setting G T L V)

public theorem _root_.CFSG.Quasithin.H13.A5.Setting.rho_V {v : G} (hv : v ∈ V) : S.frame.ρ ⟨v, Subgroup.le_normalizer hv⟩ = 1 := by
  refine S.frame.rho_eq_one_of_mem _ ?_
  rw [Subgroup.mem_centralizer_iff]
  intro w hw
  exact LocalAnalysis.RankThreeTheoremC.parity_comm S.elemAbelian_V hw hv

end CFSG.GH74.QTGen4.U42.Setting
