module

public import CFSG.LocalAnalysis.QuasithinUnique.PushingUp.Blocks
import CFSG.LieType.BorelTits.Basic

namespace CFSG.Quasithin.S153F
open CFSG.Open
open CFSG.QuasithinUnique
open CFSG.LieType.BorelTits
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem mem_normalizer_blockU {L : Subgroup G} {g : G} (hg : g ∈ Subgroup.normalizer (L : Set G)) :
    g ∈ Subgroup.normalizer (blockU L : Set G) := by
  have hQ : g ∈ Subgroup.normalizer (pCoreOf 2 L : Set G) := normalizer_le_normalizer_pCoreOf 2 L hg
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hg hQ ⊢
  show Subgroup.map (MulAut.conj g).toMonoidHom ⁅pCoreOf 2 L, L⁆ = ⁅pCoreOf 2 L, L⁆
  rw [Subgroup.map_commutator]
  exact congrArg₂ (fun A B => ⁅A, B⁆) hQ hg

end CFSG.Quasithin.S153F
