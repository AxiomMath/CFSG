module

public import CFSG.Quasithin.EmptyFaithful.S1469Inputs
import CFSG.LocalAnalysis.QuasithinUnique.PushingUp.C1Blocks

namespace CFSG.Quasithin.Gold14610
open CFSG.Open
open CFSG.QuasithinUnique
open scoped IsMulCommutative
variable {G : Type} [Group G]

public theorem wOf1469_eq_blockU [Finite G] {K : Subgroup G} (hK : IsShort2 K) :
    wOf1469 K = blockU K := by
  have hUQ : blockU K ≤ blockQ K ⊓ Subgroup.centralizer (blockQ K : Set G) := hK.2.2.1.1
  apply le_antisymm
  · have hA : omegaOneCenterOf (pCoreOf 2 K) ≤ pCoreOf 2 K :=
      (Subgroup.closure_le _).mpr (fun _ hx => hx.1.1)
    exact Subgroup.commutator_mono hA le_rfl
  · have hUA : blockU K ≤ omegaOneCenterOf (pCoreOf 2 K) := fun x hx =>
      Subgroup.subset_closure ⟨hUQ hx, hK.2.2.1.2 x hx⟩
    calc blockU K = ⁅blockU K, K⁆ := (C1.commutator_blockU hK).symm
      _ ≤ ⁅omegaOneCenterOf (pCoreOf 2 K), K⁆ := Subgroup.commutator_mono hUA le_rfl

end CFSG.Quasithin.Gold14610
