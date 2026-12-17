module

public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.GH74.GLS.Stage2.Local.P34Embed
public import CFSG.GH74.GLS.Stage2.Signalizer.Odd87AltPerm
public import CFSG.GroupTheory.LocalCores.Components
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Blueprint.SourceClassicalTransport
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.K2

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Blueprint CFSG.GH74.GLS.Stage12
  CFSG.GH74.GLS.Stage2.Local CFSG.GH74.GLS.Stage2.Signalizer.Odd87 CFSG.ABGLocalTools
  CFSG.Assembly.LowTwoRank
open scoped commutatorElement

section Burnside

end Burnside

section Main

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem le_centralizerSection {J J' M : Subgroup G} (hMJ : M ≤ J)
    (hcomm : ∀ a ∈ J, ∀ b ∈ J', a * b = b * a) : J' ≤ centralizerSection J M := by
  intro b hb
  have hc : ∀ a ∈ J, b * a * b⁻¹ = a := fun a ha => by
    rw [mul_inv_eq_iff_eq_mul]
    exact (hcomm a ha b hb).symm
  refine ⟨sec38v_mem_normalizer_of_centralizes hc, sec38v_mem_normalizer_of_centralizes fun a ha => hc a (hMJ ha), ?_⟩
  intro k hk
  rw [commutatorElement_eq_one_iff_mul_comm.mpr (hcomm k hk b hb)]
  exact M.one_mem

end Main

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.K2
