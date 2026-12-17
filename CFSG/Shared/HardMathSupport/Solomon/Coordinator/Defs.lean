module

public import CFSG.HardMathSupport.Solomon.Coordinator.Defs
public import CFSG.Yardstones.Md0ec50421ce4.Definitions

namespace CFSG.LocalAnalysis.GLTheoremA.I113
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem closureIn_eq_bClosure (K B : Subgroup G) : closureIn K B = bClosure B K := by
  refine le_antisymm (iSup₂_le fun a ha => ?_) (iSup₂_le fun b hb => ?_)
  · have h : K.map (MulAut.conj a).toMonoidHom = GLBConj a⁻¹ K := by
      show K.map (MulAut.conj a).toMonoidHom = K.map (MulAut.conj a⁻¹⁻¹).toMonoidHom
      rw [inv_inv]
    rw [h]
    exact le_iSup₂_of_le (f := fun (b : G) (_ : b ∈ B) => GLBConj b K) a⁻¹ (B.inv_mem ha) le_rfl
  · exact le_iSup₂_of_le (f := fun (a : G) (_ : a ∈ B) => K.map (MulAut.conj a).toMonoidHom) b⁻¹
      (B.inv_mem hb) le_rfl

end CFSG.LocalAnalysis.GLTheoremA.I113
