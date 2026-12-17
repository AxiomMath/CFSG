module

public import CFSG.LocalAnalysis.SteinbergCCCComponentIsomorphism
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace CFSG.LocalAnalysis

open CFSG Subgroup CFSG.ComponentClassification.OuterAutomorphisms

@[expose] noncomputable def cComponentConjAction (G : Type*) [Group G] :
    G →* Equiv.Perm {L : Subgroup G // IsCComponent L} where
  toFun g :=
    { toFun := fun L => ⟨L.1.map (MulAut.conj g).toMonoidHom,
        CComponentIsomorphism.map (MulAut.conj g) L.2⟩
      invFun := fun L => ⟨L.1.map (MulAut.conj g⁻¹).toMonoidHom,
        CComponentIsomorphism.map (MulAut.conj g⁻¹) L.2⟩
      left_inv := fun L => Subtype.ext <| by
        simp only [szz_map_conj_mul, inv_mul_cancel, map_conj_one']
      right_inv := fun L => Subtype.ext <| by
        simp only [szz_map_conj_mul, mul_inv_cancel, map_conj_one'] }
  map_one' := Equiv.ext fun L => Subtype.ext (map_conj_one' L.1)
  map_mul' g h := Equiv.ext fun L => Subtype.ext (szz_map_conj_mul L.1 g h).symm

@[simp] theorem cComponentConjAction_apply_coe {G : Type*} [Group G] (g : G)
    (L : {L : Subgroup G // IsCComponent L}) :
    ((cComponentConjAction G g L : {L : Subgroup G // IsCComponent L}) : Subgroup G) =
      L.1.map (MulAut.conj g).toMonoidHom :=
  rfl

end CFSG.LocalAnalysis
