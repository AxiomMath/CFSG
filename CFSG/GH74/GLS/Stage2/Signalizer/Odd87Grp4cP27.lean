module

public import CFSG.GH74.GLS.Stage1.Thm6.Prod.Resid
public import CFSG.GH74.GLS.Stage2.Local.P27.FullStmt
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.GLS.Stage2.Local CFSG.GH74.GLS.Stage12

section Transport

theorem forall_sylow_dihedral_of_equiv {Q Q' : Type} [Group Q] [Group Q'] [Finite Q'] (ψ : Q ≃* Q')
    (h : ∀ P : Sylow 2 Q, IsDihedral ↥P) : ∀ P' : Sylow 2 Q', IsDihedral ↥P' := by
  intro P'
  have hf : Function.Surjective ψ.symm.toMonoidHom := ψ.symm.surjective
  let P : Sylow 2 Q := P'.mapSurjective hf
  have hP : (P : Subgroup Q) = P'.map ψ.symm.toMonoidHom := Sylow.coe_mapSurjective hf P'
  obtain ⟨m, k, hm, hk, ⟨e⟩⟩ := h P
  have e1 : ↥P' ≃* ↥(P'.map ψ.symm.toMonoidHom) :=
    Subgroup.equivMapOfInjective _ ψ.symm.toMonoidHom ψ.symm.injective
  have e2 : ↥(P'.map ψ.symm.toMonoidHom) ≃* ↥P := MulEquiv.subgroupCongr hP.symm
  exact ⟨m, k, hm, hk, ⟨(e1.trans e2).trans e⟩⟩

variable {G : Type} [Group G] [Finite G]

theorem fullG_of_isConj {x y : G} (hxy : IsConj x y) (h : P27.FullG x) : P27.FullG y := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hxy
  obtain ⟨e⟩ := cenConj_nonempty c hc
  have hmapO : (oResidual 2 ↥(centralizer ({x} : Set G))).map e.toMonoidHom =
      oResidual 2 ↥(centralizer ({y} : Set G)) :=
    Stage1.Thm6.Prod.map_oResidual e.toMonoidHom e.surjective Nat.prime_two
  let e1 : ↥(O2Of (centralizer ({x} : Set G))) ≃* ↥(oResidual 2 ↥(centralizer ({x} : Set G))) :=
    (Subgroup.equivMapOfInjective _ (centralizer ({x} : Set G)).subtype
      (centralizer ({x} : Set G)).subtype_injective).symm
  let e2 : ↥(oResidual 2 ↥(centralizer ({x} : Set G))) ≃*
      ↥((oResidual 2 ↥(centralizer ({x} : Set G))).map e.toMonoidHom) :=
    Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective
  let e3 : ↥((oResidual 2 ↥(centralizer ({x} : Set G))).map e.toMonoidHom) ≃*
      ↥(oResidual 2 ↥(centralizer ({y} : Set G))) := MulEquiv.subgroupCongr hmapO
  let e4 : ↥(oResidual 2 ↥(centralizer ({y} : Set G))) ≃* ↥(O2Of (centralizer ({y} : Set G))) :=
    Subgroup.equivMapOfInjective _ (centralizer ({y} : Set G)).subtype
      (centralizer ({y} : Set G)).subtype_injective
  exact forall_sylow_dihedral_of_equiv (e1.trans (e2.trans (e3.trans e4))) h

end Transport

section Conj27

variable {G : Type} [Group G] [Finite G]

end Conj27

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87
