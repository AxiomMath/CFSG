module

public import CFSG.GroupTheory.Fitting.CharacteristicP
public import CFSG.GroupTheory.LocalCores.Components
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.LocalAnalysis.ComponentClassification.BMCaseGeneric
public import CFSG.Monster.Generated.Data
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.ComponentClassification.BMCase

open CFSG.Monster.Generated

@[expose] def gmatCentralizerEquiv {X Y : Type*} [Group X] [Group Y] (ψ : X ≃* Y) (t : X) :
    Subgroup.centralizer ({t} : Set X) ≃* Subgroup.centralizer ({ψ t} : Set Y) where
  toFun c := ⟨ψ c, Subgroup.mem_centralizer_singleton_iff.2
    ((Subgroup.mem_centralizer_singleton_iff.1 c.2).map ψ)⟩
  invFun d := ⟨ψ.symm d, Subgroup.mem_centralizer_singleton_iff.2 (by
    apply ψ.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply,
      Subgroup.mem_centralizer_singleton_iff.1 d.2])⟩
  left_inv c := Subtype.ext (ψ.symm_apply_apply (c : X))
  right_inv d := Subtype.ext (ψ.apply_symm_apply (d : Y))
  map_mul' c d := Subtype.ext (map_mul ψ (c : X) (d : X))

theorem gmat_generalizedFitting_transfer
    (hautG : ∀ α : MulAut Gmat, ∃ g : Gmat, α = MulAut.conj g)
    (hodd : ∀ s : Gmat, orderOf s = 2 →
      CFSG.pPrimeCore 2 (Subgroup.centralizer {s}) = ⊥ ∧
        CFSG.oddCore (Subgroup.centralizer {s}) = ⊥)
    {X : Type*} [Group X] [Finite X] (e : CFSG.generalizedFitting X ≃* Gmat) :
    CFSG.generalizedFitting X = ⊤ ∧ ∀ t : X, orderOf t = 2 →
      CFSG.pPrimeCore 2 (Subgroup.centralizer ({t} : Set X)) = ⊥ ∧
        CFSG.oddCore (Subgroup.centralizer ({t} : Set X)) = ⊥ := by
  have : (CFSG.generalizedFitting X).Normal :=
    (CFSG.LocalCores.generalized_fitting_characteristic (G := X)).2
  have htop : CFSG.generalizedFitting X = ⊤ :=
    eq_top_of_inner (CFSG.centralizer_generalizedFitting_le X) (inner_of_equiv e hautG)
  refine ⟨htop, fun t ht => ?_⟩
  let ψ : X ≃* Gmat := (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop).symm).trans e
  have hψ : orderOf (ψ t) = 2 := by rw [MulEquiv.orderOf_eq, ht]
  have h2 := gmat_pPrimeCore_eq_bot_of_mulEquiv (gmatCentralizerEquiv ψ t) (hodd _ hψ).1
  exact ⟨h2, (gmat_oddCore_eq_pPrimeCore_two _).trans h2⟩

end CFSG.ComponentClassification.BMCase
