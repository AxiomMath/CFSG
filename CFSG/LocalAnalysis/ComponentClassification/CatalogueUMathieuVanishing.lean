module

public import CFSG.Sporadic.Schreier.MathieuOddCore
public import CFSG.GroupTheory.Fitting.CharacteristicP
public import CFSG.GroupTheory.LocalCores.Components
import CFSG.Shared.GroupTheory.Fitting.CharacteristicP_2

public section

namespace CFSG.ComponentClassification.CatalogueU

open CFSG.Blueprint Subgroup

theorem catalog_mathieu_almost_simple_odd_core_vanishing {X : Type*} [Group X] [Finite X]
    (hsimple : IsSimpleGroup (CFSG.generalizedFitting X))
    (hnab : ∃ a b : CFSG.generalizedFitting X, a * b ≠ b * a)
    (hM : Nonempty (CFSG.generalizedFitting X ≃* NativeSporadic.M11) ∨
      Nonempty (CFSG.generalizedFitting X ≃* NativeSporadic.M12) ∨
      Nonempty (CFSG.generalizedFitting X ≃* NativeSporadic.M22) ∨
      Nonempty (CFSG.generalizedFitting X ≃* NativeSporadic.M23) ∨
      Nonempty (CFSG.generalizedFitting X ≃* NativeSporadic.M24))
    (z : X) (hz : orderOf z = 2) : CFSG.oddCore (centralizer ({z} : Set X)) = ⊥ := by
  have : (CFSG.generalizedFitting X).Normal :=
    (CFSG.LocalCores.generalized_fitting_characteristic (G := X)).2
  exact Sporadic.Schreier.ctuc_mathieu_almost_simple_involution_centralizer_odd_core_trivial
    (CFSG.generalizedFitting X) hM (centralizer_generalizedFitting_eq_bot_of_simple hsimple hnab)
    z hz

end CFSG.ComponentClassification.CatalogueU
