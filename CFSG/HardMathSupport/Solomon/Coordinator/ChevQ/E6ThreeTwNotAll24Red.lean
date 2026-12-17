module

public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeTwCoreDefs
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54
public import CFSG.LocalAnalysis.SeitzReduction.EPilotPosition
public import CFSG.Quasithin.Vol2.Ch10SecKGA318
public import CFSG.Quasithin.Vol2.Ch11SecOE5B
public import CFSG.RankThree.PartTwo.KFacts.KS21Mult

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three

open CFSG.Open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Seitz
  CFSG.LieType.SeitzGeneration.ExcWideThree

namespace KSNotAll24

theorem ker_inv_sub_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : LinearMap.GeneralLinearGroup F V) :
    LinearMap.ker (((t⁻¹ : LinearMap.GeneralLinearGroup F V) : Module.End F V) - 1) =
      LinearMap.ker ((t : Module.End F V) - 1) := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
  have h1 : ∀ w, (t : Module.End F V) (((t⁻¹ : LinearMap.GeneralLinearGroup F V) :
      Module.End F V) w) = w := fun w => by
    rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  have h2 : ∀ w, ((t⁻¹ : LinearMap.GeneralLinearGroup F V) : Module.End F V)
      ((t : Module.End F V) w) = w := fun w => by
    rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  constructor
  · intro h
    calc (t : Module.End F V) v = (t : Module.End F V) (((t⁻¹ :
        LinearMap.GeneralLinearGroup F V) : Module.End F V) v) := by rw [h]
      _ = v := h1 v
  · intro h
    calc ((t⁻¹ : LinearMap.GeneralLinearGroup F V) : Module.End F V) v =
        ((t⁻¹ : LinearMap.GeneralLinearGroup F V) : Module.End F V) ((t : Module.End F V) v) := by
          rw [h]
      _ = v := h2 v

end KSNotAll24

section Structure

set_option linter.unusedSectionVars false

theorem KSNotAll24.twE6FixDim_inv (K : Type) [Field K] (σ : K ≃+* K)
    (s : twistedE6RootGroup K σ) : twE6FixDim K σ s⁻¹ = twE6FixDim K σ s := by
  unfold twE6FixDim
  rw [Subgroup.coe_inv, KSNotAll24.ker_inv_sub_one]

end Structure

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three
