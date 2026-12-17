module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec2OmegaProj
import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec2Q8Plus
import CFSG.Mathlib.Algebra.Group.Basic

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  {Q : QuadraticForm (ZMod 3) V}

theorem m6z_exists_q8_lift (hQ : Q.Nondegenerate) {f : QuaternionGroup 2 →* omegaProj hQ}
    (hf : Function.Injective f) :
    ∃ q r : omegaGroup hQ, omegaToProj hQ (q * q) = f (QuaternionGroup.a 2) ∧
      ((q : OGroup Q) * q) * ((q : OGroup Q) * q) = 1 ∧ (q : OGroup Q) * q ≠ 1 ∧
      (q : OGroup Q) * q ≠ piOrth Q ∧
      ((r : OGroup Q) * r = (q : OGroup Q) * q ∨
        (r : OGroup Q) * r = piOrth Q * ((q : OGroup Q) * q)) ∧
      ((r : OGroup Q) * q = (q : OGroup Q)⁻¹ * r ∨
        (r : OGroup Q) * q = piOrth Q * ((q : OGroup Q)⁻¹ * r)) := by
  have ha2ne : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 := by decide +kernel
  have ha2 : f (QuaternionGroup.a 2) ≠ 1 := fun h => ha2ne (hf (by rw [h, map_one]))
  obtain ⟨q, hq⟩ := omegaToProj_surjective hQ (f (QuaternionGroup.a 1))
  obtain ⟨r, hr⟩ := omegaToProj_surjective hQ (f (QuaternionGroup.xa 0))
  obtain ⟨hρqq, hb, hc⟩ := q8_lift_relations hQ hq hr
  have hyy : ((q : OGroup Q) * (q : OGroup Q)) * ((q : OGroup Q) * (q : OGroup Q)) = 1 :=
    sq_sq_eq_one_of_q8_lifts (G := OGroup Q) (p := piOrth Q) (q := (q : OGroup Q))
      (r := (r : OGroup Q)) (fun y => (mul_piOrth_comm y).symm) piOrth_mul_self hb hc
  have hy1 : (q : OGroup Q) * (q : OGroup Q) ≠ 1 := fun h =>
    ha2 (hρqq.symm.trans ((omegaToProj_eq_one_iff hQ (q * q)).mpr (Or.inl h)))
  have hyπ : (q : OGroup Q) * (q : OGroup Q) ≠ piOrth Q := fun h =>
    ha2 (hρqq.symm.trans ((omegaToProj_eq_one_iff hQ (q * q)).mpr (Or.inr h)))
  exact ⟨q, r, hρqq, hyy, hy1, hyπ, hb, hc⟩

end CFSG.OddStandard.SmallF3.Omega
