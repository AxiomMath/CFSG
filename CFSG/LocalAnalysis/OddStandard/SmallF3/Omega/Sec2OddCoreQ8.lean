module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec2OddCoreStar
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec2OddCoreTransport
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec2Q8Plus
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.BridgeLow
import CFSG.Mathlib.Algebra.Group.Basic

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open CFSG.Blueprint

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  {Q : QuadraticForm (ZMod 3) V}

theorem oddCore_centralizer_quaternion_omegaProj (hQ : Q.Nondegenerate)
    (f : QuaternionGroup 2 →* omegaProj hQ) :
    oddCore ↥(Subgroup.centralizer ({f (QuaternionGroup.a 2)} : Set (omegaProj hQ))) = ⊥ := by
  obtain ⟨q, hq⟩ := omegaToProj_surjective hQ (f (QuaternionGroup.a 1))
  obtain ⟨r, hr⟩ := omegaToProj_surjective hQ (f (QuaternionGroup.xa 0))
  obtain ⟨hρqq, hb, hc⟩ := q8_lift_relations hQ hq hr
  have hyy : ((q : OGroup Q) * (q : OGroup Q)) * ((q : OGroup Q) * (q : OGroup Q)) = 1 :=
    sq_sq_eq_one_of_q8_lifts (G := OGroup Q) (p := piOrth Q) (q := (q : OGroup Q))
      (r := (r : OGroup Q)) (fun y => (mul_piOrth_comm y).symm) piOrth_mul_self hb hc
  have hτ : toProj Q ((q : OGroup Q) * (q : OGroup Q)) ∈ omegaProj hQ :=
    (omegaToProj hQ (q * q)).2
  have hy : (⟨toProj Q ((q : OGroup Q) * (q : OGroup Q)), hτ⟩ : omegaProj hQ) =
      f (QuaternionGroup.a 2) := by
    rw [← hρqq]
    rfl
  rw [← hy]
  exact oddCore_centralizer_omegaProj_eq_bot hQ hyy hτ

theorem oddCore_centralizer_quaternion_of_isOmegaStar {Y : Type} [Group Y] {n : ℕ} {ε : ℤˣ}
    (hY : IsOmegaStar Y n ε) (f : QuaternionGroup 2 →* Y) :
    oddCore ↥(Subgroup.centralizer ({f (QuaternionGroup.a 2)} : Set Y)) = ⊥ := by
  obtain ⟨V, i1, i2, i3, Q, hQ, -, -, ⟨e⟩⟩ := hY
  let := i1
  let := i2
  let := i3
  exact oddCore_centralizer_eq_bot_of_mulEquiv e
    (oddCore_centralizer_quaternion_omegaProj hQ (e.toMonoidHom.comp f))

theorem oddCore_centralizer_quaternion_of_smallF3OmegaQuotient {Y : Type} [Group Y]
    (hY : SmallF3OmegaQuotient Y) (f : QuaternionGroup 2 →* Y) :
    oddCore ↥(Subgroup.centralizer ({f (QuaternionGroup.a 2)} : Set Y)) = ⊥ := by
  rcases hY with h | h | h | h | h | h
  · exact oddCore_centralizer_quaternion_of_isOmegaStar (isOmegaStar_of_lieModel_psp h) f
  · exact oddCore_centralizer_quaternion_of_isOmegaStar (isOmegaStar_of_lieModel_psl h) f
  · exact oddCore_centralizer_quaternion_of_isOmegaStar (isOmegaStar_of_lieModel_psu h) f
  · exact oddCore_centralizer_quaternion_of_isOmegaStar (isOmegaStar_of_lieModel_odd h) f
  · exact oddCore_centralizer_quaternion_of_isOmegaStar (isOmegaStar_of_lieModel_plus h) f
  · exact oddCore_centralizer_quaternion_of_isOmegaStar (isOmegaStar_of_lieModel_minus h) f

end CFSG.OddStandard.SmallF3.Omega
