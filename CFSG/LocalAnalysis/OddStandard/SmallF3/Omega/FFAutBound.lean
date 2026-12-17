module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.OutBOm6Aut
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.BridgeLow
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec2FiveProj
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.FFSimCard
public import CFSG.LocalAnalysis.ComponentClassification.ExactGenPSp45Out
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Mathlib.Order.Hom.PowersetCard_2

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open CFSG.Blueprint CFSG.ComponentClassification.OuterAutomorphisms

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  {Q : QuadraticForm (ZMod 3) V}

theorem ff_card_outer_le_two_of_lieModel_psp {T : Type} [Group T] [Finite T]
    (h : LieModel T .PSp 2 3 1) : Nat.card (Outer T) ≤ 2 := by
  obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := LieModel.statedClassicalModel_of_ne_zero (by norm_num) h
  have hK3 : Nat.card K = 3 := by rw [hK, pow_one]
  have hdvd := CFSG.ComponentClassification.SolMax.SwapP2.ExactPSp45.card_outer_dvd_two
    (ClassicalInvolution.Q3.PhilipHall.Frame.Model1520Aux.ringChar_ne_two_of_card_eq_three hK3) (ff_ringAut_eq_one_of_card_three hK3)
  rw [Nat.card_congr (equivalence e).toEquiv]
  exact Nat.le_of_dvd (by norm_num) hdvd

theorem ff_lieModel_omegaProj_five (hQ : Q.Nondegenerate)
    (hdim : Module.finrank (ZMod 3) V = 5) (hs : quadSign Q = 1) :
    LieModel (omegaProj hQ) .PSp 2 3 1 :=
  isOmegaStar_five_iff.mp
    ⟨V, inferInstance, inferInstance, inferInstance, Q, hQ, hdim, hs, ⟨MulEquiv.refl _⟩⟩

theorem ff_lieModel_omegaProj_six_plus (hQ : Q.Nondegenerate)
    (hdim : Module.finrank (ZMod 3) V = 6) (hs : quadSign Q = 1) :
    LieModel (omegaProj hQ) .PSL 4 3 1 :=
  isOmegaStar_six_plus_iff.mp
    ⟨V, inferInstance, inferInstance, inferInstance, Q, hQ, hdim, hs, ⟨MulEquiv.refl _⟩⟩

theorem ff_lieModel_omegaProj_six_minus (hQ : Q.Nondegenerate)
    (hdim : Module.finrank (ZMod 3) V = 6) (hs : quadSign Q = -1) :
    LieModel (omegaProj hQ) .PSU 4 3 1 :=
  isOmegaStar_six_minus_iff.mp
    ⟨V, inferInstance, inferInstance, inferInstance, Q, hQ, hdim, hs, ⟨MulEquiv.refl _⟩⟩

theorem ff_natCard_mulAut_omegaProj_five_le (hQ : Q.Nondegenerate)
    (hdim : Module.finrank (ZMod 3) V = 5) (hs : quadSign Q = 1) :
    Nat.card (MulAut (omegaProj hQ)) ≤ 51840 := by
  have h1 := ff_natCard_mulAut_le (omegaProj hQ)
  have h2 := ff_card_outer_le_two_of_lieModel_psp (ff_lieModel_omegaProj_five hQ hdim hs)
  rw [natCard_omegaProj_five hQ hdim] at h1
  exact h1.trans (by simpa using Nat.mul_le_mul_left 25920 h2)

theorem ff_natCard_mulAut_omegaProj_six_plus_le (hQ : Q.Nondegenerate)
    (hdim : Module.finrank (ZMod 3) V = 6) (hs : quadSign Q = 1) :
    Nat.card (MulAut (omegaProj hQ)) ≤ 24261120 := by
  have h1 := ff_natCard_mulAut_le (omegaProj hQ)
  have h2 := Nat.le_of_dvd (by norm_num)
    (aor_card_outer_dvd_of_psl_four (ff_lieModel_omegaProj_six_plus hQ hdim hs))
  rw [ff_natCard_omegaProj_six_plus hQ hdim hs] at h1
  exact h1.trans (by simpa using Nat.mul_le_mul_left 6065280 h2)

theorem ff_natCard_mulAut_omegaProj_six_minus_le (hQ : Q.Nondegenerate)
    (hdim : Module.finrank (ZMod 3) V = 6) (hs : quadSign Q = -1) :
    Nat.card (MulAut (omegaProj hQ)) ≤ 26127360 := by
  have h1 := ff_natCard_mulAut_le (omegaProj hQ)
  have h2 := Nat.le_of_dvd (by norm_num)
    (aor_card_outer_dvd_of_psu_four (ff_lieModel_omegaProj_six_minus hQ hdim hs))
  rw [ff_natCard_omegaProj_six_minus hQ hdim hs] at h1
  exact h1.trans (by simpa using Nat.mul_le_mul_left 3265920 h2)

end CFSG.OddStandard.SmallF3.Omega
