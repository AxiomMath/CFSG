module

public import CFSG.RankThree.PartOne.KC.OrthogonalReciprocal
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import CFSG.LocalAnalysis.StandardType.GGSpNonsplitFrameTorusField

namespace CFSG.StandardType
open CFSG
open Polynomial
open CFSG.RankThree.PartOne.KCOrthogonal

public theorem ggK1CMu_selfDual_of_degree_two {K : Type} [Field K] [Finite K] {p : ℕ}
    (hp : p.Prime)
    (_hp2 : p ≠ 2) (hpK : (p : K) ≠ 0) (hpq : p ∣ Nat.card K + 1) {h : K[X]}
    [Fact (Irreducible h)] (hirr : Irreducible h) (hmon : h.Monic) (h0 : h.coeff 0 ≠ 0)
    (hgd : h ∣ cyclotomic p K) (hord : orderOf (AdjoinRoot.root h) = p) :
    reciprocalPolynomial h = h := by
  set rho := AdjoinRoot.root h with hrho
  have hrhop : rho ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one rho
  have hrho0 : rho ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hp.ne_zero] at hrhop
    exact zero_ne_one hrhop
  have hrhoinv : rho ^ (p - 1) = rho⁻¹ := by
    have hmul : rho ^ (p - 1) * rho = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le, hrhop]
    exact eq_inv_of_mul_eq_one_left hmul
  have hrhoinvroot : aeval rho⁻¹ h = 0 := by
    have := SpNS.aeval_root_pow_pred hp hpK hgd hpq
    rw [← hrho] at this
    rwa [hrhoinv] at this
  have hstarlam : aeval rho (reciprocalPolynomial h) = 0 := by
    have := aeval_reciprocalPolynomial_of_unit (Units.mk0 rho hrho0) h
    rw [Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_mk0] at this
    rw [this, hrhoinvroot, mul_zero, smul_zero]
  have hk : AdjoinRoot.mk h (reciprocalPolynomial h) = 0 := by
    rw [← AdjoinRoot.aeval_eq]; exact hstarlam
  have hdiv : h ∣ reciprocalPolynomial h := AdjoinRoot.mk_eq_zero.mp hk
  have hassoc := hirr.associated_of_dvd (irreducible_reciprocalPolynomial hirr h0) hdiv
  exact (eq_of_monic_of_associated hmon (monic_reciprocalPolynomial h0) hassoc).symm

end CFSG.StandardType
