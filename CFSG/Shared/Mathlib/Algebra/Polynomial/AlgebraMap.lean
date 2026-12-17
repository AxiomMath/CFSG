module

public import Mathlib.Algebra.Polynomial.AlgebraMap

namespace CFSG

open Polynomial in
public theorem aeval_restrict_apply {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (T : Module.End k V) {S : Submodule k V} (hS : ∀ v ∈ S, T v ∈ S) (q : k[X]) (v : S) :
    ((aeval (T.restrict hS) q) v : V) = aeval T q v := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, h₁, h₂]
  | monomial m c =>
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      Module.End.pow_restrict m hS, LinearMap.restrict_apply, Submodule.coe_smul]

end CFSG

namespace CFSG.StandardType.OrdPNS
open Polynomial
open Module
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

public theorem coe_aeval_restrict_apply {e : Module.End K V} {p : Submodule K V}
    (hp : ∀ x ∈ p, e x ∈ p) (P : K[X]) (w : p) :
    ((aeval (e.restrict hp) P w : p) : V) = aeval e P (w : V) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Submodule.coe_add, hP, hQ]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, mul_apply_eq_comp, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, Submodule.coe_smul,
      Module.End.pow_restrict, LinearMap.coe_restrict_apply]

end CFSG.StandardType.OrdPNS

namespace CFSG.GH74.GLS.Stage2.OddAut
open Polynomial
variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]

public theorem commute_aeval {x y : A} (h : Commute x y) (p : K[X]) : Commute (aeval x p) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n c =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left c y).mul_left (h.pow_left n)

end CFSG.GH74.GLS.Stage2.OddAut

namespace CFSG.StandardType.SpNS
open Polynomial
open Module
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

public theorem aeval_mem_of_forall_mem {R : Submodule K V} {z : Module.End K V}
    (hR : ∀ r ∈ R, z r ∈ R) (P : K[X]) {r : V} (hr : r ∈ R) : aeval z P r ∈ R := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply]
    exact R.add_mem hP hQ
  | monomial n c =>
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    refine R.smul_mem c ?_
    induction n with
    | zero => rwa [pow_zero, one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hR _ ih

end CFSG.StandardType.SpNS
