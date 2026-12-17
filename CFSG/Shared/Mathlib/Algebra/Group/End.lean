module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Nat.Defs

namespace CFSG

public theorem conj_apply_eq {X : Type*} [Group X] (α : MulAut X) (k : X) :
    MulAut.conj (α k) = α * MulAut.conj k * α⁻¹ := by
  ext y
  simp [MulAut.mul_apply]

end CFSG

namespace CFSG.Fischer
variable {G : Type*} [Group G]

public theorem mul_conj_mul_inv (γ : MulAut G) (g : G) : γ * MulAut.conj g * γ⁻¹ = MulAut.conj (γ g) := by
  ext x
  simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.inv_apply, map_mul, map_inv,
    MulEquiv.apply_symm_apply]

end CFSG.Fischer

namespace CFSG.CGT.PushingUpLit.CGT6X
variable {H : Type*} {M : Type*} [Group H] [CommGroup M]

public theorem act_inv_act (σ : H →* MulAut M) (h : H) (m : M) : σ h⁻¹ (σ h m) = m := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

end CFSG.CGT.PushingUpLit.CGT6X

namespace CFSG.CGT.PushingUpLit.CGT6X
variable {H : Type*} {M : Type*} [Group H] [CommGroup M]

public theorem act_act_inv (σ : H →* MulAut M) (h : H) (m : M) : σ h (σ h⁻¹ m) = m := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

end CFSG.CGT.PushingUpLit.CGT6X

namespace CFSG.EvenSporadicStandard.HNRecog.Section4

public lemma conj_mul_conj_inv {X : Type} [Group X] {ρ x : X} (hρ : ρ * ρ = 1) :
    ρ * (ρ * x * ρ⁻¹) * ρ⁻¹ = x := by
  have hconj2 : MulAut.conj ρ * MulAut.conj ρ = 1 := by
    rw [← map_mul, hρ, map_one]
  rw [← MulAut.conj_apply, ← MulAut.conj_apply, ← MulAut.mul_apply, hconj2,
    MulAut.one_apply]

end CFSG.EvenSporadicStandard.HNRecog.Section4

namespace CFSG

public theorem aut_mul_conj {P : Type*} [Group P] (φ : MulAut P) (p : P) :
    φ * MulAut.conj p = MulAut.conj (φ p) * φ := by
  ext y
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]

end CFSG

namespace CFSG.Quasithin.S153Q.Q4B
variable {W : Type} [CommGroup W]

public theorem bc_invol_apply {p : MulAut W} (hpp : p * p = 1) (w : W) :
    p (p w) = w := by
  simpa only [MulAut.mul_apply, MulAut.one_apply] using congrArg (fun g : MulAut W => g w) hpp

end CFSG.Quasithin.S153Q.Q4B

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen.AltTen
open Equiv
open Equiv.Perm

public theorem perm_apply_inv (f : Perm (Fin 10)) (x : Fin 10) : f (f⁻¹ x) = x := by
  rw [Perm.coe_inv]
  exact f.apply_symm_apply x

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen.AltTen

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen.AltTen
open Equiv
open Equiv.Perm

public theorem perm_inv_apply (f : Perm (Fin 10)) (x : Fin 10) : f⁻¹ (f x) = x := by
  rw [Perm.coe_inv]
  exact f.symm_apply_apply x

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen.AltTen

namespace CFSG.LieType.Universal.Unitary
variable {n : ℕ}

public theorem swap_mul_swap_comm {a b c d : Fin n} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) : Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  have hca := hac.symm
  have hda := had.symm
  have hcb := hbc.symm
  have hdb := hbd.symm
  refine Equiv.ext fun t => ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hta : t = a
  · subst hta
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne, ne_eq, not_false_eq_true, *]
  by_cases htb : t = b
  · subst htb
    simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq, not_false_eq_true, *]
  by_cases htc : t = c
  · subst htc
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne, ne_eq, not_false_eq_true, *]
  by_cases htd : t = d
  · subst htd
    simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq, not_false_eq_true, *]
  simp only [Equiv.swap_apply_of_ne_of_ne, ne_eq, not_false_eq_true, *]

end CFSG.LieType.Universal.Unitary

namespace CFSG

public theorem exists_perm_two {α : Type*} [DecidableEq α] {i j u v : α} (hij : i ≠ j)
    (huv : u ≠ v) : ∃ y : Equiv.Perm α, y i = u ∧ y j = v := by
  have hj : Equiv.swap i u j ≠ u := fun h => by
    apply hij
    have := Equiv.swap_apply_left i u
    exact (Equiv.swap i u).injective (h.trans this.symm) |>.symm
  refine ⟨Equiv.swap (Equiv.swap i u j) v * Equiv.swap i u, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj.symm huv]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

end CFSG

namespace CFSG.Quasithin.F112Crit
variable {K : Type*} [Group K]

public theorem autPow_apply_eq {σ : MulAut K} {x : K} (hx : σ x = x) (m : ℕ) :
    (σ ^ m) x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', MulAut.mul_apply, ih, hx]

end CFSG.Quasithin.F112Crit

namespace CFSG.OddStandard.AltStdSec.SwapPartner
open Equiv
open Equiv.Perm

public theorem perm_mul_self_apply {π : Perm (Fin 12)} (hπ : π * π = 1) (x : Fin 12) :
    π (π x) = x := by
  have h := congrArg (fun f : Perm (Fin 12) => f x) hπ
  simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h

end CFSG.OddStandard.AltStdSec.SwapPartner

namespace CFSG.GH74.GLS.IVK.Proofs2.Ivk5An
open Equiv
open Equiv.Perm

public theorem apply_comm {α : Type*} {σ g : Perm α} (h : σ * g = g * σ) (a : α) :
    σ (g a) = g (σ a) := by
  have := congrArg (fun f : Perm α => f a) h
  simpa using this

end CFSG.GH74.GLS.IVK.Proofs2.Ivk5An

namespace CFSG
open Equiv
variable {α : Type*} [DecidableEq α]

public theorem swap_mul_swap_ne {a b d : α} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    swap a b * swap a d ≠ swap a d * swap a b := by
  intro h
  have := congrArg (fun σ : Perm α => σ a) h
  simp only [Perm.mul_apply, swap_apply_left] at this
  rw [swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd),
    swap_apply_of_ne_of_ne (Ne.symm hab) hbd] at this
  exact hbd this.symm

end CFSG

namespace CFSG.HardMathSupport.Dickson.Sec6.I923

public theorem mulAut_pow_apply_of_fixed {P : Type} [Group P] {β : MulAut P} {x : P} (h : β x = x)
    (n : ℕ) : (β ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, MulAut.mul_apply, h, ih]

end CFSG.HardMathSupport.Dickson.Sec6.I923

namespace CFSG.ComponentClassification.SolMax.NFOrb
open Equiv

public theorem perm_inv_apply {α : Type*} (f : Perm α) (x : α) : f⁻¹ (f x) = x :=
  Equiv.symm_apply_apply f x

end CFSG.ComponentClassification.SolMax.NFOrb

namespace CFSG
variable {U : Type*} [CommGroup U]

public theorem pow_apply_of_fix {g : MulAut U} {u : U} (h : g u = u) (n : ℕ) : (g ^ n) u = u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, MulAut.mul_apply, h, ih]

end CFSG

namespace CFSG.OddStandard.SmallF3.Omega
variable {Γ : Type} [Group Γ]

public lemma conj_pow_two_iterate {g0 n : Γ} (hn : n * g0 * n⁻¹ = g0 ^ 2) (m : ℕ) :
    n ^ m * g0 * (n ^ m)⁻¹ = g0 ^ (2 ^ m) := by
  have hφ : MulAut.conj n g0 = g0 ^ 2 := by
    rw [MulAut.conj_apply]
    exact hn
  have hiter : ∀ m : ℕ, ((MulAut.conj n) ^ m) g0 = g0 ^ (2 ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, MulAut.mul_apply, hφ, map_pow, ih, ← pow_mul, pow_succ]
  calc
    n ^ m * g0 * (n ^ m)⁻¹ = MulAut.conj (n ^ m) g0 := by rw [MulAut.conj_apply]
    _ = ((MulAut.conj n) ^ m) g0 := by rw [map_pow]
    _ = g0 ^ (2 ^ m) := hiter m

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.ComponentClassification.RankTwoAlt
open Equiv
open Equiv.Perm
variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
public theorem apply_apply_of_commute {φ ψ : Perm α} (h : Commute φ ψ) (x : α) :
    φ (ψ x) = ψ (φ x) := by
  rw [← Perm.mul_apply, h.eq, Perm.mul_apply]

end CFSG.ComponentClassification.RankTwoAlt

namespace CFSG.GroupTheory.AltCore
open Equiv
open Equiv.Perm
variable {α : Type*} [DecidableEq α]

public theorem commute_swap_of_fix {f : Perm α} {a b : α} (ha : f a = a) (hb : f b = b) :
    Commute f (swap a b) :=
  (mul_swap_eq_swap_mul f a b).trans (by rw [ha, hb])

end CFSG.GroupTheory.AltCore

namespace CFSG

open Equiv in
public theorem apply_comm_of {π g : Perm (Fin 8)} (h : π * g = g * π) (x : Fin 8) : π (g x) = g (π x) := by
  rw [← Perm.mul_apply, h, Perm.mul_apply]

end CFSG

namespace CFSG.Permutation.SymmetricCoxeter
open Equiv
open Equiv.Perm
variable {α : Type*} [DecidableEq α]

public theorem swap_mul_swap_comm {a b c d : α} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) : swap a b * swap c d = swap c d * swap a b := by
  have h := swap_apply_apply (swap a b) c d
  rw [swap_apply_of_ne_of_ne hac.symm hbc.symm, swap_apply_of_ne_of_ne had.symm hbd.symm,
    swap_inv] at h
  conv_rhs => rw [h]
  exact (mul_swap_mul_self _ _ _).symm

end CFSG.Permutation.SymmetricCoxeter
