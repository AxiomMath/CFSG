module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

public section

namespace CFSG.Quasithin

namespace G6

abbrev PermMod (n : ℕ) : Type := Multiplicative (Fin n → ZMod 2)

@[expose] def permAct (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (PermMod n) where
  toFun σ :=
    { toFun := fun x => Multiplicative.ofAdd (fun i => Multiplicative.toAdd x (σ⁻¹ i))
      invFun := fun x => Multiplicative.ofAdd (fun i => Multiplicative.toAdd x (σ i))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        funext i
        simp }
  map_one' := by
    ext x i
    simp
  map_mul' := fun σ τ => by
    ext x i
    simp [mul_inv_rev]

theorem permAct_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : PermMod n) (i : Fin n) :
    Multiplicative.toAdd (permAct n σ x) i = Multiplicative.toAdd x (σ⁻¹ i) := rfl

@[expose] def coreMod (n : ℕ) : Subgroup (PermMod n) where
  carrier := {x | ∑ i, Multiplicative.toAdd x i = 0}
  one_mem' := by simp
  mul_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq, toAdd_mul, Pi.add_apply, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy, add_zero]
  inv_mem' := fun {x} hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp [hx]

theorem mem_coreMod {n : ℕ} {x : PermMod n} :
    x ∈ coreMod n ↔ ∑ i, Multiplicative.toAdd x i = 0 := Iff.rfl

theorem permAct_mem_coreMod {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : PermMod n}
    (hx : x ∈ coreMod n) : permAct n σ x ∈ coreMod n := by
  rw [mem_coreMod] at hx ⊢
  simp only [permAct_apply]
  rw [← hx]
  exact Equiv.sum_comp σ⁻¹ (fun i => Multiplicative.toAdd x i)

@[expose] def coreAct (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (coreMod n) where
  toFun σ :=
    { toFun := fun x => ⟨permAct n σ x, permAct_mem_coreMod σ x.2⟩
      invFun := fun x => ⟨permAct n σ⁻¹ x, permAct_mem_coreMod σ⁻¹ x.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        show permAct n σ⁻¹ (permAct n σ (x : PermMod n)) = x
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := fun x => by
        apply Subtype.ext
        show permAct n σ (permAct n σ⁻¹ (x : PermMod n)) = x
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      map_mul' := fun x y => by
        apply Subtype.ext
        simp }
  map_one' := by
    ext x
    simp
  map_mul' := fun σ τ => by
    ext x
    simp

theorem coreAct_coe (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : coreMod n) :
    ((coreAct n σ x : coreMod n) : PermMod n) = permAct n σ x := rfl

@[expose] def allOnes (n : ℕ) : PermMod n := Multiplicative.ofAdd (fun _ => (1 : ZMod 2))

@[expose] def natKer (n : ℕ) : Subgroup (coreMod n) :=
  (Subgroup.zpowers (allOnes n)).comap (coreMod n).subtype

variable {V : Type*} [CommGroup V]

@[expose] def IsSymModule (X : Subgroup (MulAut V)) (W : Subgroup V) (n : ℕ)
    (Z : Subgroup (coreMod n)) : Prop :=
  ∃ (θ : X ≃* Equiv.Perm (Fin n)) (β : coreMod n →* V),
    (∀ (x : X) (u : coreMod n), β (coreAct n (θ x) u) = (x : MulAut V) (β u)) ∧
      β.range = W ∧ β.ker = Z

@[expose] def IsSymNatural (X : Subgroup (MulAut V)) (W : Subgroup V) (n : ℕ) : Prop :=
  IsSymModule X W n (natKer n)

@[expose] def IsSymCore (X : Subgroup (MulAut V)) (W : Subgroup V) (n : ℕ) : Prop :=
  IsSymModule X W n ⊥

@[expose] def IsLnNatural (X : Subgroup (MulAut V)) (W : Subgroup V) (n : ℕ) : Prop :=
  Nonempty (X ≃* Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) ∧ Nat.card W = 2 ^ n ∧
    ∀ x ∈ X, (∀ w ∈ W, x w = w) → x = 1

end G6

end CFSG.Quasithin

end

namespace CFSG.Quasithin.AppendixH.H11

public theorem _root_.CFSG.ASVolI.ChH.ncc_z2_eq {a b : ZMod 2} (h : a + b = 0) : b = a := by
  revert a b
  decide

end CFSG.Quasithin.AppendixH.H11

namespace CFSG.Quasithin

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s1611e3_permAct_allOnes (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    G6.permAct n σ (G6.allOnes n) = G6.allOnes n := by
  apply Multiplicative.toAdd.injective
  funext i
  simp [G6.permAct_apply, G6.allOnes]

end CFSG.Quasithin

namespace CFSG.Quasithin.H13.Lem12St

open G6 in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s1614_permAct_allOnes {n : ℕ} (σ : Equiv.Perm (Fin n)) : permAct n σ (allOnes n) = allOnes n :=
  rfl

end CFSG.Quasithin.H13.Lem12St

namespace CFSG.Quasithin.ModC
open Equiv
open Equiv.Perm
open CFSG.Quasithin.G6
variable {n : ℕ}

public theorem permAct_inv_apply_self' (τ : Perm (Fin n)) (y : PermMod n) :
    permAct n τ (permAct n τ⁻¹ y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

end CFSG.Quasithin.ModC

namespace CFSG.Quasithin.H13.Prop329.Alt7

public theorem _root_.CFSG.Quasithin.H13.A7.toAdd_allOnes_zpow_seven (k : ℤ) (i : Fin 7) :
    Multiplicative.toAdd (G6.allOnes 7 ^ k) i = (k : ZMod 2) := by
  rw [toAdd_zpow]
  simp [G6.allOnes]

end CFSG.Quasithin.H13.Prop329.Alt7

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin

public theorem s15k_jp_core_card_three : Nat.card (G6.coreMod 3) = 4 := by
  show Nat.card {x : G6.PermMod 3 // ∑ i, Multiplicative.toAdd x i = 0} = 4
  rw [Nat.card_eq_fintype_card]
  decide +kernel

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.SmithC27

public theorem coreMod_inv_eq {n : ℕ} (x : ↥(G6.coreMod n)) : x⁻¹ = x := by
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  funext i
  show -(Multiplicative.toAdd (x : G6.PermMod n) i) = Multiplicative.toAdd (x : G6.PermMod n) i
  exact ZMod.neg_eq_self_mod_two _

end CFSG.Quasithin.SmithC27

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.Quasithin
variable {m : ℕ}

public theorem nrec_permAct_single (σ : Equiv.Perm (Fin m)) (a : Fin m) :
    G6.permAct m σ (Multiplicative.ofAdd (Pi.single a 1)) =
      Multiplicative.ofAdd (Pi.single (σ a) 1) := by
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  rw [G6.permAct_apply]
  simp [Pi.single_apply, Equiv.symm_apply_eq]

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.Quasithin.H13.VolI
open CFSG.Quasithin
open CFSG.Quasithin.G6
open Subgroup
open Equiv

public theorem allOnes_six_mem : allOnes 6 ∈ coreMod 6 := by
  rw [mem_coreMod]
  decide

end CFSG.Quasithin.H13.VolI

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.Quasithin

public theorem fx_mul_self {m : ℕ} (x : G6.PermMod m) : x * x = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp only [toAdd_mul, Pi.add_apply, toAdd_one, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero _

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.CGT.PushingUpLit.BHSSym
open CFSG.Quasithin
open CFSG.Quasithin.G6

public theorem coreMod_ext {m : ℕ} {v w : coreMod m}
    (h : ∀ k, Multiplicative.toAdd (v : PermMod m) k = Multiplicative.toAdd (w : PermMod m) k) :
    v = w := by
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  funext k
  exact h k

end CFSG.CGT.PushingUpLit.BHSSym

namespace CFSG.CGT.PushingUpLit.BHSSym
open CFSG.Quasithin
open CFSG.Quasithin.G6

public theorem toAdd_mul_coreMod {m : ℕ} (v w : coreMod m) (k : Fin m) :
    Multiplicative.toAdd ((v * w : coreMod m) : PermMod m) k =
      Multiplicative.toAdd (v : PermMod m) k + Multiplicative.toAdd (w : PermMod m) k := rfl

end CFSG.CGT.PushingUpLit.BHSSym

namespace CFSG.GH74.QTGen4.Ch7

open CFSG.Quasithin.G6 in
public theorem sq_permMod (n : ℕ) (x : PermMod n) : x * x = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp only [toAdd_mul, toAdd_one, Pi.add_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero _

end CFSG.GH74.QTGen4.Ch7

namespace CFSG.Quasithin.H13.VolI
open CFSG.Quasithin
open CFSG.Quasithin.G6
open Subgroup
open Equiv

public theorem allOnes_not_mem : allOnes 5 ∉ coreMod 5 := by
  rw [mem_coreMod]
  decide

end CFSG.Quasithin.H13.VolI

namespace CFSG.Quasithin.Vol2.Ch10.SecC

public theorem allOnes_ne : G6.allOnes 5 ≠ 1 := by decide

end CFSG.Quasithin.Vol2.Ch10.SecC

namespace CFSG.Quasithin.Vol2.Ch10.SecC

public theorem _root_.CFSG.Quasithin.H13.A5.allOnes5_sq : G6.allOnes 5 ^ 2 = 1 := by decide

end CFSG.Quasithin.Vol2.Ch10.SecC

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open scoped Matrix

public theorem permAct_apply_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : G6.PermMod n)
    (i : Fin n) :
    Multiplicative.toAdd (G6.permAct n σ x) i = Multiplicative.toAdd x (σ.symm i) :=
  G6.permAct_apply n σ x i

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.Quasithin
variable {k : ℕ}

public theorem nrec_card_coreMod (hk : 1 ≤ k) : Nat.card (G6.coreMod k) = 2 ^ (k - 1) := by
  let s : G6.PermMod k →* Multiplicative (ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd (∑ i, Multiplicative.toAdd x i)
      map_one' := by simp
      map_mul' := fun x y => by simp [Finset.sum_add_distrib] }
  have hker : s.ker = G6.coreMod k := by
    ext x
    rw [MonoidHom.mem_ker, G6.mem_coreMod]
    exact ofAdd_eq_one
  have hsurj : Function.Surjective s := by
    intro z
    refine ⟨Multiplicative.ofAdd (Pi.single ⟨0, hk⟩ (Multiplicative.toAdd z)), ?_⟩
    show Multiplicative.ofAdd (∑ i, Pi.single (⟨0, hk⟩ : Fin k) (Multiplicative.toAdd z) i) = z
    rw [Finset.sum_pi_single']
    simp
  have h1 : Nat.card s.ker * s.ker.index = Nat.card (G6.PermMod k) := Subgroup.card_mul_index _
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, hker] at h1
  have h2 : Nat.card (G6.PermMod k) = 2 ^ k := by
    rw [Nat.card_congr (Multiplicative.toAdd : G6.PermMod k ≃ (Fin k → ZMod 2)), Nat.card_fun,
      Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h3 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2), Nat.card_zmod]
  rw [h2, h3] at h1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ] at h1
  simpa using Nat.eq_of_mul_eq_mul_right (by norm_num) h1

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.GH74.QTGen4.Ch7
open CFSG.Quasithin
open scoped IsMulCommutative Matrix
open CFSG.Quasithin.G6

public theorem card_permMod (n : ℕ) : Nat.card (PermMod n) = 2 ^ n := by
  rw [Nat.card_congr (Multiplicative.toAdd : PermMod n ≃ (Fin n → ZMod 2)), Nat.card_fun,
    Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

end CFSG.GH74.QTGen4.Ch7

namespace CFSG.GH74.QTGen4.Leaves.Hyp126Vac
open CFSG.Quasithin
open scoped IsMulCommutative
open CFSG.Quasithin
open scoped IsMulCommutative

public theorem sq_eq_one_permMod {n : ℕ} (x : G6.PermMod n) : x ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp only [pow_two, toAdd_mul, Pi.add_apply, toAdd_one, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero _

end CFSG.GH74.QTGen4.Leaves.Hyp126Vac

namespace CFSG.Quasithin.H13.A6
open Equiv
open CFSG.Quasithin

public theorem _root_.CFSG.Quasithin.H13.U3.GC137.permAct_allOnes_eq (σ : Perm (Fin 6)) : G6.permAct 6 σ (G6.allOnes 6) = G6.allOnes 6 := by
  apply Multiplicative.toAdd.injective
  funext i
  rw [G6.permAct_apply]
  rfl

end CFSG.Quasithin.H13.A6

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public theorem s16e_eq_one_of_mem_zpowers_allOnes {n : ℕ} (hn : Odd n) {x : G6.PermMod n}
    (hx : x ∈ Subgroup.zpowers (G6.allOnes n)) (hc : x ∈ G6.coreMod n) : x = 1 := by
  obtain ⟨k, rfl⟩ := hx
  rw [G6.mem_coreMod] at hc
  have hcoord : ∀ i : Fin n, Multiplicative.toAdd (G6.allOnes n ^ k) i = (k : ZMod 2) := by
    intro i
    simp [G6.allOnes, toAdd_zpow]
  have hsum : (n : ZMod 2) * (k : ZMod 2) = 0 := by
    have h := hc
    rw [Finset.sum_congr rfl (fun i _ => hcoord i)] at h
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hk : (k : ZMod 2) = 0 := by
    rwa [hn.natCast_zmod_two, one_mul] at hsum
  apply Multiplicative.toAdd.injective
  funext i
  rw [hcoord i, hk]
  rfl

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.H13.S126L1a
open CFSG.Quasithin
open CFSG.Quasithin.G6
open Equiv
open scoped IsMulCommutative

public theorem allOnes_mem : (allOnes 8 : PermMod 8) ∈ coreMod 8 := by
  rw [mem_coreMod]
  decide

end CFSG.Quasithin.H13.S126L1a

namespace CFSG.Quasithin.Ch3z
open G6

public theorem allOnes_not_mem_core {n : ℕ} (hn : Odd n) : allOnes n ∉ coreMod n := by
  intro h
  rw [mem_coreMod] at h
  simp only [allOnes, toAdd_ofAdd] at h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  obtain ⟨k, rfl⟩ := hn
  have h1 : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rw [h1] at h
  exact one_ne_zero h

end CFSG.Quasithin.Ch3z

namespace CFSG.Quasithin.Vol2.Ch10.SecC
open CFSG.Quasithin.H13
open CFSG.Quasithin

public theorem allOnes_zpow {x : G6.PermMod 5} (hx : x ∈ Subgroup.zpowers (G6.allOnes 5)) :
    x = 1 ∨ x = G6.allOnes 5 := by
  classical
  have ho : orderOf (G6.allOnes 5) = 2 := orderOf_eq_prime A5.allOnes5_sq allOnes_ne
  rw [mem_zpowers_iff_mem_range_orderOf, ho] at hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at hi
  interval_cases i
  · left; exact pow_zero _
  · right; exact pow_one _

end CFSG.Quasithin.Vol2.Ch10.SecC

namespace CFSG.Quasithin.H13.Lem26A8
open CFSG.Quasithin
open Equiv

public theorem permAct_allOnes (σ : Perm (Fin 8)) : G6.permAct 8 σ (G6.allOnes 8) = G6.allOnes 8 :=
  rfl

end CFSG.Quasithin.H13.Lem26A8

namespace CFSG.RankThree.PartTwo.Sec19.SolEven.RSmall6
open Equiv
open Equiv.Perm

public theorem conj_mul_comm {π a b : Perm (Fin 6)} (h : a * b = b * a) :
    (π⁻¹ * a * π) * (π⁻¹ * b * π) = (π⁻¹ * b * π) * (π⁻¹ * a * π) :=
  calc (π⁻¹ * a * π) * (π⁻¹ * b * π) = π⁻¹ * (a * b) * π := by group
    _ = π⁻¹ * (b * a) * π := by rw [h]
    _ = (π⁻¹ * b * π) * (π⁻¹ * a * π) := by group

end CFSG.RankThree.PartTwo.Sec19.SolEven.RSmall6

namespace CFSG.RankThree.PartTwo.Sec19.SolEven.RSmall6
open Equiv
open Equiv.Perm

public theorem conj_ne_one {π τ : Perm (Fin 6)} (h : τ ≠ 1) : π⁻¹ * τ * π ≠ 1 := fun h' =>
  h (calc τ = π * (π⁻¹ * τ * π) * π⁻¹ := by group
    _ = 1 := by rw [h']; group)

end CFSG.RankThree.PartTwo.Sec19.SolEven.RSmall6

namespace CFSG.CGT.PushingUpLit.BHSSym
open CFSG.Quasithin
open CFSG.Quasithin.G6
open Equiv
open Equiv.Perm
variable {m : ℕ}

public theorem toAdd_coreAct (σ : Perm (Fin m)) (v : coreMod m) (k : Fin m) :
    Multiplicative.toAdd ((coreAct m σ v : coreMod m) : PermMod m) k =
      Multiplicative.toAdd (v : PermMod m) (σ⁻¹ k) := rfl

end CFSG.CGT.PushingUpLit.BHSSym

namespace CFSG.Quasithin.Ch3z
open G6

public theorem allOnes_sq (n : ℕ) : allOnes n * allOnes n = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp only [toAdd_mul, allOnes, toAdd_ofAdd, Pi.add_apply, toAdd_one, Pi.zero_apply]
  decide

end CFSG.Quasithin.Ch3z

namespace CFSG.Quasithin.H13.A6.L13825

public theorem mem_zpowers_allOnes {n : ℕ} {y : G6.PermMod n} :
    y ∈ Subgroup.zpowers (G6.allOnes n) ↔ y = 1 ∨ y = G6.allOnes n := by
  constructor
  · rintro ⟨k, rfl⟩
    have hk : ((k : ZMod 2) = 0) ∨ ((k : ZMod 2) = 1) := by
      generalize (k : ZMod 2) = c
      revert c
      decide
    rcases hk with hk | hk
    · left
      apply Multiplicative.toAdd.injective
      funext i
      simp only [toAdd_zpow, G6.allOnes, toAdd_ofAdd, Pi.smul_apply, zsmul_eq_mul, mul_one,
        toAdd_one, Pi.zero_apply]
      exact hk
    · right
      apply Multiplicative.toAdd.injective
      funext i
      simp only [toAdd_zpow, G6.allOnes, toAdd_ofAdd, Pi.smul_apply, zsmul_eq_mul, mul_one]
      exact hk
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

end CFSG.Quasithin.H13.A6.L13825

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Quasithin.G6

public theorem allOnes_sq (n : ℕ) : allOnes n ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp only [allOnes, toAdd_pow, toAdd_ofAdd, toAdd_one, Pi.smul_apply, Pi.zero_apply]
  decide

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.CGT.PushingUpLit.SYMB.Split5
variable {X : Type*} [CommGroup X]

public theorem pow_val_add (u : X) (hu : u * u = 1) (a b : ZMod 2) :
    u ^ (a + b).val = u ^ a.val * u ^ b.val := by
  have hmod : ∀ n : ℕ, u ^ (n % 2) = u ^ n := by
    intro n
    conv_rhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, sq, hu, one_pow, mul_one]
  rw [ZMod.val_add, hmod, pow_add]

end CFSG.CGT.PushingUpLit.SYMB.Split5
