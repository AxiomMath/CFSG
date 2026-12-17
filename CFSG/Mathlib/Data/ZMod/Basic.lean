module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum.Basic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.Prime

/-!
# Supplementary lemmas for `Mathlib.Data.ZMod.Basic`

Lemmas about notions from `Mathlib.Data.ZMod.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem intCast_val_cast {N : ℕ} [NeZero N] (i : ZMod N) : ((i.val : ℤ) : ZMod N) = i := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem ofAdd_eq_pow {n : ℕ} [NeZero n] (x : ZMod n) :
    Multiplicative.ofAdd x = Multiplicative.ofAdd (1 : ZMod n) ^ x.val := by
  rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]

theorem pow_val_add_of_pow_eq_one {M : Type*} [Monoid M] {p : ℕ} [NeZero p] {g : M}
    (hg : g ^ p = 1) (a b : ZMod p) : g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hg, pow_add]

theorem sum_val_bit : ∀ d : Fin 6 → ZMod 2, ∀ r : Fin 6,
    ((∑ r' : Fin 6, (d r').val * 2 ^ (r' : ℕ)) >>> (r : ℕ)) &&& 1 = (d r).val := by
  decide +kernel

theorem val_lt_three (x : ZMod 3) : x.val < 3 := ZMod.val_lt x

theorem val_one_five : (1 : ZMod 5).val = 1 := rfl

theorem zmod2_val_le_one (a : ZMod 2) : a.val ≤ 1 := by
  have := ZMod.val_lt a
  omega

theorem zval_lt (x : ZMod 2) : x.val < 2 := ZMod.val_lt x

section

open Subgroup
variable {T : Type*} [Group T] {k : ℕ} [NeZero k] {w : T}

end

section

open Subgroup
variable {X : Type*} [Group X]

theorem t2H_dih_pow_val_add {y : X} {n : ℕ} [NeZero n] (hy : y ^ n = 1) (a b : ZMod n) :
    y ^ (a + b).val = y ^ a.val * y ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hy, pow_add]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G] {x : G}

theorem pow_val_eq (h4 : x ^ 4 = 1) (i : ZMod 4) (m : ℤ) (hm : (m : ZMod 4) = i) :
    x ^ i.val = x ^ m := by
  have h4' : x ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, h4]
  rw [zpow_eq_zpow_emod m h4', ← hm, ← zpow_natCast]
  congr 1
  exact ZMod.val_intCast m

end

section

open scoped commutatorElement IsMulCommutative
variable {Q : Type*} [Group Q] {z : Q}

theorem zpow_val_inj (hz1 : z ≠ 1) {d d' : ZMod 2} (h : z ^ d.val = z ^ d'.val) : d = d' := by
  have key : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases key d with rfl | rfl <;> rcases key d' with rfl | rfl
  · rfl
  · exfalso
    rw [ZMod.val_zero, h1, pow_zero, pow_one] at h
    exact hz1 h.symm
  · exfalso
    rw [ZMod.val_zero, h1, pow_zero, pow_one] at h
    exact hz1 h
  · rfl

end

section

variable {G : Type*} [Group G] {x : G}

theorem pow_val_add_four (hx4 : x ^ 4 = 1) (i j : ZMod 4) :
    x ^ (i + j).val = x ^ i.val * x ^ j.val := by
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ hx4]

end

section

variable {H : Type*} [Group H] {m : ℕ} [NeZero m] {x : H}

theorem val_add_pow (hx : x ^ (2 * m) = 1) (i j : ZMod (2 * m)) :
    x ^ (i + j).val = x ^ i.val * x ^ j.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

end

section

theorem a8tn_zmod_two_pow_val (e : ZMod 3) :
    ((2 : ZMod 7) ^ e.val).val = 2 ^ e.val := by
  fin_cases e <;> decide

theorem five_mul_inv_cancel {x : ZMod 5} (h : x ≠ 0) : x * x⁻¹ = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact mul_inv_cancel₀ h

theorem mulSingle_ofAdd_eq_pow {p k : ℕ} [NeZero p] (i : Fin k) (c : ZMod p) :
    (Pi.mulSingle i (Multiplicative.ofAdd c) : Fin k → Multiplicative (ZMod p)) =
      Pi.mulSingle i (Multiplicative.ofAdd 1) ^ c.val := by
  rw [← Pi.mulSingle_pow, ← ofAdd_nsmul]
  congr 1
  congr 1
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem natCast_eq_of_val {m : ℕ} [NeZero m] {n : ℕ} {z : ZMod m} (h : n = z.val) :
    (n : ZMod m) = z := by
  rw [h, ZMod.natCast_zmod_val]

lemma pow_val_add_eq' {D : Type*} [Group D] [Finite D] {ρ : D} {n : ℕ}
    (hn : orderOf ρ = n) (i j : ZMod n) : ρ ^ ((i + j).val) = ρ ^ i.val * ρ ^ j.val := by
  have : NeZero n := ⟨by rw [← hn]; exact (orderOf_pos ρ).ne'⟩
  have hcong : (i.val + j.val) % n ≡ i.val + j.val [MOD n] :=
    Nat.mod_modEq (i.val + j.val) n
  have hx : ρ ^ n = 1 := by rw [← hn]; exact pow_orderOf_eq_one ρ
  calc
    ρ ^ ((i + j).val) = ρ ^ ((i.val + j.val) % n) := by
      rw [ZMod.val_add (n := n) i j]
    _ = ρ ^ (i.val + j.val) := pow_eq_pow_of_modEq hcong hx
    _ = ρ ^ i.val * ρ ^ j.val := by rw [pow_add]

theorem pow_val_add_zmod {G : Type*} [Group G] {r : ℕ} [NeZero r] {g : G}
    (hg : orderOf g = r) (x y : ZMod r) : g ^ (x + y).val = g ^ x.val * g ^ y.val := by
  have key := pow_mod_orderOf g (x.val + y.val)
  rw [hg] at key
  rw [ZMod.val_add, key, pow_add]

lemma pow_val_sub_zpow' {D : Type*} [Group D] [Finite D] {ρ : D} {n : ℕ}
    (hn : orderOf ρ = n) (i j : ZMod n) :
    ρ ^ ((j - i).val) = ρ ^ ((j.val : ℤ) - (i.val : ℤ)) := by
  have : NeZero n := ⟨by rw [← hn]; exact (orderOf_pos ρ).ne'⟩
  have hji : (i + (j - i) : ZMod n) = j := by
    simp [sub_eq_add_neg]
  have hval : j.val = (i.val + (j - i).val) % n := by
    calc
      j.val = (i + (j - i) : ZMod n).val := by rw [hji]
      _ = (i.val + (j - i).val) % n := ZMod.val_add (n := n) i (j - i)
  have hcong : j.val ≡ i.val + (j - i).val [MOD n] := by
    rw [hval]
    exact Nat.mod_modEq _ _
  have hx : ρ ^ n = 1 := by rw [← hn]; exact pow_orderOf_eq_one ρ
  have hp : ρ ^ j.val = ρ ^ i.val * ρ ^ ((j - i).val) := by
    calc
      ρ ^ j.val = ρ ^ (i.val + (j - i).val) := pow_eq_pow_of_modEq hcong hx
      _ = ρ ^ i.val * ρ ^ ((j - i).val) := by rw [pow_add]
  calc
    ρ ^ ((j - i).val) = (ρ ^ i.val)⁻¹ * ρ ^ j.val := by rw [hp]; group
    _ = ρ ^ (-(i.val : ℤ)) * ρ ^ (j.val : ℤ) := by
      rw [← zpow_natCast (a := ρ) (n := i.val),
        ← zpow_neg (a := ρ) (n := (i.val : ℤ)),
        ← zpow_natCast (a := ρ) (n := j.val)]
    _ = ρ ^ ((j.val : ℤ) - (i.val : ℤ)) := by
      rw [← zpow_add]
      congr 1
      ring

lemma pow_val_sub_zpow_four {G : Type*} [Group G] {ρ : G} (hρ4 : ρ ^ 4 = 1)
    (i j : ZMod 4) : ρ ^ ((j - i).val) = ρ ^ ((j.val : ℤ) - (i.val : ℤ)) := by
  have hji : (i + (j - i) : ZMod 4) = j := by simp [sub_eq_add_neg]
  have hval : j.val = (i.val + (j - i).val) % 4 := by
    calc
      j.val = (i + (j - i) : ZMod 4).val := by rw [hji]
      _ = (i.val + (j - i).val) % 4 := ZMod.val_add (n := 4) i (j - i)
  have hcong : j.val ≡ i.val + (j - i).val [MOD 4] := by
    rw [hval]
    exact Nat.mod_modEq _ _
  have hp : ρ ^ j.val = ρ ^ i.val * ρ ^ ((j - i).val) := by
    calc
      ρ ^ j.val = ρ ^ (i.val + (j - i).val) := pow_eq_pow_of_modEq hcong hρ4
      _ = ρ ^ i.val * ρ ^ ((j - i).val) := by rw [pow_add]
  calc
    ρ ^ ((j - i).val) = (ρ ^ i.val)⁻¹ * ρ ^ j.val := by rw [hp]; group
    _ = ρ ^ (-(i.val : ℤ)) * ρ ^ (j.val : ℤ) := by
          rw [← zpow_natCast (a := ρ) (n := i.val), ← zpow_neg (a := ρ) (n := (i.val : ℤ)),
            ← zpow_natCast (a := ρ) (n := j.val)]
    _ = ρ ^ ((j.val : ℤ) - (i.val : ℤ)) := by
          rw [← zpow_add]
          exact congrArg (fun e : ℤ => ρ ^ e) (by ring)

theorem q8d8_closure_top {S : Type} [Group S] {x y u v z : S}
    (hzK : z ∈ Subgroup.closure ({x, y, u, v} : Set S))
    (hZ : ∀ w ∈ Subgroup.center S, w = 1 ∨ w = z)
    (hbij : Function.Bijective (fun c : Fin 4 → ZMod 2 =>
      ((x ^ (c 0).val * y ^ (c 1).val * u ^ (c 2).val * v ^ (c 3).val : S) :
        S ⧸ Subgroup.center S))) :
    Subgroup.closure ({x, y, u, v} : Set S) = ⊤ := by
  set K := Subgroup.closure ({x, y, u, v} : Set S)
  have hxK : x ∈ K := Subgroup.subset_closure (by simp)
  have hyK : y ∈ K := Subgroup.subset_closure (by simp)
  have huK : u ∈ K := Subgroup.subset_closure (by simp)
  have hvK : v ∈ K := Subgroup.subset_closure (by simp)
  rw [eq_top_iff]
  intro s _
  obtain ⟨c, hc⟩ := hbij.2 (s : S ⧸ Subgroup.center S)
  set p := x ^ (c 0).val * y ^ (c 1).val * u ^ (c 2).val * v ^ (c 3).val
  have hpK : p ∈ K := mul_mem (mul_mem (mul_mem (pow_mem hxK _) (pow_mem hyK _))
    (pow_mem huK _)) (pow_mem hvK _)
  have hw : p⁻¹ * s ∈ Subgroup.center S := QuotientGroup.eq.mp hc
  have hs : s = p * (p⁻¹ * s) := by group
  rw [hs]
  refine mul_mem hpK ?_
  rcases hZ _ hw with h | h
  · rw [h]
    exact one_mem _
  · rw [h]
    exact hzK

theorem q8d8_pow_val_eq_one {W : Type} [Group W] {x z : W} (hzz : z * z = 1)
    (hz1 : z ≠ 1) (hx : x * x = z) {k : ZMod 4} (hk : x ^ k.val = 1) : k = 0 := by
  have hx4 : x ^ 4 = 1 := by
    rw [show x ^ 4 = (x * x) * (x * x) by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq], hx, hzz]
  have hx2 : x ^ 2 ≠ 1 := by rw [sq, hx]; exact hz1
  have hord : orderOf x = 4 := by
    have h := orderOf_eq_prime_pow (p := 2) (n := 1) (x := x) (by simpa using hx2)
      (by simpa using hx4)
    simpa using h
  have hdvd : orderOf x ∣ k.val := orderOf_dvd_of_pow_eq_one hk
  rw [hord] at hdvd
  exact (ZMod.val_eq_zero k).1 (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt k))

theorem s16h_dc_pow_val_add {X : Type*} [Group X] {p : ℕ} (hp : p.Prime) {x : X}
    (hx : x ^ p = 1) (a b : ZMod p) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmod : (a + b).val ≡ a.val + b.val [MOD p] := by
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _
  have hdvd : orderOf x ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hx
  calc x ^ (a + b).val = x ^ (a.val + b.val) := pow_eq_pow_iff_modEq.mpr (hmod.of_dvd hdvd)
    _ = x ^ a.val * x ^ b.val := pow_add x a.val b.val

theorem v1_4 : (1 : ZMod 4).val = 1 := rfl

theorem val_one_seven : (1 : ZMod 7).val = 1 := by decide

lemma val_zmod2 (a : ZMod 2) : a.val = 0 ∨ a.val = 1 := by
  fin_cases a <;> decide

theorem val_zmod4_zero : (0 : ZMod 4).val = 0 := rfl

theorem zmod_smul_eq_val {q : ℕ} [NeZero q] {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    (c : ZMod q) (x : V) : c • x = c.val • x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  exact Nat.cast_smul_eq_nsmul (ZMod q) c.val x

section

variable {G : Type*} [Group G] {s : G}

end

section

variable {Γ : Type*} [Group Γ]

end

end

end CFSG

end

namespace CFSG.CGT.Timmesfeld75
variable {Y : Type*} [Group Y]

public theorem _root_.CFSG.GH74.GLS.Stage4.Rest.t2H_dih_pow_val_sub {w : Y} {n : ℕ} [NeZero n] (hw : w ^ n = 1) (i j : ZMod n) :
    w ^ (j - i).val = w ^ (-i).val * w ^ j.val := by
  rw [← t2H_dih_pow_val_add hw, neg_add_eq_sub]

end CFSG.CGT.Timmesfeld75

namespace CFSG.Semidihedral.Principal
open scoped BigOperators Classical
variable {G : Type*} [Monoid G] {M : ℕ} [NeZero M]

public theorem pow_val_sub_mul_of_pow_eq_one {c : G} (hc : c ^ M = 1) (x y : ZMod M) :
    c ^ (y - x).val * c ^ x.val = c ^ y.val := by
  rw [← pow_val_add_of_pow_eq_one hc, sub_add_cancel]

end CFSG.Semidihedral.Principal

namespace CFSG.GH74.Uniqueness.Section15GL32
variable {E : Type*} [Group E]

public theorem _root_.CFSG.LocalAnalysis.ComponentInitial.BinarySymplecticSix.Degree64.EpsOne.PtF1.pow_val_neg_four {a : E} (ha : a ^ 4 = 1) (i : ZMod 4) : a ^ (-i).val = (a ^ i.val)⁻¹ := by
  have h := pow_val_add_four ha (-i) i
  rw [neg_add_cancel, ZMod.val_zero, pow_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

end CFSG.GH74.Uniqueness.Section15GL32

namespace CFSG.EvenSporadicStandard.RuStd.S2
variable {G : Type*} [Group G] {n : ℕ} [NeZero n]

public theorem val_neg_pow {i : G} (hi : i ^ (2 * n) = 1) (k : ZMod (2 * n)) :
    i ^ (-k).val = (i ^ k.val)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← val_add_pow hi, add_neg_cancel, ZMod.val_zero, pow_zero]

end CFSG.EvenSporadicStandard.RuStd.S2

namespace CFSG.Quasithin.H13.J4
variable {G : Type*} [Group G]

public theorem _root_.CFSG.OddStandard.SmallF3.HarrisU33.map_mul_sr_four {ρ σ : G} (hx : ρ ^ 4 = 1) (i j : ZMod 4) :
    σ * ρ ^ (i + j).val = (σ * ρ ^ i.val) * ρ ^ j.val := by
  rw [pow_val_add_four hx i j, mul_assoc]

end CFSG.Quasithin.H13.J4

namespace CFSG.Quasithin.H13.J4
variable {G : Type*} [Group G]

public theorem rel_zpow_mul {ρ σ : G} (hrel : σ * ρ * σ⁻¹ = ρ⁻¹) (t : ℕ) :
    σ * ρ ^ t = ρ ^ (-(t : ℤ)) * σ := by
  induction t with
  | zero => simp
  | succ t ih =>
      have h' : σ * ρ = ρ⁻¹ * σ := by
        simpa [mul_assoc] using congrArg (fun x : G => x * σ) hrel
      calc
        σ * ρ ^ (t + 1) = σ * (ρ ^ t * ρ) := by rw [pow_succ]
        _ = (σ * ρ ^ t) * ρ := by rw [mul_assoc]
        _ = (ρ ^ (-(t : ℤ)) * σ) * ρ := by rw [ih]
        _ = ρ ^ (-(t : ℤ)) * (σ * ρ) := by rw [mul_assoc]
        _ = ρ ^ (-(t : ℤ)) * (ρ⁻¹ * σ) := by rw [h']
        _ = (ρ ^ (-(t : ℤ)) * ρ⁻¹) * σ := by rw [mul_assoc]
        _ = ρ ^ (-((t + 1 : ℕ) : ℤ)) * σ := by
              rw [← zpow_neg_one ρ, ← zpow_add]
              exact congrArg (fun e : ℤ => ρ ^ e * σ) (by omega)

end CFSG.Quasithin.H13.J4

namespace CFSG.OddStandard.SmallF3.HarrisU33

public lemma zpow_mul_rel {G : Type*} [Group G] {ρ σ : G}
    (hσ2 : σ ^ 2 = 1) (hrel : σ * ρ * σ⁻¹ = ρ⁻¹) (t : ℕ) :
    ρ ^ t * σ = σ * ρ ^ (-(t : ℤ)) := by
  have h1 := Quasithin.H13.J4.rel_zpow_mul (ρ := ρ) (σ := σ) hrel t
  have hstep : ρ ^ t = σ * ρ ^ (-(t : ℤ)) * σ := by
    calc
      ρ ^ t = (σ * σ) * ρ ^ t := by rw [← pow_two, hσ2, one_mul]
      _ = σ * (σ * ρ ^ t) := by rw [mul_assoc]
      _ = σ * (ρ ^ (-(t : ℤ)) * σ) := by rw [h1]
      _ = σ * ρ ^ (-(t : ℤ)) * σ := by rw [mul_assoc]
  calc
    ρ ^ t * σ = (σ * ρ ^ (-(t : ℤ)) * σ) * σ := by rw [hstep]
    _ = σ * ρ ^ (-(t : ℤ)) := by
          calc
            (σ * ρ ^ (-(t : ℤ)) * σ) * σ = σ * ρ ^ (-(t : ℤ)) * (σ * σ) := by group
            _ = σ * ρ ^ (-(t : ℤ)) * (σ ^ 2) := by rw [← pow_two]
            _ = σ * ρ ^ (-(t : ℤ)) := by rw [hσ2, mul_one]

end CFSG.OddStandard.SmallF3.HarrisU33
