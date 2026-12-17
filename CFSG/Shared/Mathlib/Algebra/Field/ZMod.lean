module

public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Basic

namespace CFSG.QuasithinUnique.Setup.Family
variable {E : Type*} [AddCommMonoid E] [Module (ZMod 2) E]

public theorem add_self_eq_zero_of_zmod_two (x : E) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

end CFSG.QuasithinUnique.Setup.Family

namespace CFSG.LargeExtraspecial.A2Mod

public theorem zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact .inl rfl
  · exact .inr rfl

end CFSG.LargeExtraspecial.A2Mod

namespace CFSG

public theorem zmod_two_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a; decide

end CFSG

namespace CFSG.StandardType.E6Dep

public lemma zmod_three_self : ∀ x : ZMod 3, x + (x + x) = 0 := by
  decide +kernel

end CFSG.StandardType.E6Dep

namespace CFSG
variable {G : Type*} [Group G] {s : G}

public theorem pow_val_add_two (hs : s ^ 2 = 1) (j l : ZMod 2) :
    s ^ (j + l).val = s ^ j.val * s ^ l.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hs, pow_add]

end CFSG

namespace CFSG

public theorem A2_add_self : ∀ a : Fin 4 → ZMod 2, a + a = 0 := by decide

end CFSG

namespace CFSG.Quasithin.D35Chk

public theorem ite_xor_zmod (x y : Bool) :
    (if (x ^^ y) = true then (1 : ZMod 2) else 0) =
      (if x = true then 1 else 0) + (if y = true then 1 else 0) := by
  cases x <;> cases y <;> decide

end CFSG.Quasithin.D35Chk

namespace CFSG

public theorem add_self_V {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (w : V) : w + w = 0 := by
  rw [← two_smul (ZMod 2) w, show (2 : ZMod 2) = 0 from rfl, zero_smul]

end CFSG

namespace CFSG.KC.M3BF

public theorem cast_mod3 (n : ℕ) : (((n % 3 : ℕ)) : ZMod 3) = (n : ZMod 3) := ZMod.natCast_mod n 3

end CFSG.KC.M3BF

namespace CFSG.ComponentClassification.HSFLit.KD8c

public theorem z2_cube : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 3 = Multiplicative.ofAdd 1 := by decide

end CFSG.ComponentClassification.HSFLit.KD8c

namespace CFSG

public theorem zmod2_eq_one : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide

end CFSG

namespace CFSG

public theorem zmod2_add_self_self : ∀ a b : ZMod 2, a + b + b = a := by decide

end CFSG

namespace CFSG

public theorem zmod2_self : ∀ a : ZMod 2, a = a + a → a = 0 := by decide

end CFSG

namespace CFSG

public theorem ofAdd_one_ne_one : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide

end CFSG

namespace CFSG.ComponentClassification.RankTwoAltFive
open scoped commutatorElement
variable {M : Type*} [Group M]

public theorem pow_val_add {u : M} (hu : u ^ 3 = 1) (a b : ZMod 3) :
    u ^ a.val * u ^ b.val = u ^ (a + b).val := by
  rw [← pow_add, ZMod.val_add, pow_eq_pow_mod _ hu]

end CFSG.ComponentClassification.RankTwoAltFive

namespace CFSG

public theorem val_add_add : ∀ a b : ZMod 2, (a + b).val + 2 * (a * b).val = a.val + b.val := by
  decide

end CFSG

namespace CFSG.StandardType.FF81.CentE6

public lemma add_add_self (a b : ZMod 2) : a + b + a = b := by
  rw [add_comm a b, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end CFSG.StandardType.FF81.CentE6

namespace CFSG.ClassicalInvolution.Q3.Sec13.Polar

public theorem polar_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

end CFSG.ClassicalInvolution.Q3.Sec13.Polar

namespace CFSG.ClassicalInvolution.Q3.Sec13.Polar

public theorem polar_zmod2_ne_one : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide

end CFSG.ClassicalInvolution.Q3.Sec13.Polar

namespace CFSG

public theorem eq_zero_of_ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 := by
  revert a
  decide

end CFSG

namespace CFSG

public theorem zmod_three_add_self : ∀ a : ZMod 3, a + a + a = 0 := by decide

end CFSG

namespace CFSG
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

public theorem eq_of_add_eq_zero_V {a b : V} (h : a + b = 0) : a = b :=
  (eq_neg_of_add_eq_zero_left h).trans (ZModModule.neg_eq_self b)

end CFSG

namespace CFSG

public theorem ite_eq_one (x : ZMod 2) : (if x = 1 then (1 : ZMod 2) else 0) = x := by
  fin_cases x <;> rfl

end CFSG

namespace CFSG

public theorem zmod3_sq_eq_one : ∀ x : ZMod 3, x ≠ 0 → x * x = 1 := by decide

end CFSG

namespace CFSG

public theorem add_self_v (v : Fin 3 → ZMod 2) : v + v = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize v i = a
  revert a
  decide

end CFSG

namespace CFSG

public theorem qv_add_self (v : ZMod 2 × ZMod 2) : v + v = 0 := by
  revert v
  decide

end CFSG

namespace CFSG.RankThree.PartTwo.Sec21.FF79.S3

public theorem zmod3_cases (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  revert k; decide

end CFSG.RankThree.PartTwo.Sec21.FF79.S3

namespace CFSG

public theorem ofAdd_one_mul_self : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
  decide

end CFSG

namespace CFSG

public theorem inv_add_self_fin {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (v i)

end CFSG

namespace CFSG.GF2Type.Smith1979.GammaU.StepA

public theorem ite_inj {b b' : Bool} (h : (if b then (1 : ZMod 2) else 0) = if b' then 1 else 0) :
    b = b' := by
  cases b <;> cases b' <;> first | rfl | exact absurd h (by decide)

end CFSG.GF2Type.Smith1979.GammaU.StepA

namespace CFSG.ClassicalInvolution.Q3.Sec13.Polar.Cfg9

public theorem p8b_add_eq_self : ∀ d f : ZMod 2, d = d + f → f = 0 := by decide

end CFSG.ClassicalInvolution.Q3.Sec13.Polar.Cfg9

namespace CFSG
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem nsmul_odd {p : ℕ} (hp : Odd p) (v : V) : p • v = v := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_eq_one_iff_odd.2 hp, one_smul]

end CFSG

namespace CFSG
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
public theorem sub_V (x y : V) : x - y = x + y := ZModModule.sub_eq_add x y

end CFSG

namespace CFSG

public theorem e_sub {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (v w : W) : v - w = v + w := by
  have hneg : -w = w := by
    rw [neg_eq_iff_add_eq_zero]
    have h2 : w + w = 0 := by
      have h : (1 + 1 : ZMod 2) • w = 0 := by
        rw [show (1 + 1 : ZMod 2) = 0 from by decide, zero_smul]
      rwa [add_smul, one_smul] at h
    exact h2
  rw [sub_eq_add_neg, hneg]

end CFSG

namespace CFSG

public theorem odd_nsmul_eq_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {n : ℕ} (hn : Odd n)
    (x : M) : n • x = x := by
  obtain ⟨k, rfl⟩ := hn
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
  have h1 : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    push_cast
    rw [h2, zero_mul, zero_add]
  rw [h1, one_smul]

end CFSG

namespace CFSG.Quasithin.Vol2.Ch10.SecD.C10P06

public theorem zmod_two_add_eq {x y z w : ZMod 2} (h : x + y = z + w) : x + z = y + w := by
  revert x y z w
  decide

end CFSG.Quasithin.Vol2.Ch10.SecD.C10P06

namespace CFSG

public lemma zmod3_one_ne_zero : (1 : ZMod 3) ≠ 0 := by decide

end CFSG

namespace CFSG.Glauberman

public theorem zmod_neg_one_ne_one {p : ℕ} [Fact p.Prime]
    (hpodd : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  have htwo : (2 : ZMod p) ≠ 0 :=
    CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_two hpodd
  intro h
  apply htwo
  calc
    (2 : ZMod p) = 1 + 1 := by norm_num
    _ = 1 + -1 := by rw [h]
    _ = 0 := add_neg_cancel 1

end CFSG.Glauberman

namespace CFSG.Quasithin.D35Chk

public theorem ite_and_zmod (x y : Bool) :
    (if (x && y) = true then (1 : ZMod 2) else 0) =
      (if x = true then 1 else 0) * (if y = true then 1 else 0) := by
  cases x <;> cases y <;> decide

end CFSG.Quasithin.D35Chk
