module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Ring.Defs

namespace CFSG

public theorem mul_mul_self_eq_one {G : Type*} [Group G] {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    (hxy : x * y = y * x) : x * y * (x * y) = 1 := by
  have h2 : x * y * x = y := by rw [hxy, mul_assoc, hx, mul_one]
  rw [← mul_assoc, h2, hy]

end CFSG

namespace CFSG

public theorem pow_two_eq_inv {K : Type*} [Group K] {x : K} (h : x ^ 3 = 1) : x ^ 2 = x⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h)

end CFSG

namespace CFSG

public theorem zpow_sq_eq {G : Type*} [Group G] {a : G} (ha : a ^ 2 = 1) (n : ℤ) :
    a ^ n = 1 ∨ a ^ n = a := by
  rw [zpow_eq_zpow_emod n (n := 2) (by exact_mod_cast ha)]
  rcases Int.emod_two_eq_zero_or_one n with h | h <;> rw [h]
  · exact Or.inl (zpow_zero a)
  · exact Or.inr (zpow_one a)

end CFSG

namespace CFSG.GH74.GLS.Stage1.Thm6.Sec12b
variable {G : Type*} [Group G]

public theorem conj_inj (f : G) {u v : G} (h : f * u * f⁻¹ = f * v * f⁻¹) : u = v := by
  have := congrArg (fun t => f⁻¹ * t * f) h
  simpa [mul_assoc] using this

end CFSG.GH74.GLS.Stage1.Thm6.Sec12b

namespace CFSG
variable {X : Type*} [Group X] {a : X} {b : X}

public theorem dihedral_conj (ha : a * a = 1) (hb : b * b = 1) : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
  rw [inv_eq_of_mul_eq_one_right ha, mul_inv_rev, inv_eq_of_mul_eq_one_right ha,
    inv_eq_of_mul_eq_one_right hb, ← mul_assoc, ha, one_mul]

end CFSG

namespace CFSG
variable {G : Type} [Group G]

public theorem fzrAux_conj3 (g a b c : G) :
    g * (a * b * c) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) * (g * c * g⁻¹) := by
  simp only [mul_assoc, inv_mul_cancel_left]

end CFSG

namespace CFSG.CGT.Timmesfeld75
variable {G : Type*} [Group G] {x : G} {y : G}

public theorem right_invol_inverts (hx : x * x = 1) (hy : y * y = 1) :
    y * (x * y) * y⁻¹ = (x * y)⁻¹ := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hx, inv_eq_of_mul_eq_one_right hy]
  simp only [mul_assoc, hy, mul_one]

end CFSG.CGT.Timmesfeld75

namespace CFSG
variable {G : Type*} [Group G] {a : G} {b : G}

public theorem mul_mul_cancel_of_mul_self (ha : a * a = 1) : a * (a * b) = b := by rw [← mul_assoc, ha, one_mul]

end CFSG

namespace CFSG.StandardType.TableBSymp

public theorem map_conj {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    f x * f y * (f x)⁻¹ = f (x * y * x⁻¹) := by
  simp only [map_mul, map_inv]

end CFSG.StandardType.TableBSymp

namespace CFSG.ComponentClassification.AS76b.Sec5
variable {V : Type} [AddCommGroup V]

public theorem eq_of_add_eq_zero (two : ∀ v : V, v + v = 0) {a b : V} (h : a + b = 0) : a = b := by
  rw [eq_neg_of_add_eq_zero_left h, neg_eq_of_add_eq_zero_left (two b)]

end CFSG.ComponentClassification.AS76b.Sec5

namespace CFSG.HardMathSupport.Timmesfeld.DFour
variable {A : Type*} [CommRing A] {c : A} (hc : 3 * c = 1)

omit hc in
public theorem cube_mul_sq {g h : A} (hg : g ^ 3 = 1) (hh : h ^ 3 = 1) : (g * h ^ 2) ^ 3 = 1 := by
  rw [mul_pow, hg, ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hh, one_pow, one_mul]

end CFSG.HardMathSupport.Timmesfeld.DFour

namespace CFSG.Quasithin.SzN31
variable {Bh : Type*} [Group Bh]

public theorem comm_of_sq_eq_one (hB : ∀ b : Bh, b * b = 1) (b c : Bh) : b * c = c * b := by
  have h := hB (b * c)
  calc b * c = (b * c)⁻¹ := (eq_inv_of_mul_eq_one_left h)
    _ = c⁻¹ * b⁻¹ := mul_inv_rev b c
    _ = c * b := by rw [inv_eq_of_mul_eq_one_right (hB c), inv_eq_of_mul_eq_one_right (hB b)]

end CFSG.Quasithin.SzN31

namespace CFSG.Fischer
variable {X : Type} [Group X]

public theorem conj_injective (g : X) : Function.Injective fun a : X => g * a * g⁻¹ := fun a b h => by
  simpa using h

end CFSG.Fischer

namespace CFSG

public theorem inv_self_of_sq {W : Type*} [Group W] {w : W} (hw : w ^ 2 = 1) : w⁻¹ = w :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_two, hw])

end CFSG

namespace CFSG.GH74.QTGen4.Recog.G23.P7.VL
variable {G : Type} [Group G]

public theorem inv_eq_mul_self {a : G} (ha : a ^ 3 = 1) : a⁻¹ = a * a :=
  inv_eq_of_mul_eq_one_right (by rw [← ha]; simp [pow_succ, mul_assoc])

end CFSG.GH74.QTGen4.Recog.G23.P7.VL

namespace CFSG.Quasithin.F53Mod
variable {W : Type*} [CommGroup W]

public theorem inv_eq_self_of_sq (hsq : ∀ w : W, w * w = 1) (x : W) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (hsq x)

end CFSG.Quasithin.F53Mod

namespace CFSG

public theorem mul_eq_one_imp {G : Type*} [Group G] {a b : G} (hb : b * b = 1) (h : a * b = 1) :
    a = b := by
  calc a = a * b * b := by rw [mul_assoc, hb, mul_one]
    _ = b := by rw [h, one_mul]

end CFSG

namespace CFSG

public theorem braid_of_pow_three {G : Type*} [Group G] {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    (h : (x * y) ^ 3 = 1) : x * y * x = y * x * y := by
  have h1 : x * y * x * (y * x * y) = 1 := by
    rw [← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have h2 : (y * x * y)⁻¹ = y * x * y := by
    rw [mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_right hx, inv_eq_of_mul_eq_one_right hy,
      mul_assoc]
  exact (eq_inv_of_mul_eq_one_left h1).trans h2

end CFSG

namespace CFSG

public theorem mul_comm_of_sq {D : Type*} [Group D] {a b : D} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hab : (a * b) ^ 2 = 1) : a * b = b * a := by
  have hinv : ∀ z : D, z ^ 2 = 1 → z⁻¹ = z := fun z hz =>
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hz)
  calc a * b = (a * b)⁻¹ := (hinv _ hab).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [hinv b hb, hinv a ha]

end CFSG

namespace CFSG
variable {G : Type*} [Group G]

public theorem sq_of_comm {x y : G} (hx : x * x = 1) (hy : y * y = 1) (h : x * y = y * x) :
    (x * y) ^ 2 = 1 := by
  rw [pow_two, mul_assoc, ← mul_assoc y, ← h, mul_assoc, hy, mul_one, hx]

end CFSG

namespace CFSG

public theorem fzb_conj_mul {G : Type} [Group G] (S m T : G) :
    S * m * T * (S * m)⁻¹ = S * (m * T * m⁻¹) * S⁻¹ := by
  simp only [mul_inv_rev, mul_assoc]

end CFSG

namespace CFSG
variable {G : Type} [Group G]

public lemma s11s_ca_involutions_commute {s x : G} (hs : s * s = 1) (hx : x * x = 1)
    (h : (s * x) * (s * x) = 1) : x * s = s * x := by
  have hsx : (s * x)⁻¹ = s * x := inv_eq_of_mul_eq_one_right h
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hs, inv_eq_of_mul_eq_one_right hx] at hsx
  exact hsx

end CFSG
