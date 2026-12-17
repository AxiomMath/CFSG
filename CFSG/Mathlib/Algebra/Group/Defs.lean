module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Tactic.Group
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Defs`

Lemmas about notions from `Mathlib.Algebra.Group.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem aux_CenterD_comm_pow {G : Type*} [Group G] (a c d : G)
    (hac : a * c = c * a) (had : a * d = d * a) (hcd : c * d = d * c)
    (i j l i' j' l' : ℤ) :
    (a ^ i * c ^ j * d ^ l) * (a ^ i' * c ^ j' * d ^ l') =
      a ^ (i + i') * c ^ (j + j') * d ^ (l + l') := by
  have had' : Commute a d := had
  have hac' : Commute a c := hac
  have hcd' : Commute c d := hcd
  have h1 : Commute (d ^ l) (a ^ i') := had'.symm.zpow_zpow l i'
  have h2 : Commute (c ^ j) (a ^ i') := hac'.symm.zpow_zpow j i'
  have h3 : Commute (d ^ l) (c ^ j') := hcd'.symm.zpow_zpow l j'
  calc (a ^ i * c ^ j * d ^ l) * (a ^ i' * c ^ j' * d ^ l')
      = a ^ i * (c ^ j * (d ^ l * a ^ i')) * (c ^ j' * d ^ l') := by
        simp only [mul_assoc]
    _ = a ^ i * (c ^ j * (a ^ i' * d ^ l)) * (c ^ j' * d ^ l') := by
        rw [h1.eq]
    _ = a ^ i * ((c ^ j * a ^ i') * d ^ l) * (c ^ j' * d ^ l') := by
        simp only [mul_assoc]
    _ = a ^ i * ((a ^ i' * c ^ j) * d ^ l) * (c ^ j' * d ^ l') := by
        rw [h2.eq]
    _ = a ^ i * a ^ i' * c ^ j * (d ^ l * c ^ j') * d ^ l' := by
        simp only [mul_assoc]
    _ = a ^ i * a ^ i' * c ^ j * (c ^ j' * d ^ l) * d ^ l' := by
        rw [h3.eq]
    _ = a ^ (i + i') * c ^ (j + j') * d ^ (l + l') := by
        simp only [zpow_add, mul_assoc]

theorem aux_GrOmega_pow_three_mul {G : Type*} [Group G] (g : G) (α : ℤ) :
    g ^ (3 * α) = (g ^ 3) ^ α := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

theorem aux_LinesH_prod_form2 {G : Type*} [Group G] (x y : G) (hxy : x * y = y * x) (a b c d : ℤ) :
    x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ (a + c) * y ^ (b + d) := by
  have hc : Commute x y := hxy
  rw [((hc.zpow_zpow c b).symm).mul_mul_mul_comm, zpow_add, zpow_add]

theorem comm_mul_mul {G : Type*} [Group G] {z a b : G} (ha : z * a = a * z)
    (hb : z * b = b * z) : z * (a * b) = (a * b) * z := by
  rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]

theorem comm_of_isCyclic {X : Type*} [Group X] [IsCyclic X] (a b : X) : a * b = b * a :=
  (IsCyclic.commGroup (α := X)).mul_comm a b

theorem comm_of_isCyclic_group {X : Type} [Group X] (h : IsCyclic X) (x y : X) :
    x * y = y * x := by
  have : IsMulCommutative X := IsCyclic.isMulCommutative
  exact Std.Commutative.comm x y

theorem comm_rearr {G : Type*} [Group G] {a₀ a₁ a₂ b₀ b₁ b₂ : G} (h01 : b₀ * a₁ = a₁ * b₀)
    (h02 : b₀ * a₂ = a₂ * b₀) (h12 : b₁ * a₂ = a₂ * b₁) :
    a₀ * b₀ * (a₁ * b₁) * (a₂ * b₂) = a₀ * a₁ * a₂ * (b₀ * b₁ * b₂) := by
  calc a₀ * b₀ * (a₁ * b₁) * (a₂ * b₂) = a₀ * (b₀ * a₁) * (b₁ * a₂) * b₂ := by group
    _ = a₀ * (a₁ * b₀) * (a₂ * b₁) * b₂ := by rw [h01, h12]
    _ = a₀ * a₁ * (b₀ * a₂) * b₁ * b₂ := by group
    _ = a₀ * a₁ * (a₂ * b₀) * b₁ * b₂ := by rw [h02]
    _ = a₀ * a₁ * a₂ * (b₀ * b₁ * b₂) := by group

theorem comm_reorder_neg {G : Type*} [Group G] {a b c : G} (hac : Commute a c)
    (hbc : Commute b c) : c * a * b = a * b * c := by
  rw [← hac.eq, mul_assoc, ← hbc.eq, ← mul_assoc]

theorem conj_pow_of {K : Type*} [Group K] {h x y : K} (hxy : h * x = y * h) (n : ℕ) :
    h * x ^ n = y ^ n * h := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc h * x ^ (n + 1) = h * x ^ n * x := by rw [pow_succ, mul_assoc]
      _ = y ^ n * (h * x) := by rw [ih, mul_assoc]
      _ = y ^ n * (y * h) := by rw [hxy]
      _ = y ^ (n + 1) * h := by rw [pow_succ, mul_assoc]

theorem double_orbit_identity {M : Type*} [Group M] (a b c d : M)
    (hab : a * b = b * a) (had : a * d = d * a) (hbc : b * c = c * b) :
    a * b * (c * d) * (a * b) = a * c * a * (b * d * b) := by
  calc a * b * (c * d) * (a * b) = a * b * c * (d * a) * b := by group
    _ = a * b * c * (a * d) * b := by rw [← had]
    _ = a * (b * c) * a * d * b := by group
    _ = a * (c * b) * a * d * b := by rw [hbc]
    _ = a * c * (b * a) * d * b := by group
    _ = a * c * (a * b) * d * b := by rw [← hab]
    _ = a * c * a * (b * d * b) := by group

theorem exists_mul_ne_mul {X : Type*} [Group X] (h : ¬ IsMulCommutative X) :
    ∃ a b : X, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  exact h (isMulCommutative_iff.mpr hcon)

theorem mulComm_of_isCyclic {H : Type*} [Group H] (h : IsCyclic H) (a b : H) : a * b = b * a := by
  let := h.commGroup
  exact mul_comm a b

theorem mul_comm_mul_of_comm {G : Type*} [Group G] {c t u : G} (hcu : c * u = u * c)
    (htu : t * u = u * t) : c * t * u = u * (c * t) := by
  rw [mul_assoc, htu, ← mul_assoc, hcu, mul_assoc]

theorem mul_comm_rotate {G : Type*} [Group G] {a b c : G} (hab : Commute a b)
    (hac : Commute a c) : b * c * a = a * b * c := by
  rw [mul_assoc, ← hac.eq, ← mul_assoc, ← hab.eq]

theorem mul_mul_self_of_commute {G : Type*} [Group G] {a b : G} (h : a * b = b * a) :
    (a * b) * (a * b) = (a * a) * (b * b) := by
  calc a * b * (a * b) = a * (b * a) * b := by group
    _ = a * (a * b) * b := by rw [h]
    _ = a * a * (b * b) := by group

theorem mul_pow_three_of_comm {G : Type*} [Group G] {x y c : G} (h : y * x = x * y * c)
    (hcx : c * x = x * c) (hcy : c * y = y * c) : (x * y) ^ 3 = x ^ 3 * y ^ 3 * c ^ 3 := by
  have h2 : y * y * x = x * (y * y) * (c * c) := by
    calc y * y * x = y * (y * x) := by rw [mul_assoc]
      _ = y * (x * y * c) := by rw [h]
      _ = (y * x) * y * c := by simp only [mul_assoc]
      _ = (x * y * c) * y * c := by rw [h]
      _ = x * y * (c * y) * c := by simp only [mul_assoc]
      _ = x * y * (y * c) * c := by rw [hcy]
      _ = x * (y * y) * (c * c) := by simp only [mul_assoc]
  calc (x * y) ^ 3 = x * y * (x * y) * (x * y) := by simp only [pow_succ, pow_zero, one_mul]
    _ = x * (y * x) * y * (x * y) := by simp only [mul_assoc]
    _ = x * (x * y * c) * y * (x * y) := by rw [h]
    _ = x * x * y * (c * y) * (x * y) := by simp only [mul_assoc]
    _ = x * x * y * (y * c) * (x * y) := by rw [hcy]
    _ = x * x * (y * y) * (c * x) * y := by simp only [mul_assoc]
    _ = x * x * (y * y) * (x * c) * y := by rw [hcx]
    _ = x * x * (y * y * x) * c * y := by simp only [mul_assoc]
    _ = x * x * (x * (y * y) * (c * c)) * c * y := by rw [h2]
    _ = x * x * x * (y * y) * (c * c * c) * y := by simp only [mul_assoc]
    _ = x ^ 3 * y ^ 3 * c ^ 3 := by
        have hc3 : c ^ 3 * y = y * c ^ 3 := ((Commute.pow_left (show Commute c y from hcy)) 3).eq
        have e : x * x * x * (y * y) * (c * c * c) * y = x ^ 3 * y ^ 2 * (c ^ 3 * y) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        rw [e, hc3]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem mul_rearrange {G : Type*} [Group G] {a₁ a₂ a₃ b₁ b₂ b₃ : G}
    (h31 : Commute a₃ b₁) (h21 : Commute a₂ b₁) (h32 : Commute a₃ b₂) :
    a₁ * a₂ * a₃ * (b₁ * b₂ * b₃) = (a₁ * b₁) * (a₂ * b₂) * (a₃ * b₃) := by
  calc a₁ * a₂ * a₃ * (b₁ * b₂ * b₃)
      = a₁ * a₂ * (a₃ * b₁) * b₂ * b₃ := by group
    _ = a₁ * a₂ * (b₁ * a₃) * b₂ * b₃ := by rw [h31.eq]
    _ = a₁ * (a₂ * b₁) * a₃ * b₂ * b₃ := by group
    _ = a₁ * (b₁ * a₂) * a₃ * b₂ * b₃ := by rw [h21.eq]
    _ = a₁ * b₁ * a₂ * (a₃ * b₂) * b₃ := by group
    _ = a₁ * b₁ * a₂ * (b₂ * a₃) * b₃ := by rw [h32.eq]
    _ = (a₁ * b₁) * (a₂ * b₂) * (a₃ * b₃) := by group

theorem mul_rearrange_four {X : Type*} [Group X] {g₀ g₁ g₂ g₃ m₀ m₁ m₂ m₃ : X}
    (h01 : Commute m₀ g₁) (h02 : Commute m₀ g₂) (h03 : Commute m₀ g₃) (h12 : Commute m₁ g₂)
    (h13 : Commute m₁ g₃) (h23 : Commute m₂ g₃) :
    g₀ * m₀ * (g₁ * m₁) * (g₂ * m₂) * (g₃ * m₃) = g₀ * g₁ * g₂ * g₃ * (m₀ * m₁ * m₂ * m₃) := by
  simp only [mul_assoc]
  rw [h01.left_comm, h12.left_comm, h02.left_comm, h23.left_comm, h13.left_comm,
    h03.left_comm]

open scoped commutatorElement in
theorem mul_triple {Q : Type*} [Group Q] {a b c : Q} (hab : Commute a b) (hac : Commute a c)
    (hbc : Commute b c) (i j l i' j' l' : ℕ) :
    a ^ i * b ^ j * c ^ l * (a ^ i' * b ^ j' * c ^ l') =
      a ^ (i + i') * b ^ (j + j') * c ^ (l + l') := by
  have h1 : Commute (c ^ l) (a ^ i') := (hac.pow_pow i' l).symm
  have h2 : Commute (b ^ j) (a ^ i') := (hab.pow_pow i' j).symm
  have h3 : Commute (c ^ l) (b ^ j') := (hbc.pow_pow j' l).symm
  rw [pow_add, pow_add, pow_add]
  simp only [mul_assoc]
  rw [h1.left_comm, h2.left_comm, h3.left_comm]

theorem not_isMulCommutative_of_nonabelian (G : Type*) [Group G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) : ¬ IsMulCommutative G := by
  rintro hcomm
  obtain ⟨left, right, hne⟩ := hnonab
  exact hne ((isMulCommutative_iff.mp hcomm) left right)

theorem pow_comm_of_central {G : Type*} [Group G] {A B w : G} (hw : ∀ g : G, g * w = w * g)
    (hBA : B * A = w * (A * B)) (k : ℕ) : B ^ k * A = w ^ k * (A * B ^ k) := by
  have hwk : ∀ (m : ℕ) (g : G), g * w ^ m = w ^ m * g := by
    intro m g
    induction m with
    | zero => simp
    | succ j ihj => rw [pow_succ, ← mul_assoc, ihj, mul_assoc, hw, ← mul_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    calc B ^ (k + 1) * A = B * (B ^ k * A) := by rw [pow_succ', mul_assoc]
      _ = B * (w ^ k * (A * B ^ k)) := by rw [ih]
      _ = w ^ k * (B * A * B ^ k) := by
        rw [← mul_assoc, hwk k B, mul_assoc, mul_assoc]
      _ = w ^ k * (w * (A * B) * B ^ k) := by rw [hBA]
      _ = w ^ (k + 1) * (A * B ^ (k + 1)) := by
        rw [pow_succ w k, pow_succ' B k]
        simp only [mul_assoc]

theorem pow_five_eq {G : Type*} [Group G] (c : G) : c ^ 5 = (c * c) * (c * c) * c := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ, show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]

theorem pow_four_eq {G : Type*} [Group G] (w : G) : w ^ 4 = (w * w) * (w * w) := by
  simp [pow_succ, mul_assoc]

theorem pow_four_eq_mul {K : Type} [Group K] (g : K) : g ^ 4 = (g * g) * (g * g) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two, pow_two]

theorem pow_mul_of_comm {H : Type*} [Group H] {x y c : H} (hyx : y * x = x * y * c)
    (hcy : Commute c y) (n : ℕ) : y ^ n * x = x * y ^ n * c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc y ^ (n + 1) * x = y * (y ^ n * x) := by rw [pow_succ', mul_assoc]
      _ = y * (x * y ^ n * c ^ n) := by rw [ih]
      _ = (y * x) * y ^ n * c ^ n := by simp only [mul_assoc]
      _ = x * y * c * y ^ n * c ^ n := by rw [hyx]
      _ = x * y * (c * y ^ n) * c ^ n := by simp only [mul_assoc]
      _ = x * y * (y ^ n * c) * c ^ n := by rw [(hcy.pow_right n).eq]
      _ = x * y ^ (n + 1) * c ^ (n + 1) := by
        rw [pow_succ' y n, pow_succ' c n]; simp only [mul_assoc]

theorem pow_pair_mul {G : Type*} [Group G] {x y : G} (hxy : Commute x y) (a b c d : ℕ) :
    x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ (a + c) * y ^ (b + d) := by
  simp only [pow_add, mul_assoc]
  rw [← mul_assoc (y ^ b), ← (hxy.pow_pow c b).eq, mul_assoc]

theorem pow_zpow_comm {M : Type*} [Group M] (x : M) (n : ℕ) (a : ℤ) :
    (x ^ n) ^ a = (x ^ a) ^ n := by
  rw [← zpow_natCast x n, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

theorem prod_three_mul {G : Type*} [Group G] {a b c a' b' c' : G} (h1 : Commute b a')
    (h2 : Commute c a') (h3 : Commute c b') :
    a * b * c * (a' * b' * c') = a * a' * (b * b') * (c * c') := by
  calc a * b * c * (a' * b' * c') = a * b * (c * a') * b' * c' := by group
    _ = a * (b * a') * c * b' * c' := by rw [h2.eq]; group
    _ = a * a' * b * (c * b') * c' := by rw [h1.eq]; group
    _ = a * a' * (b * b') * (c * c') := by rw [h3.eq]; group

theorem pw_mul {G : Type*} [Group G] {a b : G} (hab : a * b = b * a) (m n p q : ℕ) :
    a ^ m * b ^ n * (a ^ p * b ^ q) = a ^ (m + p) * b ^ (n + q) := by
  have hc : Commute a b := hab
  have h1 : b ^ n * a ^ p = a ^ p * b ^ n := (Commute.pow_pow hc p n).eq.symm
  rw [pow_add, pow_add, mul_assoc, ← mul_assoc (b ^ n), h1]
  group

lemma swap_middle {G : Type*} [Group G] (L L' R R' : G) (h : L' * R = R * L') :
    L * L' * (R * R') = L * R * (L' * R') := by
  simp only [mul_assoc]
  rw [← mul_assoc L' R, h]
  simp only [mul_assoc]

theorem swap_of_commute {G : Type*} [Group G] {x y : G} (h : Commute x y) (r : G) :
    x * (y * r) = y * (x * r) := by
  rw [← mul_assoc, h.eq, mul_assoc]

theorem swap_of_rel {G : Type*} [Group G] {x y z : G} (h : x * y = y * x * z) (r : G) :
    x * (y * r) = y * (x * (z * r)) := by
  rw [← mul_assoc, h]
  group

theorem tail_of_commute {G : Type*} [Group G] {g h : G} (hc : Commute g h) (w : G) :
    h * (g * w) = g * (h * w) := by
  rw [← mul_assoc, ← mul_assoc, hc.eq]

theorem tri_comm {G : Type*} [Group G] {A A' B B' C C' : G} (h1 : A' * B = B * A')
    (h2 : A' * C = C * A') (h3 : B' * C = C * B') :
    A * A' * (B * B') * (C * C') = A * B * C * (A' * B' * C') := by
  calc A * A' * (B * B') * (C * C') = A * (A' * B) * (B' * C) * C' := by simp only [mul_assoc]
    _ = A * (B * A') * (C * B') * C' := by rw [h1, h3]
    _ = A * B * (A' * C) * B' * C' := by simp only [mul_assoc]
    _ = A * B * (C * A') * B' * C' := by rw [h2]
    _ = A * B * C * (A' * B' * C') := by simp only [mul_assoc]

section

open Equiv Equiv.Perm
variable {G : Type*} [Group G]

theorem comb_zpow {x y : G} (hxy : x * y = y * x) (p q n : ℤ) :
    (x ^ p * y ^ q) ^ n = x ^ (p * n) * y ^ (q * n) := by
  rw [((show Commute x y from hxy).zpow_zpow p q).mul_zpow, ← zpow_mul, ← zpow_mul]

end

section

open scoped Classical
variable {A : Type*} [Group A] {σ : A} {υ : A}

theorem nf_mul (hc : Commute σ υ) (a b c d : ℤ) :
    σ ^ a * υ ^ b * (σ ^ c * υ ^ d) = σ ^ (a + c) * υ ^ (b + d) := by
  rw [Commute.mul_mul_mul_comm ((hc.zpow_zpow c b).symm), ← zpow_add, ← zpow_add]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem commute_of_add {M : Type*} [AddCommGroup M] (x : M → G)
    (hadd : ∀ c d, x (c + d) = x c * x d) (a b : M) : Commute (x a) (x b) := by
  rw [Commute, SemiconjBy, ← hadd, ← hadd, add_comm]

theorem pow_mul_eq_of_comm {x y c : G} (hc : y * x = c * x * y) (hcy : c * y = y * c) (n : ℕ) :
    y ^ n * x = c ^ n * x * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcy' : y * c ^ n = c ^ n * y := ((Commute.pow_left hcy n).eq).symm
    calc y ^ (n + 1) * x = y * (y ^ n * x) := by rw [pow_succ', mul_assoc]
      _ = y * (c ^ n * x * y ^ n) := by rw [ih]
      _ = (y * c ^ n) * x * y ^ n := by group
      _ = c ^ n * (y * x) * y ^ n := by rw [hcy']; group
      _ = c ^ n * (c * x * y) * y ^ n := by rw [hc]
      _ = c ^ (n + 1) * x * y ^ (n + 1) := by rw [pow_succ, pow_succ']; group

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {u : G} {u₁ : G}

theorem alg_sq (h01 : u * u₁ = u₁ * u) : (u * u₁) * (u * u₁) = (u * u) * (u₁ * u₁) := by
  calc (u * u₁) * (u * u₁) = u * (u₁ * u) * u₁ := by group
    _ = u * (u * u₁) * u₁ := by rw [h01]
    _ = (u * u) * (u₁ * u₁) := by group

end

section

variable {G : Type*} [Group G]

theorem central_pow {z : G} (hz : ∀ g : G, g * z = z * g) (k : ℕ) (g : G) :
    g * z ^ k = z ^ k * g :=
  (Commute.pow_right (show Commute g z from hz g) k).eq

theorem pow_mul_eq_of_comm_central {a c d : G} (hd : c * a = a * c * d)
    (hdz : ∀ g : G, g * d = d * g) (k : ℕ) : c ^ k * a = a * c ^ k * d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : d * c ^ k = c ^ k * d := (hdz (c ^ k)).symm
    have h2 : d ^ k * d = d * d ^ k := (hdz (d ^ k))
    calc c ^ (k + 1) * a = c * (c ^ k * a) := by rw [pow_succ', mul_assoc]
      _ = c * (a * c ^ k * d ^ k) := by rw [ih]
      _ = (c * a) * c ^ k * d ^ k := by group
      _ = (a * c * d) * c ^ k * d ^ k := by rw [hd]
      _ = a * c * (d * c ^ k) * d ^ k := by group
      _ = a * c * (c ^ k * d) * d ^ k := by rw [h1]
      _ = a * (c * c ^ k) * (d * d ^ k) := by
        rw [← h2]; group
      _ = a * c ^ (k + 1) * d ^ (k + 1) := by rw [pow_succ' c k, pow_succ' d k]

theorem zpow_pow_comm' (a : G) (j : ℤ) (k : ℕ) : (a ^ j) ^ k = (a ^ k) ^ j := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast]

end

section

variable {G : Type*} [Group G] {g : G} {h : G}

theorem comb_mul (hgh : g * h = h * g) (i j i' j' : ℤ) :
    (g ^ i * h ^ j) * (g ^ i' * h ^ j') = g ^ (i + i') * h ^ (j + j') := by
  have hc : Commute (h ^ j) (g ^ i') := Commute.zpow_zpow (show Commute h g from hgh.symm) j i'
  calc (g ^ i * h ^ j) * (g ^ i' * h ^ j') = g ^ i * ((h ^ j * g ^ i') * h ^ j') := by
        simp only [mul_assoc]
    _ = g ^ i * ((g ^ i' * h ^ j) * h ^ j') := by rw [hc.eq]
    _ = g ^ (i + i') * h ^ (j + j') := by rw [zpow_add, zpow_add]; simp only [mul_assoc]

end

section

variable {G : Type} [Group G]

theorem comm_of_mul_comm {z1 z2 u : G} (hz1 : z1 * u = u * z1)
    (hm : z1 * z2 * u = u * (z1 * z2)) : z2 * u = u * z2 := by
  have h : z1 * (z2 * u) = z1 * (u * z2) := by
    calc z1 * (z2 * u) = z1 * z2 * u := by group
      _ = u * (z1 * z2) := hm
      _ = (u * z1) * z2 := by group
      _ = (z1 * u) * z2 := by rw [hz1]
      _ = z1 * (u * z2) := by group
  exact mul_left_cancel h

theorem mul_comm_mul {a b x : G} (ha : a * x = x * a) (hb : b * x = x * b) :
    a * b * x = x * (a * b) := by
  rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem mul_six_regroup {a b c a' b' c' : G} (h₁ : c * a' = a' * c) (h₂ : b * a' = a' * b)
    (h₃ : c * b' = b' * c) : a * b * c * (a' * b' * c') = a * a' * (b * b') * (c * c') :=
  calc a * b * c * (a' * b' * c') = a * b * (c * a') * b' * c' := by simp only [mul_assoc]
    _ = a * b * (a' * c) * b' * c' := by rw [h₁]
    _ = a * (b * a') * (c * b') * c' := by simp only [mul_assoc]
    _ = a * (a' * b) * (b' * c) * c' := by rw [h₂, h₃]
    _ = a * a' * (b * b') * (c * c') := by simp only [mul_assoc]

end

section

variable {M : Type*} [Group M]

theorem yEF_pow {e f : M} (hc : Commute e f) (a b m : ℤ) :
    (e ^ a * f ^ b) ^ m = e ^ (a * m) * f ^ (b * m) := by
  rw [(((hc.zpow_zpow a b)).mul_zpow m), ← zpow_mul, ← zpow_mul]

end

section

variable {X : Type*} [Group X]

theorem central_swap {c : X} (hc : ∀ g, g * c = c * g) (u v : X) : u * c * v = u * v * c := by
  rw [mul_assoc, ← hc v, ← mul_assoc]

theorem zje_pow_mul_eq {a b z : X} (hzb : Commute z b) (hba : b * a = z * (a * b)) (m : ℕ) :
    b ^ m * a = z ^ m * (a * b ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hzbm : Commute (z ^ m) (b ^ m) := (hzb.pow_left m).pow_right m
    calc b ^ (m + 1) * a = b ^ m * (b * a) := by rw [pow_succ, mul_assoc]
      _ = b ^ m * (z * (a * b)) := by rw [hba]
      _ = z * (b ^ m * a) * b := by
          rw [← mul_assoc, ← (hzb.pow_right m).eq]
          simp only [mul_assoc]
      _ = z * (z ^ m * (a * b ^ m)) * b := by rw [ih]
      _ = z ^ (m + 1) * (a * b ^ (m + 1)) := by
          rw [pow_succ' z m, pow_succ b m]
          simp only [mul_assoc]

end

section

variable {X : Type*} [Group X] {n : X} {k : X}

theorem pow_mul_pow_pow (hnk : Commute n k) (i j x : ℕ) :
    (n ^ i * k ^ j) ^ x = n ^ (i * x) * k ^ (j * x) := by
  rw [(hnk.pow_pow i j).mul_pow, pow_mul, pow_mul]

end

section

variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem comm_mul_of {e a b : X} (h1 : e * a = a * e) (h2 : e * b = b * e) :
    e * (a * b) = a * b * e := by
  rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]

end

section

theorem alp_XYX {G : Type*} [Group G] {a b c d : G} (hbc : b * c = c * b) (hda : d * a = a * d)
    (hba : b * a = a * b) : (a * b) * (c * d) * (a * b) = (a * c * a) * (b * d * b) := by
  have h1 : ∀ Y : G, b * (c * Y) = c * (b * Y) := fun Y => by rw [← mul_assoc, hbc, mul_assoc]
  have h2 : ∀ Y : G, d * (a * Y) = a * (d * Y) := fun Y => by rw [← mul_assoc, hda, mul_assoc]
  have h3 : ∀ Y : G, b * (a * Y) = a * (b * Y) := fun Y => by rw [← mul_assoc, hba, mul_assoc]
  calc (a * b) * (c * d) * (a * b) = a * (b * (c * (d * (a * b)))) := by simp only [mul_assoc]
    _ = a * (c * (b * (d * (a * b)))) := by rw [h1]
    _ = a * (c * (b * (a * (d * b)))) := by rw [h2]
    _ = a * (c * (a * (b * (d * b)))) := by rw [h3]
    _ = (a * c * a) * (b * d * b) := by simp only [mul_assoc]

theorem comm_helper {M : Type} [Group M] (K1 K2 y1 y2 : M) (h : K2 * y1 = y1 * K2) :
    K1 * K2 * (y1 * y2) = K1 * y1 * (K2 * y2) := by
  simp only [mul_assoc]
  rw [← mul_assoc K2 y1 y2, h, mul_assoc y1 K2 y2]

theorem comm_pow_mul {G : Type} [Group G] {a b : G} (h : a * b = b * a) (n : ℕ) :
    a ^ n * b = b * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]

theorem comm_zpow_of_comm {G : Type*} [Group G] {a m : G} (h : a * m = m * a)
    (k : ℤ) : a ^ k * m = m * a ^ k :=
  ((Commute.zpow_left h k)).eq

lemma commute_left_of_mul_commute {G : Type*} [Group G] {a b x : G}
    (hb : Commute b x) (h : Commute (a * b) x) : Commute a x := by
  have hb' : b * x = x * b := hb
  have h' : (a * b) * x = x * (a * b) := h
  show a * x = x * a
  apply mul_right_cancel (b := b)
  calc (a * x) * b = a * (x * b) := by rw [mul_assoc]
    _ = a * (b * x) := by rw [← hb']
    _ = (a * b) * x := by rw [← mul_assoc]
    _ = x * (a * b) := h'
    _ = (x * a) * b := by rw [← mul_assoc]

theorem commute_mul_right_iff_of {G : Type} [Group G] {g x y : G} (hgx : Commute g x) :
    Commute g (x * y) ↔ Commute g y := by
  constructor
  · intro h
    have h1 : x * (g * y) = x * (y * g) := by
      calc x * (g * y) = (x * g) * y := (mul_assoc _ _ _).symm
        _ = (g * x) * y := by rw [hgx.eq]
        _ = g * (x * y) := mul_assoc _ _ _
        _ = (x * y) * g := h
        _ = x * (y * g) := mul_assoc _ _ _
    exact mul_left_cancel h1
  · intro h
    exact hgx.mul_right h

lemma commute_of_commute_mul_left {G : Type*} [Group G] {a b x : G}
    (ha : Commute a x) (h : Commute (a * b) x) : Commute b x := by
  have ha' : a * x = x * a := ha
  have h' : (a * b) * x = x * (a * b) := h
  show b * x = x * b
  apply mul_left_cancel (a := a)
  calc a * (b * x) = (a * b) * x := by rw [← mul_assoc]
    _ = x * (a * b) := h'
    _ = (x * a) * b := by rw [← mul_assoc]
    _ = (a * x) * b := by rw [← ha']
    _ = a * (x * b) := by rw [mul_assoc]

theorem commute_of_commute_mul_of_commute {G : Type*} [Group G] {b c w : G}
    (h1 : b * (c * w) = c * w * b) (hcc : b * c = c * b) : b * w = w * b := by
  have h2 : c * (b * w) = c * (w * b) := by
    calc c * (b * w) = b * c * w := by rw [hcc, mul_assoc]
      _ = b * (c * w) := mul_assoc _ _ _
      _ = c * w * b := h1
      _ = c * (w * b) := mul_assoc _ _ _
  exact mul_left_cancel h2

theorem e6TwoLangComp_natPow_eq_zpow_mul {G : Type*} [CommGroup G] (x : G) (m n : ℕ) :
    (x ^ m) ^ n = x ^ ((m : ℤ) * (n : ℤ)) := by
  calc (x ^ m) ^ n = (x ^ (m : ℤ)) ^ (n : ℤ) := by rw [zpow_natCast, zpow_natCast]
    _ = x ^ ((m : ℤ) * (n : ℤ)) := by rw [zpow_mul]

lemma fzrAux_combine {T : Type} [Group T] {a b : T} (h : Commute a b)
    (m n k l : ℕ) :
    (a ^ m * b ^ n) * (a ^ k * b ^ l) = a ^ (m + k) * b ^ (n + l) := by
  have hc : Commute (b ^ n) (a ^ k) := (h.pow_pow k n).symm
  calc (a ^ m * b ^ n) * (a ^ k * b ^ l)
      = a ^ m * (b ^ n * a ^ k) * b ^ l := by group
    _ = a ^ m * (a ^ k * b ^ n) * b ^ l := by rw [hc.eq]
    _ = (a ^ m * a ^ k) * (b ^ n * b ^ l) := by group
    _ = a ^ (m + k) * b ^ (n + l) := by rw [pow_add, pow_add]

lemma mul_mul_central {G : Type*} [Group G] {w : G}
    (hw : ∀ x : G, w * x = x * w) (x y : G) : x * (w * y) = w * (x * y) :=
  calc x * (w * y) = (x * w) * y := (mul_assoc x w y).symm
    _ = (w * x) * y := by rw [← hw x]
    _ = w * (x * y) := mul_assoc w x y

theorem mul_mul_mul_comm_D4 {P : Type*} [Group P] (hP : ∀ x y : P, x * y = y * x) (x y p q : P) :
    y * x * (p * q) = x * p * (y * q) := by
  rw [hP y x, mul_assoc x y, mul_assoc x p, ← mul_assoc y p, hP y p, mul_assoc p y q]

theorem mul_pow_comm_central {G : Type*} [Group G] {x y c : G}
    (hc : ∀ g : G, c * g = g * c) (h : x * y = c * (y * x)) (m : ℕ) :
    x * y ^ m = c ^ m * (y ^ m * x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc x * y ^ (m + 1) = x * (y ^ m * y) := by rw [pow_succ]
      _ = (x * y ^ m) * y := by group
      _ = (c ^ m * (y ^ m * x)) * y := by rw [ih]
      _ = c ^ m * (y ^ m * (x * y)) := by group
      _ = c ^ m * (y ^ m * (c * (y * x))) := by rw [h]
      _ = c ^ m * ((y ^ m * c) * (y * x)) := by group
      _ = c ^ m * ((c * y ^ m) * (y * x)) := by rw [← hc (y ^ m)]
      _ = (c ^ m * c) * (y ^ m * (y * x)) := by group
      _ = (c ^ m * c) * ((y ^ m * y) * x) := by group
      _ = c ^ (m + 1) * (y ^ (m + 1) * x) := by rw [← pow_succ, ← pow_succ]

theorem nk_commute_central_pow {A : Type} [Group A] {z : A} (hz : ∀ a : A, a * z = z * a)
    (k : ℕ) (a : A) : a * z ^ k = z ^ k * a :=
  (Commute.pow_right (show Commute a z from hz a) k).eq

theorem prod3_mul_prod3 {G : Type*} [Group G] (A0 B0 C0 A1 B1 C1 : G)
    (hCA : Commute C0 A1) (hBA : Commute B0 A1) (hCB : Commute C0 B1) :
    (A0 * B0 * C0) * (A1 * B1 * C1) = (A0 * A1) * (B0 * B1) * (C0 * C1) := by
  calc
    (A0 * B0 * C0) * (A1 * B1 * C1) = A0 * B0 * (C0 * A1) * B1 * C1 := by group
    _ = A0 * B0 * (A1 * C0) * B1 * C1 := by rw [hCA.eq]
    _ = A0 * (B0 * A1) * C0 * B1 * C1 := by group
    _ = A0 * (A1 * B0) * C0 * B1 * C1 := by rw [hBA.eq]
    _ = (A0 * A1) * (B0 * C0) * B1 * C1 := by group
    _ = (A0 * A1) * B0 * (C0 * B1) * C1 := by group
    _ = (A0 * A1) * B0 * (B1 * C0) * C1 := by rw [hCB.eq]
    _ = (A0 * A1) * (B0 * B1) * (C0 * C1) := by group

theorem prod4_sq_comm {Z : Type*} [Group Z] {p q r u : Z} (hpq : Commute p q) (hpr : Commute p r)
    (hpu : Commute p u) (hqr : Commute q r) (hqu : Commute q u) (hru : Commute r u) :
    (p * q * r * u) * (p * q * r * u) = (p * p) * (q * q) * (r * r) * (u * u) := by
  have h1 : Commute (p * q * r) u := (hpu.mul_left hqu).mul_left hru
  have h2 : Commute (p * q) r := hpr.mul_left hqr
  have := h1.mul_pow 2
  rw [h2.mul_pow, hpq.mul_pow] at this
  simpa [sq] using this

theorem spGL_calc_both {G : Type} [Group G] {W0 U0 W1 U1 : G}
    (h : Commute U0 W1) :
    W0 * U0 * (W1 * U1) = W0 * W1 * (U0 * U1) := by
  calc W0 * U0 * (W1 * U1)
      = W0 * (U0 * W1) * U1 := by group
    _ = W0 * (W1 * U0) * U1 := by rw [h.eq]
    _ = W0 * W1 * (U0 * U1) := by group

theorem twE6_thetaConj_grp_id {G : Type*} [Group G] (A A' B B' : G)
    (hBA : B * A = A * B) (hBA' : B * A' = A' * B) (hB'A : B' * A = A * B') :
    A * B * (A' * B') * (A * B) = A * A' * A * (B * B' * B) := by
  calc A * B * (A' * B') * (A * B) = A * (B * A') * B' * (A * B) := by simp only [mul_assoc]
    _ = A * (A' * B) * B' * (A * B) := by rw [hBA']
    _ = A * A' * B * (B' * A) * B := by simp only [mul_assoc]
    _ = A * A' * B * (A * B') * B := by rw [hB'A]
    _ = A * A' * (B * A) * B' * B := by simp only [mul_assoc]
    _ = A * A' * (A * B) * B' * B := by rw [hBA]
    _ = A * A' * A * (B * B' * B) := by simp only [mul_assoc]

lemma z4i_mul_pair_comm {G : Type*} [Group G] {a₁ a₂ b₁ b₂ : G}
    (h : Commute a₂ b₁) : a₁ * a₂ * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₂) := by
  calc a₁ * a₂ * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by group
    _ = a₁ * (b₁ * a₂) * b₂ := by rw [h.eq]
    _ = (a₁ * b₁) * (a₂ * b₂) := by group

section

open Equiv Equiv.Perm
variable {G : Type} [Group G] {a : G} {b : G} {c : G}

lemma abc_eq_bc_mul_a (hab : a * b = b * a) (hac : a * c = c * a) :
    a * b * c = (b * c) * a := by
  calc a * b * c = (a * b) * c := rfl
    _ = (b * a) * c := by rw [hab]
    _ = b * (a * c) := by rw [mul_assoc]
    _ = b * (c * a) := by rw [hac]
    _ = (b * c) * a := by rw [← mul_assoc]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem q13c_commute_of_mul_right {a r v : G} (h : Commute (a * r) v) (hr : Commute r v) :
    Commute a v := by
  have := h.mul_left hr.inv_left
  simpa using this

end

section

variable {G : Type} [Group G]

theorem comm_Q_of {t z x : G} (hxt : x * t = t * x) (hxz : x * z = z * x) :
    x * (t * z) = (t * z) * x := Commute.mul_right hxt hxz

theorem mul3_pow {a b c : G} (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (m : ℕ) : (a * b * c) ^ m = a ^ m * b ^ m * c ^ m := by
  rw [(hac.mul_left hbc).mul_pow, hab.mul_pow]

theorem mul_axes {a₀ a₁ a₂ : G} (h₀₁ : a₀ * a₁ = a₁ * a₀) (h₀₂ : a₀ * a₂ = a₂ * a₀)
    (h₁₂ : a₁ * a₂ = a₂ * a₁) (i j k i' j' k' : ℕ) :
    a₀ ^ i * a₁ ^ j * a₂ ^ k * (a₀ ^ i' * a₁ ^ j' * a₂ ^ k') =
      a₀ ^ (i + i') * a₁ ^ (j + j') * a₂ ^ (k + k') := by
  have c₀₁ : Commute a₀ a₁ := h₀₁
  have c₀₂ : Commute a₀ a₂ := h₀₂
  have c₁₂ : Commute a₁ a₂ := h₁₂
  rw [((c₀₂.pow_pow i' k).symm.mul_right (c₁₂.pow_pow j' k).symm).mul_mul_mul_comm,
    (c₀₁.pow_pow i' j).symm.mul_mul_mul_comm, pow_add, pow_add, pow_add]

lemma sec8t84g3b_comm_cancel_left {a b v : G} (hbv : b * v = v * b)
    (h : (a * b) * v = v * (a * b)) : a * v = v * a := by
  have h1 : (a * b) * v = (a * v) * b := by
    calc (a * b) * v = a * (b * v) := mul_assoc a b v
      _ = a * (v * b) := by rw [hbv]
      _ = (a * v) * b := (mul_assoc a v b).symm
  have h2 : v * (a * b) = (v * a) * b := (mul_assoc v a b).symm
  exact mul_right_cancel (by rw [← h1, h, h2])

theorem sixA_mul_b_comm_iff {x y z : G} (hzy : y * z = z * y) :
    (x * z) * y = y * (x * z) ↔ x * y = y * x := by
  constructor
  · intro h
    have h1 : x * y * z = y * x * z := by
      calc x * y * z = x * (y * z) := mul_assoc _ _ _
        _ = x * z * y := by rw [hzy, ← mul_assoc]
        _ = y * (x * z) := h
        _ = y * x * z := (mul_assoc _ _ _).symm
    exact mul_right_cancel h1
  · intro h
    rw [mul_assoc, ← hzy, ← mul_assoc, h, mul_assoc]

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem e18b_alg (a1 a2 a3 b1 b2 b3 : G) (h21 : a2 * b1 = b1 * a2)
    (h31 : a3 * b1 = b1 * a3) (h32 : a3 * b2 = b2 * a3) :
    a1 * b1 * (a2 * b2) * (a3 * b3) = a1 * a2 * a3 * (b1 * b2 * b3) := by
  calc a1 * b1 * (a2 * b2) * (a3 * b3) = a1 * (b1 * a2) * b2 * (a3 * b3) := by group
    _ = a1 * (a2 * b1) * b2 * (a3 * b3) := by rw [← h21]
    _ = a1 * a2 * b1 * (b2 * a3) * b3 := by group
    _ = a1 * a2 * b1 * (a3 * b2) * b3 := by rw [← h32]
    _ = a1 * a2 * (b1 * a3) * b2 * b3 := by group
    _ = a1 * a2 * (a3 * b1) * b2 * b3 := by rw [← h31]
    _ = a1 * a2 * a3 * (b1 * b2 * b3) := by group

omit [Finite G] in
theorem gen_βγ {z b₁ b₂ : G} (h1 : Commute z (b₁ * b₂))
    (h2 : Commute z (b₁ ^ 2 * b₂)) : z * b₁ = b₁ * z ∧ z * b₂ = b₂ * z := by
  have e1 : b₁ = (b₁ ^ 2 * b₂) * (b₁ * b₂)⁻¹ := by group
  have c1 : Commute z b₁ := by rw [e1]; exact h2.mul_right h1.inv_right
  refine ⟨c1.eq, ?_⟩
  have e2 : b₂ = b₁⁻¹ * (b₁ * b₂) := by group
  have c2 : Commute z b₂ := by rw [e2]; exact c1.inv_right.mul_right h1
  exact c2.eq

omit [Finite G] in
theorem s43_gen {z b₁ b₂ : G} (h1 : z * (b₁ * b₂) = (b₁ * b₂) * z)
    (h2 : z * (b₁ ^ 2 * b₂) = (b₁ ^ 2 * b₂) * z) : z * b₁ = b₁ * z ∧ z * b₂ = b₂ * z := by
  have c1 : Commute z (b₁ * b₂) := h1
  have c2 : Commute z (b₁ ^ 2 * b₂) := h2
  have e1 : b₁ = (b₁ ^ 2 * b₂) * (b₁ * b₂)⁻¹ := by group
  have d1 : Commute z b₁ := by rw [e1]; exact c2.mul_right c1.inv_right
  refine ⟨d1.eq, ?_⟩
  have e2 : b₂ = b₁⁻¹ * (b₁ * b₂) := by group
  have d2 : Commute z b₂ := by rw [e2]; exact d1.inv_right.mul_right c1
  exact d2.eq

omit [Finite G] in
theorem t_comm_words {b₁ b₂ t : G} (h1 : t * b₁ = b₁ * t) (h2 : t * b₂ = b₂ * t) :
    t * (b₁ * b₂) = (b₁ * b₂) * t ∧ t * (b₁ ^ 2 * b₂) = (b₁ ^ 2 * b₂) * t := by
  have c1 : Commute t b₁ := h1
  have c2 : Commute t b₂ := h2
  exact ⟨(c1.mul_right c2).eq, (((c1.pow_right 2)).mul_right c2).eq⟩

end

section

variable {G : Type} [Group G] {a : G} {b : G} {c : G}

lemma abc_eq_ac_mul_b (hbc : b * c = c * b) : a * b * c = (a * c) * b := by
  calc a * b * c = a * (b * c) := mul_assoc a b c
    _ = a * (c * b) := by rw [hbc]
    _ = (a * c) * b := by rw [← mul_assoc]

end

section

variable {G : Type} [Group G] {x₁ : G} {x₂ : G}

lemma fzrAux_pow_prod (hc : Commute x₁ x₂) (a b n : ℕ) :
    (x₁ ^ a * x₂ ^ b) ^ n = x₁ ^ (a * n) * x₂ ^ (b * n) := by
  rw [(hc.pow_pow a b).mul_pow n, ← pow_mul, ← pow_mul]

end

end

end CFSG
