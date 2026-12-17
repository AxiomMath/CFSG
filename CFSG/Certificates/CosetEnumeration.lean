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
public import Mathlib.Tactic.Basify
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
public import Std.Tactic.BVDecide.Normalize.Prop

public section

namespace CFSG.Certificates.CosetEnumeration

variable {G : Type*} [Group G]

@[expose] def evalWord (gen : ℕ → G) (w : List ℕ) : G := (w.map gen).prod

@[simp] theorem evalWord_nil (gen : ℕ → G) : evalWord gen [] = 1 := rfl

@[simp] theorem evalWord_cons (gen : ℕ → G) (c : ℕ) (w : List ℕ) :
    evalWord gen (c :: w) = gen c * evalWord gen w := by
  simp [evalWord]

noncomputable def rep (gen : ℕ → G) (L : ℕ) (pl : ℕ → ℕ) (j : ℕ) : G :=
  if _h : 0 < j ∧ pl j / L < j then rep gen L pl (pl j / L) * gen (pl j % L) else 1
termination_by j
decreasing_by exact _h.2

theorem rep_zero (gen : ℕ → G) (L : ℕ) (pl : ℕ → ℕ) : rep gen L pl 0 = 1 := by
  rw [rep]; simp

theorem rep_eq (gen : ℕ → G) (L : ℕ) (pl : ℕ → ℕ) {j : ℕ} (hj : 0 < j) (hp : pl j / L < j) :
    rep gen L pl j = rep gen L pl (pl j / L) * gen (pl j % L) := by
  rw [rep]; simp [hj, hp]

@[expose] def wordAt : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | w :: _, 0 => w
  | _ :: ws, n + 1 => wordAt ws n

theorem wordAt_mem {ws : List (List ℕ)} {n : ℕ} (hn : n < ws.length) : wordAt ws n ∈ ws := by
  induction ws generalizing n with
  | nil => simp at hn
  | cons w ws ih =>
    cases n with
    | zero => simp [wordAt]
    | succ n => simp only [wordAt]; exact List.mem_cons_of_mem _ (ih (by simpa using hn))

@[expose] def lettersOK (L : ℕ) (ws : List (List ℕ)) : Bool :=
  ws.all fun w => w.all fun c => Nat.blt c L

end CFSG.Certificates.CosetEnumeration

end

namespace CFSG.Certificates.CosetEnumeration
variable {G : Type*} [Group G]

public theorem evalWord_append (gen : ℕ → G) (u v : List ℕ) :
    evalWord gen (u ++ v) = evalWord gen u * evalWord gen v := by
  simp [evalWord, List.map_append, List.prod_append]

end CFSG.Certificates.CosetEnumeration

namespace CFSG.YGroups.Y442Tw
open CFSG.Certificates.CosetEnumeration

public theorem evalWord_parity (w : List ℕ) :
    evalWord (fun _ => Multiplicative.ofAdd (1 : ZMod 2)) w =
      Multiplicative.ofAdd (w.length : ZMod 2) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [evalWord_cons, ih, List.length_cons, Nat.cast_succ, ← ofAdd_add, add_comm]

end CFSG.YGroups.Y442Tw

namespace CFSG.KC.B433Alt
open CFSG.Certificates.CosetEnumeration

public theorem evalWord_comp {G : Type*} [Group G] (g : ℕ → G) (f : ℕ → ℕ) (w : List ℕ) :
    evalWord (fun c => g (f c)) w = evalWord g (w.map f) := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [evalWord_cons, List.map_cons, evalWord_cons, ih]

end CFSG.KC.B433Alt

namespace CFSG.HardMathSupport.Dickson.I271.TabFi23O7
open CFSG.Certificates.CosetEnumeration

public theorem evalWord_const {G : Type*} [Group G] (a : G) (w : List ℕ) :
    evalWord (fun _ => a) w = a ^ w.length := by
  induction w with
  | nil => simp
  | cons c w ih => rw [evalWord_cons, ih, List.length_cons, pow_succ']

end CFSG.HardMathSupport.Dickson.I271.TabFi23O7

namespace CFSG.LargeExtraspecial.AS35QCo
variable {A : Type*} {B : Type*} [Group A] [Group B] (f : A →* B)

public theorem map_sq_of {a : A} (h : a * a = 1) : f a * f a = 1 := by
  rw [← map_mul, h, map_one]

end CFSG.LargeExtraspecial.AS35QCo

namespace CFSG.YGroups.Y443
open CFSG.Certificates.CosetEnumeration (evalWord evalWord_nil evalWord_cons evalWord_append)

public theorem evalWord_replicate_flatten {G : Type*} [Group G] (g : ℕ → G) (w : List ℕ) (n : ℕ) :
    evalWord g (List.replicate n w).flatten = (evalWord g w) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, evalWord_append, ih, pow_succ']

end CFSG.YGroups.Y443

namespace CFSG.Monster.Existence.B433Cover
open CFSG.Certificates.CosetEnumeration (evalWord evalWord_nil evalWord_cons)
variable {G : Type*} {H : Type*} [Group G] [Group H]

public theorem _root_.CFSG.KC.B433Alt.omS_map_evalWord (f : G →* H) (gen : ℕ → G) (w : List ℕ) :
    f (evalWord gen w) = evalWord (fun l => f (gen l)) w := by
  induction w with
  | nil => simp
  | cons a w ih => rw [evalWord_cons, evalWord_cons, map_mul, ih]

end CFSG.Monster.Existence.B433Cover

namespace CFSG.Monster.Existence.B433Cover
open CFSG.Certificates.CosetEnumeration (evalWord evalWord_nil evalWord_cons)
variable {G : Type*} [Group G]

public theorem _root_.CFSG.KC.B433Alt.omS_evalWord_congr {gen gen' : ℕ → G} {w : List ℕ} (h : ∀ l ∈ w, gen l = gen' l) :
    evalWord gen w = evalWord gen' w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [evalWord_cons, evalWord_cons, h a List.mem_cons_self,
      ih fun l hl => h l (List.mem_cons_of_mem _ hl)]

end CFSG.Monster.Existence.B433Cover

namespace CFSG.Certificates.TwDce.Core
open CFSG.Certificates.CosetEnumeration
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Monster.GMS.R433Cover.evalWord_reverse_inv {x : ℕ → G} (hx : ∀ c, x c * x c = 1) (l : List ℕ) :
    evalWord x l.reverse = (evalWord x l)⁻¹ := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.reverse_cons, CosetEnumeration.evalWord_append, ih, evalWord_cons, evalWord_cons, evalWord_nil, mul_one,
      mul_inv_rev, inv_eq_of_mul_eq_one_left (hx c)]

end CFSG.Certificates.TwDce.Core

namespace CFSG.YGroups.Y443
open CFSG.Certificates.CosetEnumeration (evalWord evalWord_nil evalWord_cons evalWord_append)

public theorem evalWord_pair {G : Type*} [Group G] (g : ℕ → G) (s t m : ℕ) :
    evalWord g (List.replicate m [s, t]).flatten = (g s * g t) ^ m := by
  rw [evalWord_replicate_flatten, evalWord_cons, evalWord_cons, evalWord_nil, mul_one]

end CFSG.YGroups.Y443
