module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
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

structure GF8 where
  val : Fin 8

instance : DecidableEq GF8 := fun a b =>
  if h : a.val = b.val then isTrue (by cases a; cases b; simp_all)
  else isFalse (fun e => h (e ▸ rfl))

namespace GF8

@[expose] def ofNat' (n : ℕ) : GF8 := ⟨⟨n % 8, Nat.mod_lt n (by norm_num)⟩⟩

@[expose] def toNat (a : GF8) : ℕ := a.val.val

@[expose] def mulNat (a b : ℕ) : ℕ :=
  let r := (if b &&& 1 = 1 then a else 0) ^^^ (if b &&& 2 = 2 then a <<< 1 else 0) ^^^
    (if b &&& 4 = 4 then a <<< 2 else 0)
  let r := if r &&& 16 = 16 then r ^^^ 22 else r
  if r &&& 8 = 8 then r ^^^ 11 else r

instance : Zero GF8 := ⟨ofNat' 0⟩

instance : One GF8 := ⟨ofNat' 1⟩

instance : Add GF8 := ⟨fun a b => ofNat' (a.toNat ^^^ b.toNat)⟩

instance : Neg GF8 := ⟨fun a => a⟩

instance : Mul GF8 := ⟨fun a b => ofNat' (mulNat a.toNat b.toNat)⟩

instance : Inv GF8 :=
  ⟨fun a => ofNat' (mulNat (mulNat a.toNat a.toNat) (mulNat (mulNat a.toNat a.toNat)
    (mulNat a.toNat a.toNat)))⟩

instance : Fintype GF8 :=
  Fintype.ofEquiv (Fin 8) ⟨GF8.mk, GF8.val, fun _ => rfl, fun _ => rfl⟩

instance : Field GF8 :=
  Field.ofMinimalAxioms GF8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end GF8

end CFSG.Quasithin

end

namespace CFSG.KC.G28
open CFSG.Quasithin
open scoped Matrix

public theorem gf8_add_self : ∀ c : GF8, c + c = 0 := by decide

end CFSG.KC.G28

namespace CFSG.KC.D42K
open CFSG.Quasithin

public theorem toNat_add (a b : GF8) : (a + b).toNat = a.toNat ^^^ b.toNat := by
  revert a b
  decide

end CFSG.KC.D42K

namespace CFSG.AGLEmbedding.KFactProofs.G28
open CFSG.Quasithin
set_option linter.unusedSectionVars false

public theorem add_self_mat (A : Matrix (Fin 6) (Fin 6) GF8) : A + A = 0 := by
  have h : ∀ a : GF8, a + a = 0 := by decide
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply]
  exact h _

end CFSG.AGLEmbedding.KFactProofs.G28

namespace CFSG.RankThree.PartTwo.Sec4.Item434D42
open CFSG.Quasithin
open scoped LinearAlgebra.Projectivization

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.Item434G28.ofNat'_toNat' (a : GF8) : GF8.ofNat' a.toNat = a := by
  obtain ⟨⟨v, hv⟩⟩ := a
  simp only [GF8.ofNat', GF8.toNat, Nat.mod_eq_of_lt hv]

end CFSG.RankThree.PartTwo.Sec4.Item434D42

namespace CFSG.AGLEmbedding.ChevOuter.GF64
open CFSG.Quasithin

public theorem two_eq_zero8 : (2 : GF8) = 0 := by decide

end CFSG.AGLEmbedding.ChevOuter.GF64

namespace CFSG.AGLEmbedding.KFactProofs.Sp48
open CFSG.Quasithin

public theorem card_gf8 : Nat.card GF8 = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

end CFSG.AGLEmbedding.KFactProofs.Sp48

namespace CFSG.RepresentationTheory.SL2NatSum
open CFSG.Quasithin (GF8)
open scoped MatrixGroups

public theorem _root_.CFSG.AGLEmbedding.KFactProofs.G28.SU.fintype_card_gf8 : Fintype.card GF8 = 8 := by decide +kernel

end CFSG.RepresentationTheory.SL2NatSum

namespace CFSG.RankThree.PartTwo.Sec4.Item434D42
open CFSG.Quasithin
open scoped LinearAlgebra.Projectivization

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.Item434G28.toNat_lt' (a : GF8) : a.toNat < 8 := a.val.isLt

end CFSG.RankThree.PartTwo.Sec4.Item434D42

namespace CFSG.AGLEmbedding.KFactProofs.Sp48
open CFSG.Quasithin

public theorem ofNat_mulNat {a b : ℕ} (ha : a < 8) (hb : b < 8) :
    GF8.ofNat' (GF8.mulNat a b) = GF8.ofNat' a * GF8.ofNat' b := by
  show _ = GF8.ofNat' (GF8.mulNat (GF8.ofNat' a).toNat (GF8.ofNat' b).toNat)
  simp [GF8.ofNat', GF8.toNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

end CFSG.AGLEmbedding.KFactProofs.Sp48

namespace CFSG.AGLEmbedding.KFactProofs.Sp48
open CFSG.Quasithin

public theorem ofNat_inj {x y : ℕ} (hx : x < 8) (hy : y < 8) (h : GF8.ofNat' x = GF8.ofNat' y) :
    x = y := by
  simp only [GF8.ofNat', GF8.mk.injEq, Fin.mk.injEq, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy] at h
  exact h

end CFSG.AGLEmbedding.KFactProofs.Sp48

namespace CFSG.AGLEmbedding.KFactProofs.Sp48
open CFSG.Quasithin

public theorem mulNat_lt {a b : ℕ} (ha : a < 8) (hb : b < 8) : GF8.mulNat a b < 8 := by
  have h : ∀ a : Fin 8, ∀ b : Fin 8, GF8.mulNat a b < 8 := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩

end CFSG.AGLEmbedding.KFactProofs.Sp48

namespace CFSG.AGLEmbedding.KFactProofs.Sp48
open CFSG.Quasithin

public theorem ofNat_xor {a b : ℕ} (ha : a < 8) (hb : b < 8) :
    GF8.ofNat' (a ^^^ b) = GF8.ofNat' a + GF8.ofNat' b := by
  show _ = GF8.ofNat' ((GF8.ofNat' a).toNat ^^^ (GF8.ofNat' b).toNat)
  simp [GF8.ofNat', GF8.toNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

end CFSG.AGLEmbedding.KFactProofs.Sp48

namespace CFSG.Quasithin.Background.Harris.R1

public theorem gf8_sub_eq_add (x y : GF8) : x - y = x + y := by
  rw [sub_eq_add_neg]
  rfl

end CFSG.Quasithin.Background.Harris.R1
