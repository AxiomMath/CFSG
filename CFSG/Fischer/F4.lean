module

public import Mathlib

public section

namespace CFSG.Fischer

structure F4 where
  code : Fin 4
deriving DecidableEq, Fintype

namespace F4

@[expose] def add (x y : F4) : F4 := ⟨x.code ^^^ y.code⟩

@[expose] def mulCode (x y : Fin 4) : Fin 4 :=
  let a0 := x.val % 2
  let a1 := x.val / 2
  let b0 := y.val % 2
  let b1 := y.val / 2
  ⟨(a0 * b0 + a1 * b1) % 2 + 2 * ((a0 * b1 + a1 * b0 + a1 * b1) % 2), by omega⟩

@[expose] def mul (x y : F4) : F4 := ⟨mulCode x.code y.code⟩

instance : Zero F4 := ⟨⟨0⟩⟩
instance : One F4 := ⟨⟨1⟩⟩
instance : Add F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨add⟩
instance : Inv F4 := ⟨fun x => mul x x⟩
instance : Div F4 := ⟨fun x y => mul x (mul y y)⟩

@[expose] def ω : F4 := ⟨2⟩

theorem add_def (x y : F4) : x + y = add x y := rfl
theorem mul_def (x y : F4) : x * y = mul x y := rfl

instance : CommRing F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := by decide
  right_distrib := by decide
  neg_add_cancel := by decide
  mul_comm := by decide
  sub_eq_add_neg := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

instance : Field F4 where
  mul_inv_cancel := by decide
  inv_zero := by decide
  exists_pair_ne := ⟨0, 1, by decide⟩
  div_eq_mul_inv := by decide
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

theorem card : Fintype.card F4 = 4 := by decide

theorem two_eq_zero : (2 : F4) = 0 := by decide

instance : CharP F4 2 := by
  rw [CharP.charP_iff_prime_eq_zero Nat.prime_two]
  exact two_eq_zero

theorem sq_sq : ∀ x : F4, (x ^ 2) ^ 2 = x := by decide

end F4

noncomputable def F4.equivGaloisField : F4 ≃+* GaloisField 2 2 :=
  letI : Algebra (ZMod 2) F4 := ZMod.algebra F4 2
  (GaloisField.algEquivGaloisFieldOfFintype 2 2 (by rw [F4.card]; norm_num)).toRingEquiv

end CFSG.Fischer

end

namespace CFSG.ComponentClassification.WittDesign
open CFSG.Fischer
open Matrix

public theorem _root_.CFSG.EvenSmallLie.UnitarySix.YamadaSec3.card_SL3F4 : Nat.card (Matrix.SpecialLinearGroup (Fin 3) F4) = 60480 := by
  rw [card_SL_field, F4.card, Fin.prod_univ_three]
  norm_num

end CFSG.ComponentClassification.WittDesign

namespace CFSG.LocalAnalysis.GLTheoremA.KU6Cent
open CFSG.Fischer

public theorem pow_three_of_units (c : F4ˣ) : (c : F4) ^ 3 = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one (c : F4) c.ne_zero
  rw [CFSG.Fischer.F4.card] at h
  exact h

end CFSG.LocalAnalysis.GLTheoremA.KU6Cent

namespace CFSG.LargeExtraspecial.SMod20.Aut
open CFSG.Fischer

public theorem sub_eq_add_F4 (x y : F4) : x - y = x + y := by
  revert x y
  decide

end CFSG.LargeExtraspecial.SMod20.Aut

namespace CFSG.Quasithin.F112R.St84.Heis
open CFSG.Fischer
open scoped commutatorElement

public theorem F4.ext_code {x y : F4} (h : x.code = y.code) : x = y := by
  cases x; cases y; simpa using h

end CFSG.Quasithin.F112R.St84.Heis

namespace CertificateChecks.Batch16005
open CFSG
open CFSG.Fischer (F4)
open CFSG
open CFSG.Fischer (F4)

public theorem ringEquiv_F4_cases_2 : ∀ x : F4, x = 0 ∨ x = 1 ∨ x = F4.ω ∨ x = 1 + F4.ω := by
  decide +kernel

end CertificateChecks.Batch16005

namespace CFSG.LocalAnalysis.GLTheoremA.KU6Cent

public theorem F4_pow_four (x : CFSG.Fischer.F4) : x ^ 4 = x := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, CFSG.Fischer.F4.sq_sq x]

end CFSG.LocalAnalysis.GLTheoremA.KU6Cent

namespace CFSG.EvenSmallLie.UnitarySix.YamadaSec3
open Matrix
open CFSG.Fischer
open scoped MatrixGroups

public theorem card_SL2F4 : Nat.card SL(2, F4) = 60 := by
  rw [Matrix.card_SL_field, F4.card]
  simp [Fin.prod_univ_two]

end CFSG.EvenSmallLie.UnitarySix.YamadaSec3

namespace CFSG.KC.U62P.Snd
open CFSG.Fischer

public theorem _root_.CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.F4_unit_cases : ∀ c : F4, c ≠ 0 → c = 1 ∨ c = F4.ω ∨ c = F4.ω * F4.ω := by decide

end CFSG.KC.U62P.Snd

namespace CFSG.EvenSmallLie.UnitarySix.YamadaN2
open CFSG.Fischer

public theorem add_self_F4 (x : F4) : x + x = 0 := CharTwo.add_self_eq_zero x

end CFSG.EvenSmallLie.UnitarySix.YamadaN2

namespace CFSG.RankThree.Native.Fi22U
open CFSG.Fischer
open Matrix

public theorem fi22Mat3_add_self (A : Matrix (Fin 3) (Fin 3) F4) : A + A = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (A i j)

end CFSG.RankThree.Native.Fi22U

namespace CFSG.KC.Misc.Lines
open CFSG.Fischer

public theorem _root_.CFSG.Quasithin.SimsF5.mk_cube : ∀ c : F4, c ≠ 0 → c * c * c = 1 := by decide

end CFSG.KC.Misc.Lines

namespace CFSG.Sporadic.Fi22
open CFSG.Fischer

public theorem _root_.CFSG.AGLEmbedding.norm_one4 : ∀ c : F4, c ≠ 0 → c ^ 2 * c = 1 := by decide

end CFSG.Sporadic.Fi22

namespace CFSG.Fischer

public theorem _root_.CFSG.AGLEmbedding.code_val_lt (x : F4) : x.code.val < 4 := x.code.isLt

end CFSG.Fischer

namespace CFSG.EvenSmallLie.UnitarySix.YamadaN2

public theorem _root_.CFSG.LinearGroups.F4_ω_ne_zero : CFSG.Fischer.F4.ω ≠ 0 := fun h => by
  have := congrArg CFSG.Fischer.F4.code h
  exact absurd this (by decide)

end CFSG.EvenSmallLie.UnitarySix.YamadaN2

namespace CFSG.Fischer

public theorem _root_.CFSG.AGLEmbedding.code_val_eq_zero_iff (x : F4) : x.code.val = 0 ↔ x = 0 := by
  revert x; decide

end CFSG.Fischer

namespace CFSG.Fischer

public theorem _root_.CFSG.Monster.B.Classical.Plane.cube_eq_one_of_ne_zero : ∀ c : F4, c ≠ 0 → c * c ^ 2 = 1 := by decide

end CFSG.Fischer

namespace CFSG.Fischer

public theorem _root_.CFSG.SeitzReduction.LinearPilot.f4_eq_zero_of_sq_eq : ∀ c : F4, c ^ 2 = c → c ≠ 1 → c = 0 := by decide

end CFSG.Fischer

namespace CFSG.Fischer

public theorem polar_key : ∀ a : F4, a + a ^ 2 = 0 → F4.ω ^ 2 * a + F4.ω * a ^ 2 = 0 → a = 0 := by
  decide

end CFSG.Fischer

namespace CFSG.Fischer

public theorem unit_pow_six : ∀ c : F4, c ≠ 0 → c ^ 6 = 1 := by decide

end CFSG.Fischer

namespace CFSG.Fischer

public theorem _root_.CFSG.Quasithin.H.L34Z.f4_eq_of_code {x y : F4} (h : x.code.val = y.code.val) : x = y := by
  cases x; cases y; simp only [F4.mk.injEq]; exact Fin.ext h

end CFSG.Fischer

namespace CFSG.LieType.Multipliers.G24
open CFSG.Fischer

public theorem _root_.CFSG.EvenSporadicStandard.Induction.nonempty_ringEquiv_F4' {K : Type} [Field K] (hK : Nat.card K = 4) :
    Nonempty (K ≃+* F4) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have : Fintype K := Fintype.ofFinite K
  exact ⟨FiniteField.ringEquivOfCardEq (by rw [Fintype.card_eq_nat_card, hK, F4.card])⟩

end CFSG.LieType.Multipliers.G24

namespace CFSG.Sporadic.Co2Smith
open CFSG.Fischer

public theorem F4.eq_iff_code (x y : F4) : x = y ↔ x.code = y.code := by
  cases x
  cases y
  simp

end CFSG.Sporadic.Co2Smith

namespace CFSG.EvenSmallLie.UnitarySix.YamadaPar
open CFSG.Fischer

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.CatB.I2016U6.F4_card_four : Nat.card F4 = 4 := by
  rw [Nat.card_eq_fintype_card]; rfl

end CFSG.EvenSmallLie.UnitarySix.YamadaPar

namespace CFSG.Fischer

public theorem _root_.CFSG.Quasithin.H13.Ch9.L34Q.code_val_add (x y : F4) : (x + y).code.val = x.code.val ^^^ y.code.val := by
  revert x y; decide

end CFSG.Fischer

namespace CFSG.Quasithin.H13
open scoped Matrix
variable {K : Type} [Field K] [Finite K]

public theorem _root_.CFSG.EvenSmallLie.UnitarySix.YamadaPar.exists_ringEquiv_F4 (hK : Nat.card K = 4) : Nonempty (K ≃+* CFSG.Fischer.F4) := by
  have : Fintype K := Fintype.ofFinite K
  exact ⟨FiniteField.ringEquivOfCardEq (by rw [← Nat.card_eq_fintype_card, hK,
    CFSG.Fischer.F4.card])⟩

end CFSG.Quasithin.H13

namespace CFSG.LocalAnalysis.GLTheoremA.CatB.U42Cat
open CFSG.Fischer

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.KU6Cent.F4_omega_pow_three : (F4.ω : F4) ^ 3 = 1 := by
  decide

end CFSG.LocalAnalysis.GLTheoremA.CatB.U42Cat

namespace CFSG.EvenSmallLie.UnitarySix.YamadaN2

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.KU6Cent.F4_omega_ne_one : CFSG.Fischer.F4.ω ≠ 1 := fun h => by
  have := congrArg CFSG.Fischer.F4.code h
  exact absurd this (by decide)

end CFSG.EvenSmallLie.UnitarySix.YamadaN2

namespace CFSG.Quasithin.H13
open CFSG.Fischer
open scoped Matrix MatrixGroups

public theorem f4_add_add_self : ∀ x y : F4, x + y + (y + x) = 0 := by decide

end CFSG.Quasithin.H13

namespace CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.L44Sylow
open CFSG.Fischer
open scoped MatrixGroups

public theorem F4_mul_self_eq_one_imp : ∀ x : F4, x * x = 1 → x = 1 := by decide

end CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.L44Sylow

namespace CFSG.Quasithin.H13.Sec53L3
open CFSG.Fischer

public theorem f4_one_add_one : (1 : F4) + 1 = 0 := by decide

end CFSG.Quasithin.H13.Sec53L3

namespace CFSG.Quasithin.F112R.St84.J2Model
open CFSG.Fischer
open scoped commutatorElement

public theorem code_ω : (F4.ω.code : ℕ) = 2 := rfl

end CFSG.Quasithin.F112R.St84.J2Model

namespace CFSG.Quasithin.H13
open CFSG.Fischer
open scoped Matrix

public theorem card_GL_F4 : Nat.card (GL (Fin 2) F4) = 180 := by
  rw [Matrix.card_GL_field, F4.card]
  simp [Fin.prod_univ_two]

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13.L1442
open CFSG.Fischer

public theorem f4_neg_eq_self (x : F4) : -x = x := rfl

end CFSG.Quasithin.H13.L1442

namespace CFSG.LocalAnalysis.GLTheoremA.CatB.U42Cat
open CFSG.Fischer

public theorem primRoot_omega : IsPrimitiveRoot (F4.ω) 3 := by
  have hω3 : F4.ω ^ 3 = 1 := by rfl
  have hω1 : F4.ω ≠ 1 := by
    intro h
    exact absurd (congrArg F4.code h) (by decide)
  exact IsPrimitiveRoot.mk hω3 fun l hl => by
    have hord : orderOf (F4.ω) = 3 := orderOf_eq_prime hω3 hω1
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hl

end CFSG.LocalAnalysis.GLTheoremA.CatB.U42Cat

namespace CFSG.Fischer

public theorem code_ω_pow : ∀ i : Fin 3, (F4.ω ^ (i : ℕ)).code.val = i.val + 1 := by decide

end CFSG.Fischer

namespace CFSG.LocalAnalysis.GLTheoremA.CatB.U42Cat
open CFSG.Fischer

public theorem F4_pow_three_eq_one {c : F4} (hc : c ≠ 0) : c ^ 3 = 1 := by
  fin_cases c <;> first | rfl | exact absurd rfl hc

end CFSG.LocalAnalysis.GLTheoremA.CatB.U42Cat

namespace CFSG.Monster.B.Classical.ThreePlane
open CFSG.Fischer
open scoped LinearAlgebra.Projectivization MatrixGroups Matrix Pointwise

public theorem sq_add_F4 : ∀ a b : F4, (a + b) ^ 2 = a ^ 2 + b ^ 2 := by decide

end CFSG.Monster.B.Classical.ThreePlane

namespace CFSG.Quasithin.H13.NQCat.A314D
open CFSG.Fischer
open scoped commutatorElement

public theorem f4_eq_one_of_sq {r : F4} (hr : r ^ 2 = 1) : r = 1 := by
  have h : (r - 1) ^ 2 = 0 := by
    rw [sub_sq, hr]
    have h2 : (2 : F4) = 0 := F4.two_eq_zero
    linear_combination (1 - r) * h2
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)

end CFSG.Quasithin.H13.NQCat.A314D

namespace CFSG.Monster.B.Classical.UnitarySix
open CFSG.Fischer

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.KU6Cent.units_cube (a : F4ˣ) : a ^ 3 = 1 := by
  have h : ∀ c : F4, c ≠ 0 → c ^ 3 = 1 := by decide
  exact Units.ext (by rw [Units.val_pow_eq_pow_val, h _ a.ne_zero, Units.val_one])

end CFSG.Monster.B.Classical.UnitarySix

namespace CFSG.AGLEmbedding
open CFSG.Fischer

public theorem _root_.CFSG.Quasithin.H13.Ch9.L34N.card_F4_eq : Nat.card F4 = (2 ^ 1) ^ 2 := by
  rw [Nat.card_eq_fintype_card, F4.card]
  norm_num

end CFSG.AGLEmbedding

namespace CFSG.ComponentClassification.WittDesign
open CFSG.Fischer
open Matrix

public theorem card_GL : Nat.card (GL (Fin 3) F4) = 181440 := by
  rw [card_GL_field, F4.card]
  decide

end CFSG.ComponentClassification.WittDesign

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck159
variable {F : Type} [Field F]

public theorem exists_orderOf_nine [Finite F] (h9 : 9 ∣ Nat.card Fˣ) :
    ∃ lam : Fˣ, orderOf lam = 9 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Nat.card Fˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  refine ⟨g ^ (Nat.card Fˣ / 9), ?_⟩
  have h0 : orderOf g ≠ 0 := by rw [hord]; exact Nat.card_pos.ne'
  have := orderOf_pow_orderOf_div h0 (n := 9) (by rwa [hord])
  rwa [hord] at this

end CFSG.RankThree.PartTwo.Sec15.Liebeck159

namespace CFSG.ComponentClassification.AS81.OstromWagner
open CFSG.Fischer

public theorem F4_cases : ∀ x : F4, x = 0 ∨ x = 1 ∨ x = F4.ω ∨ x = F4.ω * F4.ω := by
  decide

end CFSG.ComponentClassification.AS81.OstromWagner

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC326.SL3G

public theorem exists_primitiveRoot_three {K : Type} [Field K] [Finite K]
    (h3 : 3 ∣ Nat.card K - 1) : ∃ ω : K, IsPrimitiveRoot ω 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd : 3 ∣ Nat.card Kˣ := by rwa [Nat.card_units]
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 3 hdvd
  have hzp : IsPrimitiveRoot z 3 := by
    have := IsPrimitiveRoot.orderOf z
    rwa [hz] at this
  exact ⟨(z : K), IsPrimitiveRoot.coe_units_iff.mpr hzp⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC326.SL3G

namespace CFSG.KD.G24B
open CFSG.Fischer

public theorem code_one : (1 : F4).code.val = 1 := by decide

end CFSG.KD.G24B

namespace CFSG.LargeExtraspecial.SMod20.Aut
open CFSG.Fischer

public theorem F4_cases : ∀ x : F4, x = 0 ∨ x = 1 ∨ x = F4.ω ∨ x = F4.ω + 1 := by decide

end CFSG.LargeExtraspecial.SMod20.Aut

namespace CFSG.Monster.B.Classical.ThreePlane
open CFSG.Fischer
open scoped LinearAlgebra.Projectivization MatrixGroups Matrix Pointwise

public theorem cube_eq_one : ∀ a : F4, a ≠ 0 → a ^ 3 = 1 := by decide

end CFSG.Monster.B.Classical.ThreePlane
