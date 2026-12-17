module

public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace CFSG.LocalAnalysis.ComponentInitial

structure UnitaryFieldData (p f : ℕ) (K : Type*) [Field K] : Prop where
  prime : p.Prime
  one_le : 1 ≤ f
  card : Nat.card K = p ^ (2 * f)

namespace UnitaryFieldData

variable {p f : ℕ} {K : Type*} [Field K]

theorem finite (h : UnitaryFieldData p f K) : Finite K :=
  Nat.finite_of_card_ne_zero (by rw [h.card]; exact pow_ne_zero _ h.prime.ne_zero)

theorem charP (h : UnitaryFieldData p f K) : CharP K p := by
  have := h.finite
  have := Fintype.ofFinite K
  have : Fact p.Prime := ⟨h.prime⟩
  exact charP_of_card_eq_prime_pow (f := 2 * f) (by rw [← Nat.card_eq_fintype_card, h.card])

@[expose] noncomputable def bar (h : UnitaryFieldData p f K) : K →+* K :=
  have : Fact p.Prime := ⟨h.prime⟩
  have : CharP K p := h.charP
  iterateFrobenius K p f

theorem bar_apply (h : UnitaryFieldData p f K) (c : K) : h.bar c = c ^ p ^ f := rfl

theorem bar_bar (h : UnitaryFieldData p f K) (c : K) : h.bar (h.bar c) = c := by
  have := h.finite
  have := Fintype.ofFinite K
  rw [bar_apply, bar_apply, ← pow_mul, ← pow_add, ← two_mul, ← h.card, Nat.card_eq_fintype_card,
    FiniteField.pow_card]

theorem exists_bar_ne (h : UnitaryFieldData p f K) : ∃ c : K, h.bar c ≠ c := by
  classical
  have := h.finite
  have := Fintype.ofFinite K
  have hq : 1 < p ^ f := Nat.one_lt_pow (by have := h.one_le; omega) h.prime.one_lt
  by_contra! hc
  have hP := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (Polynomial.X ^ p ^ f - Polynomial.X : Polynomial K) (f := id) Function.injective_id
    (fun a => by simp [← bar_apply h, hc a])
    (by
      rw [Polynomial.natDegree_X_pow_sub_X hq, ← Nat.card_eq_fintype_card, h.card,
        pow_mul']
      nlinarith)
  have hdeg := Polynomial.natDegree_X_pow_sub_X (R := K) hq
  rw [hP, Polynomial.natDegree_zero] at hdeg
  omega

@[expose] noncomputable def fixedField (h : UnitaryFieldData p f K) : Subfield K :=
  h.bar.eqLocusField (RingHom.id K)

@[expose] noncomputable def trace (h : UnitaryFieldData p f K) (c : K) : K := c + h.bar c

@[expose] noncomputable def norm (h : UnitaryFieldData p f K) (c : K) : K := c * h.bar c

@[expose] noncomputable def traceZero (h : UnitaryFieldData p f K) : AddSubgroup K :=
  (AddMonoidHom.id K + h.bar.toAddMonoidHom).ker

theorem mem_fixedField (h : UnitaryFieldData p f K) {c : K} : c ∈ h.fixedField ↔ h.bar c = c :=
  Iff.rfl

theorem mem_traceZero (h : UnitaryFieldData p f K) {c : K} : c ∈ h.traceZero ↔ h.trace c = 0 :=
  Iff.rfl

end UnitaryFieldData

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.RankThree.GF2n.Smith81

end CFSG.RankThree.GF2n.Smith81

namespace CFSG.ASVolI

public theorem _root_.CFSG.wd_zmod2_mul_eq_one : ∀ a b : ZMod 2, a * b = 1 → a = 1 ∧ b = 1 := by decide

end CFSG.ASVolI

namespace CFSG.RankThree.PartOne.SLB4B.RadicalU
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
variable {K : Type} [Field K]

public theorem three_eq_zero_of_data (h : UnitaryFieldData 3 1 K) : (3 : K) = 0 := by
  have : CharP K 3 := h.charP
  exact_mod_cast CharP.cast_eq_zero K 3

end CFSG.RankThree.PartOne.SLB4B.RadicalU

namespace CFSG.GH74.Generic.S45.Uni
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)

end CFSG.GH74.Generic.S45.Uni

namespace CFSG.LocalAnalysis.GLTheoremA.HDescUniRes
open CFSG.LocalAnalysis.ComponentInitial
variable {K : Type} [Field K] [CharP K 2] [Finite K]

omit [CharP K 2] [Finite K] in
public theorem _root_.CFSG.HardMathSupport.Dickson.Bal207.u62lb_card_units (h : UnitaryFieldData 2 1 K) : Nat.card Kˣ = 3 := by
  have := Nat.card_units K
  rw [h.card] at this
  simpa using this

end CFSG.LocalAnalysis.GLTheoremA.HDescUniRes

namespace CFSG.HardMathSupport.Foote.E27.Uni
open CFSG.LocalAnalysis.ComponentInitial
variable {E : Type} [Field E]

public theorem _root_.CFSG.LocalAnalysis.ComponentInitial.UnitaryFourCover.bar_apply_two (hU : UnitaryFieldData 2 1 E) (x : E) : hU.bar x = x ^ 2 := by
  rw [hU.bar_apply]; norm_num

end CFSG.HardMathSupport.Foote.E27.Uni

namespace CFSG.LocalAnalysis.GLTheoremA.CatB.U42Cat.E81C
open CFSG.LocalAnalysis.ComponentInitial
variable {K : Type} [Field K]

public theorem _root_.CFSG.LocalAnalysis.ComponentInitial.UnitarySixFieldTwoAut.natCard_eq_four (h : UnitaryFieldData 2 1 K) : Nat.card K = 4 :=
  h.card.trans (by norm_num)

end CFSG.LocalAnalysis.GLTheoremA.CatB.U42Cat.E81C

namespace CFSG.LocalAnalysis.GLTheoremA.HDescUniRes
open CFSG.LocalAnalysis.ComponentInitial
variable {K : Type} [Field K]

public theorem u6cPow3 (h : UnitaryFieldData 2 1 K) {c : K} (hc : c ≠ 0) : c ^ 3 = 1 := by
  have := h.finite
  have := Fintype.ofFinite K
  have hcard : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card, h.card]
    norm_num
  have := FiniteField.pow_card_sub_one_eq_one c hc
  rwa [hcard] at this

end CFSG.LocalAnalysis.GLTheoremA.HDescUniRes

namespace CFSG.HardMathSupport.Curtis.UnitaryLevi
open CFSG.LocalAnalysis.ComponentInitial
open scoped Pointwise
variable {K : Type} [Field K] (h : UnitaryFieldData 2 1 K)

end CFSG.HardMathSupport.Curtis.UnitaryLevi

namespace CFSG.Quasithin.SimsG4

public theorem _root_.CFSG.RankThree.GF2n.Stroth80.endgJ_two_dvd_card (F : Type) [Field F] [Finite F] [CharP F 2] : 2 ∣ Nat.card F := by
  have := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  rw [Nat.card_eq_fintype_card, hn]
  exact dvd_pow_self 2 n.pos.ne'

end CFSG.Quasithin.SimsG4

namespace CFSG.Quasithin.H13.L32A

end CFSG.Quasithin.H13.L32A

namespace CFSG.GH74.Generic.S45.Uni
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)

public theorem exists_bar_neg : ∃ θ : K, θ ≠ 0 ∧ h.bar θ = -θ := by
  obtain ⟨c, hc⟩ := h.exists_bar_ne
  refine ⟨c - h.bar c, sub_ne_zero.2 (Ne.symm hc), ?_⟩
  rw [map_sub, h.bar_bar]
  ring

end CFSG.GH74.Generic.S45.Uni

namespace CFSG.StandardType.QTwo
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
public theorem qTwoNGB_ufd (hK : Nat.card K = 4) :
    CFSG.LocalAnalysis.ComponentInitial.UnitaryFieldData 2 1 K :=
  ⟨Nat.prime_two, le_refl 1, by rw [hK]; norm_num⟩

end CFSG.StandardType.QTwo

namespace CFSG.RankThree.GF2n.Tim81.TIModule
variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]

public theorem natCard_quotient_lt_of_ne_bot {U : Submodule (ZMod 2) W} (hU : U ≠ ⊥) :
    Nat.card (W ⧸ U) < Nat.card W := by
  obtain ⟨x, hx, hx0⟩ : ∃ x : W, x ∈ U ∧ x ≠ 0 := by
    simpa [Submodule.eq_bot_iff] using hU
  have : Nontrivial U := ⟨⟨x, hx⟩, ⟨0, U.zero_mem⟩, fun h => hx0 (congrArg Subtype.val h)⟩
  have : Finite (W ⧸ U) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective U)
  have h1 : 1 < Nat.card U := Finite.one_lt_card
  rw [Submodule.card_eq_card_quotient_mul_card U]
  exact (Nat.lt_mul_iff_one_lt_left Nat.card_pos).2 h1

end CFSG.RankThree.GF2n.Tim81.TIModule

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
open CFSG.LocalAnalysis.ComponentInitial
open scoped commutatorElement

public theorem _root_.CFSG.StandardType.kitTame_finite_generalLinearGroup {ℓ f' : ℕ} {E : Type} [Field E]
    (hE : UnitaryFieldData ℓ f' E) {W : Type*} [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] : Finite (LinearMap.GeneralLinearGroup E W) := by
  have := hE.finite
  have : Finite W := Module.finite_of_finite E
  have : Finite (Module.End E W) :=
    Finite.of_injective _ (DFunLike.coe_injective (F := W →ₗ[E] W))
  exact Finite.of_injective _ Units.val_injective

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.LocalAnalysis.ComponentInitial
variable {ℓ : ℕ} {f : ℕ} {K : Type} [Field K] {h : UnitaryFieldData ℓ f K}

public theorem _root_.CFSG.HardMathSupport.Malle.E27Lie.card_units_eq_three_of_pow_eq_two (h : UnitaryFieldData ℓ f K) (hq : ℓ ^ f = 2) : Nat.card Kˣ = 3 := by
  have := h.finite
  rw [Nat.card_units, h.card, pow_mul', hq]
  norm_num

end CFSG.HardMathSupport.Timmesfeld.CrossChar

namespace CFSG.RankThree.PartTwo.Sec4.WitnessU4
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K]

public theorem unitaryNorm_pow (h : UnitaryFieldData p f K) (x : K) (k : ℕ) :
    h.norm (x ^ k) = h.norm x ^ k := by
  simp only [UnitaryFieldData.norm, map_pow, mul_pow]

end CFSG.RankThree.PartTwo.Sec4.WitnessU4

namespace CFSG.Quasithin.SteinbergCD
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K]

public theorem bar_one_apply (h : UnitaryFieldData p f K) (i j : Fin 3) :
    h.bar ((1 : Matrix (Fin 3) (Fin 3) K) j i) = (1 : Matrix (Fin 3) (Fin 3) K) i j := by
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

end CFSG.Quasithin.SteinbergCD

namespace CFSG.LocalAnalysis.ComponentInitial.BinarySymplecticSix.Degree64.Jhat.JBase

public theorem single_sum (c : Fin 3 → ZMod 2) :
    c = c 0 • Pi.single 0 1 + c 1 • Pi.single 1 1 + c 2 • Pi.single 2 1 := by
  funext k
  fin_cases k <;> simp

end CFSG.LocalAnalysis.ComponentInitial.BinarySymplecticSix.Degree64.Jhat.JBase

namespace CFSG.RankThree.PartOne.KFU
open CFSG.LocalAnalysis.ComponentInitial
variable {K : Type} [Field K] [Finite K] {f : ℕ}

omit [Finite K] in
public theorem _root_.CFSG.SeitzReduction.SymplecticPilot.ctua_unitaryFieldData (hK : Nat.card K = (2 ^ f) ^ 2) (hf : 1 ≤ f) :
    UnitaryFieldData 2 f K :=
  ⟨Nat.prime_two, hf, by rw [hK, ← pow_mul, mul_comm]⟩

end CFSG.RankThree.PartOne.KFU

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section7.ThreeKIB

public theorem cube_nine : ∀ a : Multiplicative (ZMod 3 × ZMod 3), a ^ 3 = 1 := by decide

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section7.ThreeKIB

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG.LocalAnalysis.ComponentInitial
variable {s : ℕ} {F : Type} [Field F] (h : UnitaryFieldData 2 s F)

include h in
public theorem two_eq_zero_of_h : (2 : F) = 0 := by
  have := h.charP
  exact CharP.cast_eq_zero F 2

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.CGT.PushingUpLit.SolK

public theorem pow_val_mul_pow_val {G : Type*} [Group G] {p : G} (hp : p * p = 1) (a b : ZMod 2) :
    p ^ a.val * p ^ b.val = p ^ (a + b).val := by
  have hp2 : p ^ 2 = 1 := by rw [pow_two]; exact hp
  rw [← pow_add, pow_eq_pow_mod _ hp2, ZMod.val_add]

end CFSG.CGT.PushingUpLit.SolK

namespace CFSG.LocalAnalysis.ComponentInitial.ProjectivePlane
variable {r : ℕ} {f : ℕ} {K : Type} [Field K]

public theorem _root_.CFSG.LieType.SeitzGeneration.singerU_norm_fixed (h : UnitaryFieldData r f K) (x : K) : h.bar (h.norm x) = h.norm x := by
  simp only [UnitaryFieldData.norm, map_mul, h.bar_bar]
  ring

end CFSG.LocalAnalysis.ComponentInitial.ProjectivePlane

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.KGen.U3Gen
open CFSG.LocalAnalysis.ComponentInitial

public theorem bar_eq_inv_of_norm_one {p f : ℕ} {F : Type} [Field F] (h : UnitaryFieldData p f F)
    {lam : F} (hlam : h.norm lam = 1) : h.bar lam = lam⁻¹ :=
  eq_inv_of_mul_eq_one_right hlam

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.KGen.U3Gen

namespace CFSG.StandardType.TableBUD
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
variable {n : ℕ} {d : ℕ} {K : Type} [Field K]

public theorem map_pow_eq_map_bar (h : UnitaryFieldData 2 n K) (M : Matrix (Fin d) (Fin d) K) :
    M.map (· ^ 2 ^ n) = M.map h.bar := rfl

end CFSG.StandardType.TableBUD

namespace CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial
open scoped Pointwise
variable {p : ℕ} {f : ℕ} {K : Type} [Field K]

public theorem norm_mul_eq (h : UnitaryFieldData p f K) (a b : K) :
    h.norm (a * b) = h.norm a * h.norm b := by
  simp only [UnitaryFieldData.norm, map_mul]
  ring

end CFSG.ClassicalGroups.UnitaryFlag

namespace CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2.ReeF4ThreeAux
open CFSG.LocalAnalysis.ComponentInitial
variable {f : ℕ} {K : Type} [Field K] [Finite K]

end CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2.ReeF4ThreeAux

namespace CFSG.ComponentClassification.Burgoyne.U
open Matrix
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K) {n : ℕ}

public theorem map_bar_fmap (X : Matrix (Fin n) (Fin n) h.fixedField) :
    (X.map h.fixedField.subtype).map h.bar = X.map h.fixedField.subtype := by
  ext i j
  exact (X i j).2

end CFSG.ComponentClassification.Burgoyne.U

namespace CFSG.LargeExtraspecial.S14.PSLPSU10
open Module
open CFSG.LocalAnalysis.ComponentInitial
variable {F : Type*} [Field F] {hF : UnitaryFieldData 2 1 F} {W : Type*} [AddCommGroup W] [Module F W]

public theorem add_self_of_unitaryFieldData (hF : UnitaryFieldData 2 1 F) (w : W) : w + w = 0 := by
  have : CharP F 2 := hF.charP
  rw [← two_smul F w, CharTwo.two_eq_zero, zero_smul]

end CFSG.LargeExtraspecial.S14.PSLPSU10

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.ComponentInitial

public theorem uc22s2114r3f_card_sub_one {f : ℕ} {K : Type} [Field K]
    (h : UnitaryFieldData 2 f K) : Nat.card K - 1 = (2 ^ f - 1) * (2 ^ f + 1) := by
  rw [h.card, show 2 * f = f * 2 by ring, pow_mul, mul_comm, ← Nat.sq_sub_sq (2 ^ f) 1, one_pow]

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LieType.SeitzGeneration
open CFSG.LocalAnalysis.ComponentInitial
open scoped Fin.NatCast Fin.CommRing
variable {f : ℕ} {K : Type} [Field K]

public theorem singerUF_bar_eq_inv (h : UnitaryFieldData 2 f K) {c : K} (hcu : h.bar c * c = 1) :
    h.bar c = c⁻¹ :=
  eq_inv_of_mul_eq_one_left hcu

end CFSG.LieType.SeitzGeneration

namespace CFSG.Quasithin.H13.U4Par
open CFSG.LocalAnalysis.ComponentInitial
variable {m : ℕ} {K : Type} [Field K] (h : UnitaryFieldData 2 m K)

end CFSG.Quasithin.H13.U4Par

namespace CFSG.HardMathSupport.Curtis.UnitaryLevi
open CFSG.LocalAnalysis.ComponentInitial
open scoped Pointwise
variable {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData 2 f K)

public theorem card_unitary (h : UnitaryFieldData 2 f K) : Nat.card K = (2 ^ f) ^ 2 := by
  rw [h.card, ← pow_mul, mul_comm]

end CFSG.HardMathSupport.Curtis.UnitaryLevi

namespace CFSG.LieType.SeitzGeneration
open CFSG.LocalAnalysis.ComponentInitial
open scoped Fin.NatCast Fin.CommRing
variable {f : ℕ} {K : Type} [Field K]

public theorem singerUF_norm_bar (h : UnitaryFieldData 2 f K) (x : K) : h.norm (h.bar x) = h.norm x := by
  simp only [UnitaryFieldData.norm, h.bar_bar, mul_comm]

end CFSG.LieType.SeitzGeneration

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.LocalAnalysis.ComponentInitial

public lemma bar_mul_self_of_three_dvd {K : Type} [Field K] {f : ℕ}
    (h : UnitaryFieldData 2 f K) (hq3 : 3 ∣ 2 ^ f + 1) {μ : K} (hμ : μ ^ 3 = 1) :
    h.bar μ * μ = 1 := by
  obtain ⟨m, hm⟩ := hq3
  rw [UnitaryFieldData.bar_apply, ← pow_succ, hm, pow_mul, hμ, one_pow]

end CFSG.StandardType.TablePThreeKG

namespace CFSG.LocalAnalysis.GLTheoremA.T266U6
open CFSG.LocalAnalysis.ComponentInitial
variable {n : ℕ} {K : Type} [Field K]

public theorem blk_exists_omega (h : UnitaryFieldData 2 n K) : ∃ ω : K, ω ^ 3 = 1 ∧ ω ≠ 1 := by
  have : Finite K := h.finite
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3dvd : 3 ∣ Nat.card Kˣ := by
    rw [Nat.card_units, h.card, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hp : (4 : ℕ) ^ n ≡ 1 [MOD 3] := by simpa using h4.pow n
    exact hp.symm.dvd'
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) 3 h3dvd
  refine ⟨(x : K), ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← hx, pow_orderOf_eq_one, Units.val_one]
  · intro h1
    have hx1 : x = 1 := Units.ext h1
    rw [hx1, orderOf_one] at hx
    norm_num at hx

end CFSG.LocalAnalysis.GLTheoremA.T266U6

namespace CFSG.HardMathSupport.Dickson.Sec6.Up34Chev2
open CFSG.LocalAnalysis.ComponentInitial
universe u
variable {ℓ : ℕ} {f : ℕ} {K : Type} [Field K] {hK : UnitaryFieldData ℓ f K} {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

public theorem finite_gl_of_unitaryFieldData (hK : UnitaryFieldData ℓ f K) :
    Finite (LinearMap.GeneralLinearGroup K V) := by
  have := hK.finite
  have : Finite V := Module.finite_of_finite K
  have : Finite (Module.End K V) :=
    Finite.of_injective _ (DFunLike.coe_injective (F := V →ₗ[K] V))
  exact Finite.of_injective _ Units.val_injective

end CFSG.HardMathSupport.Dickson.Sec6.Up34Chev2

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.Uni
open CFSG.LocalAnalysis.ComponentInitial
variable {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData 2 f K)

public theorem _root_.CFSG.ASVolI.burnsideF429a_U4_exists_trace_one : ∃ c : K, c + h.bar c = 1 := by
  have : CharP K 2 := h.charP
  obtain ⟨c₀, hc₀⟩ := h.exists_bar_ne
  have hu : c₀ + h.bar c₀ ≠ 0 := fun h0 => hc₀ (by
    have := CharTwo.add_eq_zero.mp h0
    exact this.symm)
  have hubar : h.bar (c₀ + h.bar c₀) = c₀ + h.bar c₀ := by
    rw [map_add, h.bar_bar, add_comm]
  refine ⟨c₀ / (c₀ + h.bar c₀), ?_⟩
  rw [map_div₀, hubar, ← add_div, div_self hu]

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.Uni

namespace CFSG.GH74.Generic.S45.Uni
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K) {n : ℕ}

public theorem ustar_ustar (A : Matrix (Fin n) (Fin n) K) :
    (((A.map h.bar)ᵀ).map h.bar)ᵀ = A := by
  ext i j
  simp [h.bar_bar]

end CFSG.GH74.Generic.S45.Uni

namespace CFSG.LieType.SeitzGeneration
open CFSG.LocalAnalysis.ComponentInitial
open scoped Fin.NatCast
variable {ℓ : ℕ} {f : ℕ} {K : Type} [Field K]

public theorem singerUG_norm_neg (h : UnitaryFieldData ℓ f K) (x : K) : h.norm (-x) = h.norm x := by
  simp [UnitaryFieldData.norm]

end CFSG.LieType.SeitzGeneration

namespace CFSG.HardMathSupport.Solomon.Coordinator.SeitzOuterCube.U3Heis
open CFSG.LocalAnalysis.ComponentInitial
variable {ℓ : ℕ} {f : ℕ} {F : Type} [Field F] (h : UnitaryFieldData ℓ f F)

public theorem _root_.CFSG.LieType.SeitzGeneration.bar_mul_self_eq_pow (u : F) : h.bar u * u = u ^ (ℓ ^ f + 1) := by
  rw [UnitaryFieldData.bar_apply, pow_succ]

end CFSG.HardMathSupport.Solomon.Coordinator.SeitzOuterCube.U3Heis

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three
open CFSG.LocalAnalysis.ComponentInitial
open scoped MatrixGroups
variable {ℓ : ℕ} {f : ℕ} {K : Type} [Field K]

public theorem pow_sq_eq_self (h : UnitaryFieldData ℓ f K) (c : K) : c ^ (ℓ ^ f) ^ 2 = c := by
  have := h.bar_bar c
  rw [h.bar_apply, h.bar_apply, ← pow_mul, ← sq] at this
  exact this

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three

namespace CFSG.Quasithin.E22S
open CFSG.LocalAnalysis.ComponentInitial
variable {K : Type} [Field K] {p : ℕ} {f : ℕ}

public theorem _root_.CFSG.ComponentClassification.Burgoyne.B.utwo_ne_zero (hU : UnitaryFieldData p f K) (hp2 : p ≠ 2) :
    (2 : K) ≠ 0 := by
  have : CharP K p := hU.charP
  have : Fact p.Prime := ⟨hU.prime⟩
  intro h
  have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hU.prime Nat.prime_two).mp h')

end CFSG.Quasithin.E22S

namespace CFSG.LieType.SeitzGeneration
open CFSG.LocalAnalysis.ComponentInitial
variable {K : Type} [Field K]

public theorem ug88_bar (h : UnitaryFieldData 2 2 K) (c : K) : h.bar c = c ^ 4 := by
  rw [UnitaryFieldData.bar_apply]
  norm_num

end CFSG.LieType.SeitzGeneration

namespace CFSG

public theorem X3subC_irreducible {K : Type} [Field K] {lam : K}
    (hlam : ∀ μ : K, μ ^ 3 ≠ lam) :
    Irreducible (Polynomial.X ^ 3 - Polynomial.C lam : Polynomial K) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_three hlam

end CFSG

namespace CFSG.LocalAnalysis.ComponentInitial.UnitarySixFieldTwoAut
variable {F : Type} [Field F] (h : UnitaryFieldData 2 1 F)

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.HDescUniRes.u6cNorm {c : F} (hc : c ≠ 0) : h.norm c = 1 := by
  rw [UnitaryFieldData.norm, UnitaryFourCover.bar_apply_two h, ← pow_succ', GLTheoremA.HDescUniRes.u6cPow3 h hc]

end CFSG.LocalAnalysis.ComponentInitial.UnitarySixFieldTwoAut

namespace CFSG.SignalizerFunctorTheorem.CatalogBridge

public theorem pow_pow_add_mul_eq {k : Type*} [Field k] [Finite k] {ℓ m : ℕ}
    (hk : Nat.card k = ℓ ^ m) (a b : ℕ) (c : k) : c ^ ℓ ^ (m * a + b) = c ^ ℓ ^ b := by
  have : Fintype k := Fintype.ofFinite k
  have hq : Fintype.card k = ℓ ^ m := by rw [← Nat.card_eq_fintype_card, hk]
  have he : ℓ ^ (m * a + b) = (ℓ ^ m) ^ a * ℓ ^ b := by rw [pow_add, pow_mul]
  rw [he, pow_mul, ← hq, FiniteField.pow_card_pow]

end CFSG.SignalizerFunctorTheorem.CatalogBridge

namespace CFSG

public theorem odd_natCard_of_ringChar_ne_two {F : Type} [Field F] [Finite F] (hF : ringChar F ≠ 2) :
    Odd (Nat.card F) := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  rw [Nat.card_eq_fintype_card, hcard]
  exact (hp.eq_two_or_odd'.resolve_left hF).pow

end CFSG

namespace CFSG.StandardType.OmNsRootGen
variable {F : Type} [Field F] [Finite F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [Finite F] [CharP F 2] [FiniteDimensional F V] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.T173U.exists_mem_normalizer_map_eq_aux20 {g : V ≃ₗ[F] V} {x : V} (h : g x = x) (n : ℕ) :
    (g ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, h, ih]

end CFSG.StandardType.OmNsRootGen

namespace CFSG.LocalAnalysis.GLTheoremA.S267.Cls
open scoped IsMulCommutative
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

public theorem _root_.CFSG.ClassicalInvolution.ModelFacts.OrthAut.scalar_injective_of_nonempty [Nonempty ι] :
    Function.Injective (Matrix.GeneralLinearGroup.scalar ι : Kˣ →* GL ι K) := by
  intro c d h
  have h1 := congrArg (fun g : GL ι K => (g : Matrix ι ι K)) h
  simp only [Matrix.GeneralLinearGroup.coe_scalar] at h1
  exact Units.ext (Matrix.scalar_inj.mp h1)

end CFSG.LocalAnalysis.GLTheoremA.S267.Cls

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)

public theorem uq_norm_of_pow_eq_one {r : ℕ} (hrq : r ∣ p ^ f + 1) {z : K} (hz : z ^ r = 1) :
    h.bar z * z = 1 := by
  obtain ⟨k, hk⟩ := hrq
  rw [h.bar_apply, ← pow_succ, hk, pow_mul, hz, one_pow]

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.LocalAnalysis.GorensteinLyons.FourUnitary
open CFSG.LocalAnalysis.ComponentInitial
variable {F : Type*} [Field F] (hF : UnitaryFieldData 2 1 F)

public theorem bar_eq_sq (a : F) : hF.bar a = a ^ 2 := by
  rw [hF.bar_apply, pow_one]

end CFSG.LocalAnalysis.GorensteinLyons.FourUnitary

namespace CFSG.HardMathSupport.Curtis.NaturalModuleCensus.PerfThreeB
variable {r : ℕ}

public theorem vec_add_self (x : Fin r ⊕ Fin r → ZMod 2) : x + x = 0 :=
  funext fun _ => CharTwo.add_self_eq_zero _

end CFSG.HardMathSupport.Curtis.NaturalModuleCensus.PerfThreeB

namespace CFSG.HardMathSupport.Meierfrankenfeld.LieOdd
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K] {h : UnitaryFieldData p f K}

public theorem _root_.CFSG.HardMathSupport.Timmesfeld.DefChar.TwA.bar_two_inv : h.bar ((2 : K)⁻¹) = (2 : K)⁻¹ := by
  rw [map_inv₀, map_ofNat]

end CFSG.HardMathSupport.Meierfrankenfeld.LieOdd

namespace CFSG.ClassicalInvolution.ModelFacts.L6C
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open scoped MatrixGroups
variable {p : ℕ} {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)

public theorem map_bar_bar {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : (M.map h.bar).map h.bar = M := by
  ext i j
  simp [h.bar_bar]

end CFSG.ClassicalInvolution.ModelFacts.L6C

namespace CFSG.Quasithin.B45SL3
open scoped MatrixGroups Matrix
variable {F : Type} [Field F] [Fintype F] [CharP F 2] {f : ℕ}

omit [CharP F 2] in
public theorem pow_two_pow_mod (hF : Fintype.card F = 2 ^ f) (x : F) (j : ℕ) :
    x ^ 2 ^ j = x ^ 2 ^ (j % f) := by
  conv_lhs => rw [← Nat.mod_add_div j f, pow_add, pow_mul]
  rw [pow_mul]
  induction j / f with
  | zero => simp
  | succ q ih => rw [pow_succ, pow_mul, ih, ← hF, FiniteField.pow_card]

end CFSG.Quasithin.B45SL3

namespace CFSG.ClassicalInvolution.Q3.TL4

public theorem exists_ne_zero_ne : ∀ v : Fin 3 → ZMod 2, ∃ w : Fin 3 → ZMod 2, w ≠ 0 ∧ w ≠ v := by
  decide

end CFSG.ClassicalInvolution.Q3.TL4

namespace CFSG.StandardType.LayerCores
open CFSG.LocalAnalysis.ComponentInitial
variable {K : Type} [Field K] {f : ℕ}

public theorem exists_add_bar_eq_one (h : UnitaryFieldData 2 f K) : ∃ c : K, c + h.bar c = 1 := by
  have : CharP K 2 := h.charP
  obtain ⟨c₀, hc₀⟩ := h.exists_bar_ne
  have ht : c₀ + h.bar c₀ ≠ 0 := by
    intro h0
    apply hc₀
    rw [eq_neg_of_add_eq_zero_right h0, CharTwo.neg_eq]
  have hbt : h.bar (c₀ + h.bar c₀) = c₀ + h.bar c₀ := by
    rw [map_add, h.bar_bar, add_comm]
  refine ⟨c₀ * (c₀ + h.bar c₀)⁻¹, ?_⟩
  rw [map_mul, map_inv₀, hbt, ← add_mul, mul_inv_cancel₀ ht]

end CFSG.StandardType.LayerCores

namespace CFSG.ComponentClassification.CatFactsL4U4.StabU
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)

public theorem bar_mulVec (M : Matrix (Fin 4) (Fin 4) K) (v : Fin 4 → K) :
    (fun i => h.bar ((M *ᵥ v) i)) = M.map h.bar *ᵥ fun i => h.bar (v i) := by
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

end CFSG.ComponentClassification.CatFactsL4U4.StabU

namespace CFSG.StandardType.FrameRoute.SUSix
variable {K : Type} [Field K]

public lemma neg_one (hK : Nat.card K = 4) : (-1 : K) = 1 := by
  have hchar : CharP K 2 :=
    (show CFSG.LocalAnalysis.ComponentInitial.UnitaryFieldData 2 1 K from
      ⟨Nat.prime_two, le_rfl, by simpa using hK⟩).charP
  exact @CharTwo.neg_eq K _ hchar 1

end CFSG.StandardType.FrameRoute.SUSix
