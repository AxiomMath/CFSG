module

public import CFSG.LieType.Chevalley.RankOneGaussian
public import CFSG.LieType.Chevalley.RankOneBruhat
public import CFSG.LieType.Chevalley.SimpleRootSubgroups
public import CFSG.LieType.Chevalley.BorelWeylIntersection
public import CFSG.LieType.Chevalley.BorelCoreCenter

public noncomputable section

namespace CFSG.LieType.Chevalley

open CFSG.Blueprint.Chevalley

variable {τ : Tag} {K : Type} [Field K]

variable (τ K) in
@[expose] def xUnitHom
    (i : Fin τ.rank) : Multiplicative K →* ModGL τ K where
  toFun c := xUnit τ K i c.toAdd
  map_one' := xUnit_zero i
  map_mul' c d := xUnit_add i c.toAdd d.toAdd

variable (τ K) in
@[expose] def torusEltHom
    (i : Fin τ.rank) : Kˣ →* ModGL τ K where
  toFun t := torusElt τ K i t
  map_one' := torusElt_one i
  map_mul' t u := torusElt_mul i t u

theorem yUnit_eq_conj
    (i : Fin τ.rank) (c : K) :
    yUnit τ K i c = weylElt τ K i 1 * xUnit τ K i (-c) * (weylElt τ K i 1)⁻¹ := by
  rw [Quasithin.SmithCurtis.Chev.weylElt_conj_xUnit, neg_neg]

theorem weylElt_eq_yUnit_mul
    (i : Fin τ.rank) :
    weylElt τ K i 1 = yUnit τ K i (-1) * xUnit τ K i 1 * yUnit τ K i (-1) := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_xUnit, coe_yUnit,
    (simple_weyl_rank_one_conjugation (τ := τ) (R := K) i 1 1).2.2]
  simp

theorem weylElt_mul_torusElt_mul_inv
    (i : Fin τ.rank) (t : Kˣ) :
    weylElt τ K i 1 * torusElt τ K i t * (weylElt τ K i 1)⁻¹ = torusElt τ K i t⁻¹ := by
  rw [weylElt_mul_torusElt, mul_inv_cancel_right, Tag.cartan_self, ← torusElt_mul]
  congr 1
  rw [zpow_neg, zpow_ofNat, ← mul_inv_cancel_left t t⁻¹, sq, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel, one_mul]

theorem torusElt_mul_xUnit_mul_inv
    (i : Fin τ.rank) (t : Kˣ) (s : K) :
    torusElt τ K i t * xUnit τ K i s * (torusElt τ K i t)⁻¹ = xUnit τ K i ((t : K) ^ 2 * s) := by
  rw [(simple_torus_root_conjugation τ K i i t s).1, Tag.cartan_self]
  simp

theorem weylElt_mul_xUnit_mul_weylElt
    (i : Fin τ.rank) {s : K} (hs : s ≠ 0) :
    weylElt τ K i 1 * xUnit τ K i s * weylElt τ K i 1 =
      xUnit τ K i (-s⁻¹) * torusElt τ K i (Units.mk0 (-s⁻¹) (neg_ne_zero.2 (inv_ne_zero hs))) *
        weylElt τ K i 1 * xUnit τ K i (-s⁻¹) := by
  have h := (simple_rank_one_bruhat_identity.{0, 0} τ K).1 i (Units.mk0 s hs)
  simp only [Units.val_mk0] at h
  have hu : -(Units.mk0 s hs)⁻¹ = Units.mk0 (-s⁻¹) (neg_ne_zero.2 (inv_ne_zero hs)) :=
    Units.ext (by simp)
  rw [h, hu, Units.val_inv_eq_inv_val, Units.val_mk0, yUnit_eq_conj]
  group

theorem weylElt_not_mem_borelGroup
    (i : Fin τ.rank) : weylElt τ K i 1 ∉ borelGroup τ K := by
  intro h
  have hN := weylElt_mem_monomialSubgroup (τ := τ) (R := K) i
  have hH : weylElt τ K i 1 ∈ torusGroup τ K := by
    rw [← (borel_weyl_intersection τ K).1]
    exact Subgroup.mem_inf.2 ⟨h, hN⟩
  have h1 := (mapsRootLines_of_mem_torusGroup hH).unique (mapsRootLines_weylElt (R := K) i)
  have hl := congrArg (coxeterSystem τ).length h1
  rw [CoxeterSystem.length_one, CoxeterSystem.length_simple] at hl
  exact absurd hl (by norm_num)

theorem sq_eq_one_of_torusElt_eq_one
    (i : Fin τ.rank) {a : Kˣ} (h : torusElt τ K i a = 1) :
    (a : K) ^ 2 = 1 := by
  have hv := congrArg (fun g : ModGL τ K =>
    (g : Module.End K (RootModule τ K)) (rootVec τ K (Pi.single i 1))) h
  simp only [torusElt_rootVec i a (isRoot_single τ i), sum_cartan_mul_single, Units.val_one,
    one_apply_eq_self] at hv
  rw [Blueprint.Chevalley.rootVec_eq_basisVec_of_isRoot (isRoot_single τ i)] at hv
  have hv' := congrArg (fun v : RootModule τ K => v (Sum.inr ⟨_, isRoot_single τ i⟩)) hv
  simp only [smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hv'
  rw [← hv']
  simp

variable (τ K) in
theorem exceptional_ordinary_rank_one_central_image
    (i : Fin τ.rank) :
    ∃ ρ : SL2 K →* ModGL τ K,
      (∀ c, ρ (uSL c) = xUnit τ K i c) ∧ (∀ c, ρ (vSL c) = yUnit τ K i c) ∧
      (∀ t, ρ (HSL t) = torusElt τ K i t) ∧ ρ WSL = weylElt τ K i 1 ∧
      ρ.range = Subgroup.closure (Set.range (xUnit τ K i) ∪ Set.range (yUnit τ K i)) ∧
      (∀ g ∈ ρ.ker, ∃ l : Kˣ, (l : K) ^ 2 = 1 ∧
        (g : Matrix (Fin 2) (Fin 2) K) = (l : K) • (1 : Matrix (Fin 2) (Fin 2) K)) ∧
      Function.Injective (xUnit τ K i) ∧ Function.Injective (yUnit τ K i) := by
  have hn2 : weylElt τ K i 1 ^ 2 = torusEltHom τ K i (-1) := weylElt_one_sq τ K i
  obtain ⟨ρ, ⟨hu, hH, hW⟩, -, hrange, hclos, hv, hcell0, hcell⟩ :=
    exceptional_rank_one_Gaussian_realization (xUnitHom τ K i) (torusEltHom τ K i)
      (weylElt τ K i 1) (fun t s => torusElt_mul_xUnit_mul_inv i t s) hn2
      (fun t => weylElt_mul_torusElt_mul_inv i t)
      (fun s hs => weylElt_mul_xUnit_mul_weylElt i hs)
  have hx : ∀ c, xUnitHom τ K i (Multiplicative.ofAdd c) = xUnit τ K i c := fun c => rfl
  have hinjx : Function.Injective (xUnit τ K i) := fun c d h =>
    xOp_injective i (by rw [← coe_xUnit, ← coe_xUnit, h])
  have hinjy : Function.Injective (yUnit τ K i) := fun c d h =>
    yOp_injective i (by rw [← coe_yUnit, ← coe_yUnit, h])
  refine ⟨ρ, fun c => by rw [hu, hx], fun c => ?_, fun t => by rw [hH]; rfl, hW, ?_,
    fun g hg => ?_, hinjx, hinjy⟩
  · rw [hv, hx, yUnit_eq_conj]
  · rw [hrange, hclos]
    apply le_antisymm
    · refine (Subgroup.closure_le _).2 ?_
      rintro _ (⟨c, rfl⟩ | h)
      · exact Subgroup.subset_closure (Or.inl ⟨c.toAdd, rfl⟩)
      · rw [Set.mem_singleton_iff] at h
        rw [h, weylElt_eq_yUnit_mul]
        exact mul_mem (mul_mem (Subgroup.subset_closure (Or.inr ⟨-1, rfl⟩))
          (Subgroup.subset_closure (Or.inl ⟨1, rfl⟩))) (Subgroup.subset_closure (Or.inr ⟨-1, rfl⟩))
    · refine (Subgroup.closure_le _).2 ?_
      rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl ⟨Multiplicative.ofAdd c, rfl⟩)
      · rw [yUnit_eq_conj]
        have hn : weylElt τ K i 1 ∈ Subgroup.closure (Set.range (xUnitHom τ K i) ∪
            {weylElt τ K i 1}) := Subgroup.subset_closure (Or.inr rfl)
        exact mul_mem (mul_mem hn (Subgroup.subset_closure
          (Or.inl ⟨Multiplicative.ofAdd (-c), rfl⟩))) (inv_mem hn)
  · rw [MonoidHom.mem_ker] at hg
    by_cases hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    · rw [hcell0 g hc] at hg
      set a := Units.mk0 _ (SL2_apply_zero_zero_ne_zero hc)
      have hxu : xUnitHom τ K i (Multiplicative.ofAdd ((g : Matrix (Fin 2) (Fin 2) K) 0 1 /
          (g : Matrix (Fin 2) (Fin 2) K) 0 0)) = (torusEltHom τ K i a)⁻¹ :=
        eq_inv_of_mul_eq_one_right hg
      have hU : xUnitHom τ K i (Multiplicative.ofAdd ((g : Matrix (Fin 2) (Fin 2) K) 0 1 /
          (g : Matrix (Fin 2) (Fin 2) K) 0 0)) ∈ torusGroup τ K ⊓ posUnipotent τ K := by
        refine Subgroup.mem_inf.2 ⟨?_, SignalizerFunctorTheorem.NonLocalExc.xUnit_mem_posUnipotent i _⟩
        rw [hxu]
        exact inv_mem (torusElt_mem_torusGroup i a)
      rw [(triangular_borel_structure.{0, 0} τ K).2.2.2.1, Subgroup.mem_bot] at hU
      have hb : (g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 :=
        hinjx (hU.trans (xUnit_zero i).symm)
      have hb0 : (g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
        rcases div_eq_zero_iff.1 hb with h | h
        · exact h
        · exact absurd h (SL2_apply_zero_zero_ne_zero hc)
      have ha1 : torusElt τ K i a = 1 := by
        rw [hU, mul_one] at hg
        exact hg
      have ha2 := sq_eq_one_of_torusElt_eq_one i ha1
      have hdet := det_SL2 g
      rw [hc, hb0, mul_zero, sub_zero] at hdet
      refine ⟨a, ha2, ?_⟩
      have hd : (g : Matrix (Fin 2) (Fin 2) K) 1 1 = (a : K) := by
        have ha : (a : K) = (g : Matrix (Fin 2) (Fin 2) K) 0 0 := rfl
        have h2 : (a : K) * (a : K) = 1 := by rw [← sq]; exact ha2
        calc (g : Matrix (Fin 2) (Fin 2) K) 1 1 =
              (a : K) * ((g : Matrix (Fin 2) (Fin 2) K) 0 0 *
                (g : Matrix (Fin 2) (Fin 2) K) 1 1) := by
              rw [← mul_assoc, ← ha, h2, one_mul]
          _ = (a : K) := by rw [hdet, mul_one]
      ext p q
      fin_cases p <;> fin_cases q <;> simp [hc, hb0, hd]
      rfl
    · exfalso
      rw [hcell g hc] at hg
      apply weylElt_not_mem_borelGroup (τ := τ) (K := K) i
      have hBx : ∀ c : K, xUnit τ K i c ∈ borelGroup τ K := fun c =>
        Subgroup.mem_sup_right (SignalizerFunctorTheorem.NonLocalExc.xUnit_mem_posUnipotent i c)
      have hBh : ∀ t : Kˣ, torusElt τ K i t ∈ borelGroup τ K := fun t =>
        Subgroup.mem_sup_left (torusElt_mem_torusGroup i t)
      have e : weylElt τ K i 1 =
          (xUnitHom τ K i (Multiplicative.ofAdd ((g : Matrix (Fin 2) (Fin 2) K) 0 0 /
              (g : Matrix (Fin 2) (Fin 2) K) 1 0)) *
            torusEltHom τ K i (Units.mk0 (-1 / (g : Matrix (Fin 2) (Fin 2) K) 1 0)
              (div_ne_zero (neg_ne_zero.2 one_ne_zero) hc)))⁻¹ *
            (xUnitHom τ K i (Multiplicative.ofAdd ((g : Matrix (Fin 2) (Fin 2) K) 1 1 /
              (g : Matrix (Fin 2) (Fin 2) K) 1 0)))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq]
        apply eq_inv_of_mul_eq_one_right
        rw [← hg]
        group
      rw [e]
      exact mul_mem (inv_mem (mul_mem (hBx _) (hBh _))) (inv_mem (hBx _))

end CFSG.LieType.Chevalley

end

namespace CFSG.LieType.Chevalley.E6GraphLevi
open scoped commutatorElement Pointwise
variable {E : Type} [Field E]

end CFSG.LieType.Chevalley.E6GraphLevi

namespace CFSG.HardMathSupport.Timmesfeld.Tables.Census
open CFSG.LieType.Chevalley
open Matrix
variable {K : Type} [Field K]

end CFSG.HardMathSupport.Timmesfeld.Tables.Census

namespace CFSG.LieType.Chevalley.E6GraphLevi
open scoped commutatorElement Pointwise
variable {E : Type} [Field E]

public theorem _root_.CFSG.ClassicalInvolution.ModelFacts.Levi.HSL_conj_vSL_A2 (a : Eˣ) (c : E) :
    HSL a * vSL c * (HSL a)⁻¹ = vSL (((a⁻¹ : Eˣ) : E) ^ 2 * c) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [HSL, vSL, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

end CFSG.LieType.Chevalley.E6GraphLevi

namespace CFSG.LieType.SeitzGeneration.ExcHigh
open CFSG
open CFSG.LieType
open CFSG.LieType.Chevalley

public theorem exists_SL2_of_entries {K L : Type} [Field K] [Field L] (ι : K →+* L) (A : SL2 L)
    (h : ∀ a b, A a b ∈ Set.range ι) :
    ∃ B : SL2 K, Matrix.SpecialLinearGroup.map ι B = A := by
  choose M hM using h
  have hdet : (Matrix.of M).det = 1 := by
    apply ι.injective
    rw [RingHom.map_det, map_one]
    have : ι.mapMatrix (Matrix.of M) = (A : Matrix (Fin 2) (Fin 2) L) := by
      ext a b
      exact hM a b
    rw [this, A.2]
  exact ⟨⟨Matrix.of M, hdet⟩, Subtype.ext (by ext a b; exact hM a b)⟩

end CFSG.LieType.SeitzGeneration.ExcHigh

namespace CFSG.EvenSmallLie.GTwoFour
open CFSG.LieType.Chevalley
open scoped commutatorElement Pointwise
variable {K : Type} [Field K] [CharP K 2]

public theorem _root_.CFSG.StandardType.ExcFramesHalf.eq_one_of_commute_uSL_vSL_charTwo {M : SL2 K} (hu : M * uSL 1 = uSL 1 * M)
    (hv : M * vSL 1 = vSL 1 * M) : M = 1 := by
  have hu' := congrArg (fun N : SL2 K => (N : Matrix (Fin 2) (Fin 2) K)) hu
  have hv' := congrArg (fun N : SL2 K => (N : Matrix (Fin 2) (Fin 2) K)) hv
  simp only [Matrix.SpecialLinearGroup.coe_mul] at hu' hv'
  have e00 := congrFun (congrFun hu' 0) 0
  have e01 := congrFun (congrFun hu' 0) 1
  have f00 := congrFun (congrFun hv' 0) 0
  simp [uSL, vSL, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 f00
  have hr : (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
    linear_combination e00
  have hq : (M : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
    linear_combination f00
  have hps : (M : Matrix (Fin 2) (Fin 2) K) 0 0 = (M : Matrix (Fin 2) (Fin 2) K) 1 1 := by
    linear_combination e01
  have hdet := M.2
  rw [Matrix.det_fin_two] at hdet
  have hp : (M : Matrix (Fin 2) (Fin 2) K) 0 0 = 1 := by
    have h2 : ((M : Matrix (Fin 2) (Fin 2) K) 0 0 - 1) ^ 2 = 0 := by
      linear_combination hdet + (M : Matrix (Fin 2) (Fin 2) K) 0 0 * hps +
        (M : Matrix (Fin 2) (Fin 2) K) 0 1 * hr +
        (1 - (M : Matrix (Fin 2) (Fin 2) K) 0 0) * (CharTwo.two_eq_zero (R := K))
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  have hs : (M : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := hps ▸ hp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hp, hq, hr, hs]

end CFSG.EvenSmallLie.GTwoFour

namespace CFSG.RankThree.PartOne.TCX
open Matrix
open CFSG
open CFSG.LieType.Chevalley
open scoped MatrixGroups
variable {K : Type} [Field K] [CharP K 2]

public theorem eq_one_of_commute_transvections (d : SL2 K)
    (h1 : d * uSL 1 = uSL 1 * d) (h2 : d * vSL 1 = vSL 1 * d) : d = 1 := by
  have hneg : ∀ x : K, -x = x := fun x => CharTwo.neg_eq x
  have e1 := congrArg (fun M : SL2 K => (M : Matrix (Fin 2) (Fin 2) K)) h1
  have e2 := congrArg (fun M : SL2 K => (M : Matrix (Fin 2) (Fin 2) K)) h2
  simp only [Matrix.SpecialLinearGroup.coe_mul] at e1 e2
  have h11 := congrFun (congrFun e1 1) 1
  have h01 := congrFun (congrFun e1 0) 1
  have h00 := congrFun (congrFun e2 0) 0
  simp [uSL, vSL, Matrix.mul_apply, Fin.sum_univ_two] at h11 h01 h00
  have hdet := d.2
  rw [Matrix.det_fin_two] at hdet
  have hd : (d : Matrix (Fin 2) (Fin 2) K) 1 1 = (d : Matrix (Fin 2) (Fin 2) K) 0 0 := by
    linear_combination -h01
  have hsq : (d : Matrix (Fin 2) (Fin 2) K) 0 0 ^ 2 = 1 := by
    rw [h00, h11, hd] at hdet
    linear_combination hdet
  have ha : (d : Matrix (Fin 2) (Fin 2) K) 0 0 = 1 :=
    CharTwo.sq_injective (show (d : Matrix (Fin 2) (Fin 2) K) 0 0 ^ 2 = 1 ^ 2 by
      rw [hsq, one_pow])
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, h00, h11, hd]

end CFSG.RankThree.PartOne.TCX

namespace CFSG.ComponentClassification.RankTwoExceptional.ReeSec8
open Subgroup
open CFSG.LieType.Chevalley
open scoped Pointwise

public theorem SL2_eq_one_of_mem_center {K : Type} [Field K] [CharP K 2] {A : SL2 K}
    (hA : A ∈ center (SL2 K)) : A = 1 := by
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  simp only [Fintype.card_fin] at hr
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hr1 : (r - 1) ^ 2 = 0 := by linear_combination hr + (1 - r) * h2
  have hr' : r = 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hr1)
  apply Subtype.ext
  rw [← hrA, hr', map_one, Matrix.SpecialLinearGroup.coe_one]

end CFSG.ComponentClassification.RankTwoExceptional.ReeSec8

namespace CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRoot.LeviAux
open CFSG.LieType.Chevalley
open scoped commutatorElement

public theorem HSL_mul_vSL_mul_inv {L : Type*} [Field L] (u : Lˣ) (s : L) :
    HSL u * vSL s * (HSL u)⁻¹ = vSL (((u⁻¹ : Lˣ) : L) ^ 2 * s) := by
  have hu := u.ne_zero
  rw [mul_inv_eq_iff_eq_mul]
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_HSL, coe_vSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

end CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRoot.LeviAux

namespace CFSG.ComponentClassification.RankTwoExceptional
open Matrix
open scoped LinearAlgebra.Projectivization
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
public theorem HSL_mul_uSL (μ : Kˣ) (b : K) :
    LieType.Chevalley.HSL μ * LieType.Chevalley.uSL b =
      LieType.Chevalley.uSL ((μ : K) ^ 2 * b) * LieType.Chevalley.HSL μ := by
  refine LieType.Chevalley.SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [LieType.Chevalley.coe_uSL, LieType.Chevalley.coe_HSL, Matrix.mul_apply,
      Fin.sum_univ_two]
  field_simp

end CFSG.ComponentClassification.RankTwoExceptional

namespace CFSG.RankThree.PartOne.KA5L
open Matrix
open CFSG.LieType.Chevalley
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem braid_unit {a b : K} (ha : a ≠ 0)
    (h : uSL a * vSL (-b) * uSL a = vSL (-b) * uSL a * vSL (-b)) : a * b = 1 := by
  have h0 := congrArg Subtype.val h
  simp only [Matrix.SpecialLinearGroup.coe_mul] at h0
  have h1 := congrFun (congrFun h0 0) 1
  simp [uSL, vSL, Matrix.mul_apply, Fin.sum_univ_two] at h1
  rcases h1 with h1 | h1
  · linear_combination -h1
  · exact absurd h1 ha

end CFSG.RankThree.PartOne.KA5L

namespace CFSG.StandardType.GGFinModel.G5
open CFSG.LieType.Chevalley

public theorem g5_HSL_conj_uSL {M : Type*} [Field M] (a : Mˣ) (c : M) :
    (HSL a : SL2 M) * uSL c * (HSL a)⁻¹ = uSL ((a : M) ^ 2 * c) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [HSL, uSL, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

end CFSG.StandardType.GGFinModel.G5

namespace CFSG.RankThree.PartTwo.Sec4.Res417Seven
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false
variable {F : Type} [Field F]

public theorem _root_.CFSG.StandardType.splitDiagHSL_inv (t : Fˣ) : (HSL t)⁻¹ = HSL t⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp [HSL, Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.RankThree.PartTwo.Sec4.Res417Seven

namespace CFSG.LocalAnalysis.GLTheoremA.S267.BadExc
open CFSG.LieType.Chevalley
variable {L : Type} [Field L]

public theorem _root_.CFSG.RankThree.PartTwo.Sec11.KS11Lie6Proof.HSL_pow_units (c : Lˣ) (n : ℕ) : HSL c ^ n = HSL (c ^ n) := by
  induction n with
  | zero =>
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_HSL]
  | succ n ih =>
    rw [pow_succ, ih]
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_HSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        pow_succ]; ring

end CFSG.LocalAnalysis.GLTheoremA.S267.BadExc

namespace CFSG.LocalAnalysis.EvenBN.LinearThree
open CFSG.LieType.Chevalley (SL2 uSL vSL HSL WSL)
open scoped commutatorElement

public theorem _root_.CFSG.StandardType.ggKGTj_WSL_sq_one {K : Type} [Field K] [CharP K 2] : (WSL * WSL : SL2 K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CFSG.LieType.Chevalley.coe_WSL, Matrix.mul_apply, Fin.sum_univ_two,
      CharTwo.neg_eq]

end CFSG.LocalAnalysis.EvenBN.LinearThree

namespace CFSG.RankThree.PartOne.KA5L
open Matrix
open CFSG.LieType.Chevalley
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem braid_one : uSL (1 : K) * vSL (-1) * uSL 1 = vSL (-1) * uSL 1 * vSL (-1) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uSL, vSL, Matrix.mul_apply, Fin.sum_univ_two]

end CFSG.RankThree.PartOne.KA5L

namespace CFSG.ComponentClassification.HarrisLit.L33.SR.E2
open CFSG
open CFSG.LieType.Chevalley

public theorem uSL_mul_vSL_ne_one {F : Type*} [Field F] [CharP F 2] :
    ((uSL 1 : SL2 F) * vSL 1) ≠ 1 := by
  intro h
  have h00 := congrArg (fun g : SL2 F => (g : Matrix (Fin 2) (Fin 2) F) 0 0) h
  change (!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F) 0 0 =
    (1 : Matrix (Fin 2) (Fin 2) F) 0 0 at h00
  simp [Matrix.mul_apply, Fin.sum_univ_two, CharTwo.add_self_eq_zero] at h00

end CFSG.ComponentClassification.HarrisLit.L33.SR.E2

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.PureAAux
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]

public theorem comm_vSL_uSL_pow_ne_one (p : ℕ) [Fact p.Prime] [CharP K p] {s t : K} (h : s * t ≠ 0)
    (k : ℕ) : (⁅vSL s, uSL t⁆ : SL2 K) ^ p ^ k ≠ 1 := by
  intro h1
  have hM : (((⁅vSL s, uSL t⁆ : SL2 K) : Matrix (Fin 2) (Fin 2) K)) ^ p ^ k = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_pow, h1]
    rfl
  have hN : (((⁅vSL s, uSL t⁆ : SL2 K) : Matrix (Fin 2) (Fin 2) K) - 1) ^ p ^ k = 0 := by
    rw [sub_pow_char_pow_of_commute p k (Commute.one_right _), hM, one_pow, sub_self]
  have hd := congrArg Matrix.det hN
  rw [Matrix.det_pow, Matrix.det_zero, det_comm_vSL_uSL_sub_one] at hd
  have : (-(s * t) ^ 2 : K) = 0 := pow_eq_zero_iff (pow_ne_zero k (Fact.out : p.Prime).ne_zero) |>.1 hd
  exact h (pow_eq_zero_iff two_ne_zero |>.1 (neg_eq_zero.1 this))

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.PureAAux

namespace CFSG.SeitzReduction.EPilot
open CFSG.LieType.Chevalley
variable {K : Type} [Field K]

public theorem uSL_one_mul_vSL_one_ne_one [CharP K 2] : uSL (1 : K) * vSL 1 ≠ 1 := by
  intro h
  have h1 := congrArg (fun A : SL2 K => (A : Matrix (Fin 2) (Fin 2) K) 0 0) h
  simp only [coe_uSL_one_mul_vSL_one, Matrix.SpecialLinearGroup.coe_one] at h1
  simp at h1

end CFSG.SeitzReduction.EPilot

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.E8Two
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false

public theorem uSL_mul_vSL_ne_one {K : Type} [Field K] : ((uSL (1 : K) * vSL 1 : SL2 K)) ≠ 1 := by
  intro h
  have h' : (((uSL (1 : K) * vSL 1 : SL2 K)) : Matrix (Fin 2) (Fin 2) K) = 1 := by rw [h]; rfl
  rw [Matrix.SpecialLinearGroup.coe_mul] at h'
  have := congrFun (congrFun h' 0) 1
  simp [uSL, vSL, Matrix.mul_apply, Fin.sum_univ_two] at this

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.E8Two
