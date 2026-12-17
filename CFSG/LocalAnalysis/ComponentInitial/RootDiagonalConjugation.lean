module

public import CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
public import CFSG.LieType.Chevalley.RootOps.Groups
public import Certificates.Certificate113
public import Certificates.Certificate114

public noncomputable section

namespace CFSG.LocalAnalysis.ComponentInitial

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

namespace FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

theorem mapsLabelWt_yCoeff (j : Fin τ.rank) {k : ℕ} (hk : 1 ≤ k) :
    MapsLabelWt (yCoeff τ K j k) (· - k • Pi.single j 1) := by
  intro a b hab
  rcases b with l | ⟨β, hβ⟩
  · change yCoeff τ K j k (hVec τ K l) a ≠ 0 at hab
    rw [yCoeff_hVec, ite_eq_right (by omega)] at hab
    split_ifs at hab with hk1
    · subst hk1
      rw [smul_apply, smul_eq_mul] at hab
      rw [labelWt_of_rootVec_apply_ne_zero (right_ne_zero_of_mul hab)]
      simp [labelWt]
    · exact absurd rfl hab
  · rw [← rootVec_eq_single' hβ] at hab
    by_cases h₂ : β = -Pi.single j 1
    · subst h₂
      rw [yCoeff_rootVec_neg_single, ite_eq_right (by omega)] at hab
      exact absurd rfl hab
    by_cases h₁ : β = Pi.single j 1
    · subst h₁
      rw [yCoeff_rootVec_single, ite_eq_right (by omega)] at hab
      split_ifs at hab with hk1 hk2
      · subst hk1
        rw [labelWt_of_hVec_apply_ne_zero hab]
        simp [labelWt]
      · subst hk2
        rw [labelWt_of_rootVec_apply_ne_zero hab]
        simp only [labelWt]
        rw [two_nsmul]
        abel
      · exact absurd rfl hab
    · rw [yCoeff_rootVec_of_ne j k hβ h₁ h₂, smul_apply, smul_eq_mul] at hab
      rw [labelWt_of_rootVec_apply_ne_zero (right_ne_zero_of_mul hab), natCast_zsmul]
      rfl

@[expose] def rootChar (a : Fin τ.rank → Kˣ) (v : Fin τ.rank → ℤ) : Kˣ :=
  ∏ i, a i ^ v i

theorem rootChar_add (a : Fin τ.rank → Kˣ) (u v : Fin τ.rank → ℤ) :
    rootChar a (u + v) = rootChar a u * rootChar a v := by
  simp only [rootChar, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem rootChar_zero (a : Fin τ.rank → Kˣ) : rootChar a 0 = 1 := by
  simp [rootChar]

theorem rootChar_nsmul_single (a : Fin τ.rank → Kˣ) (j : Fin τ.rank) (k : ℕ) :
    rootChar a (k • Pi.single j 1) = a j ^ k := by
  rw [rootChar, Finset.prod_eq_single j (fun i _ hij => by simp [hij])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp

theorem rootChar_sub (a : Fin τ.rank → Kˣ) (u v : Fin τ.rank → ℤ) :
    rootChar a (u - v) = rootChar a u * (rootChar a v)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← rootChar_add, sub_add_cancel]

theorem rootDiag_single (a : Fin τ.rank → Kˣ) (b : Label τ) :
    rootDiag a (Finsupp.single b 1) =
      ((rootChar a (labelWt τ b) : Kˣ) : K) • Finsupp.single b 1 := by
  rcases b with i | α
  · rw [rootDiag_single_inl]
    simp [labelWt, rootChar_zero]
  · rw [rootDiag_single_inr]
    rfl

theorem rootDiag_mul_of_mapsLabelWt (a : Fin τ.rank → Kˣ) {f : Module.End K (RootModule τ K)}
    {v : Fin τ.rank → ℤ} (hf : MapsLabelWt f (· + v)) :
    rootDiag a * f = ((rootChar a v : Kˣ) : K) • (f * rootDiag a) := by
  refine end_ext_single fun b => Finsupp.ext fun c => ?_
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, rootDiag_single, map_smul,
    smul_apply, smul_eq_mul]
  rw [← Finsupp.sum_single (f (Finsupp.single b 1))]
  simp only [Finsupp.sum, map_sum, sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finsupp.smul_single_one, map_smul, rootDiag_single, smul_smul, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hdc : d = c
  · subst hdc
    rw [hf d b (Finsupp.mem_support_iff.1 hd), rootChar_add, Units.val_mul]
    simp only [Finsupp.single_eq_same]
    ring
  · simp [Finsupp.single_eq_of_ne (Ne.symm hdc)]

theorem rootDiag_mul_xOp (a : Fin τ.rank → Kˣ) (i : Fin τ.rank) (c : K) :
    rootDiag a * xOp τ K i c = xOp τ K i ((a i : K) * c) * rootDiag a := by
  rw [xOp_eq_sum_xCoeff, xOp_eq_sum_xCoeff, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [xCoeff_zero, mul_one, one_mul, pow_zero, pow_zero]
  · rw [rootDiag_mul_of_mapsLabelWt a (mapsLabelWt_xCoeff i hk), rootChar_nsmul_single,
      smul_smul]
    congr 1
    rw [mul_pow, Units.val_pow_eq_pow_val]
    ring

theorem rootDiag_mul_yOp (a : Fin τ.rank → Kˣ) (i : Fin τ.rank) (c : K) :
    rootDiag a * yOp τ K i c = yOp τ K i (((a i)⁻¹ : Kˣ) * c) * rootDiag a := by
  rw [yOp_eq_sum_yCoeff, yOp_eq_sum_yCoeff, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [yCoeff_zero, mul_one, one_mul, pow_zero, pow_zero]
  · have hf : MapsLabelWt (yCoeff τ K i k) (· + (-(k • Pi.single i 1))) :=
      (mapsLabelWt_yCoeff i hk).congr fun μ => sub_eq_add_neg _ _
    rw [rootDiag_mul_of_mapsLabelWt a hf, smul_smul]
    congr 1
    rw [← zero_sub, rootChar_sub, rootChar_zero, one_mul, rootChar_nsmul_single]
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, mul_pow, inv_pow]
    ring

theorem rootDiag_mul_rootDiag (a b : Fin τ.rank → Kˣ) :
    rootDiag a * rootDiag b = rootDiag (a * b) := by
  refine end_ext_single fun c => ?_
  rw [mul_apply_eq_comp, rootDiag_single, map_smul, rootDiag_single, rootDiag_single, smul_smul,
    ← Units.val_mul]
  congr 2
  simp only [rootChar, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, mul_comm]

theorem rootDiag_one : rootDiag (1 : Fin τ.rank → Kˣ) = 1 := by
  refine end_ext_single fun c => ?_
  rw [rootDiag_single]
  simp [rootChar]

variable (τ) in
@[expose] def rootDiagUnit (a : Fin τ.rank → Kˣ) : ModGL τ K where
  val := rootDiag a
  inv := rootDiag a⁻¹
  val_inv := by rw [rootDiag_mul_rootDiag, mul_inv_cancel, rootDiag_one]
  inv_val := by rw [rootDiag_mul_rootDiag, inv_mul_cancel, rootDiag_one]

theorem root_diagonal_conjugation (τ : Tag) (K : Type) [Field K] (a : Fin τ.rank → Kˣ) :
    (∀ (i : Fin τ.rank) (c : K), rootDiagUnit τ a * xUnit τ K i c * (rootDiagUnit τ a)⁻¹ =
      xUnit τ K i ((a i : K) * c)) ∧
    (∀ (i : Fin τ.rank) (c : K), rootDiagUnit τ a * yUnit τ K i c * (rootDiagUnit τ a)⁻¹ =
      yUnit τ K i (((a i)⁻¹ : Kˣ) * c)) ∧
    rootDiagUnit τ a ∈ Subgroup.normalizer (adjointGroup τ K : Set (ModGL τ K)) := by
  have hx : ∀ (b : Fin τ.rank → Kˣ) (i : Fin τ.rank) (c : K),
      rootDiagUnit τ b * xUnit τ K i c * (rootDiagUnit τ b)⁻¹ = xUnit τ K i ((b i : K) * c) :=
    fun b i c => Units.ext (by
      rw [Units.val_mul, Units.val_mul, coe_xUnit, coe_xUnit]
      change rootDiag b * xOp τ K i c * rootDiag b⁻¹ = _
      rw [rootDiag_mul_xOp, mul_assoc, rootDiag_mul_rootDiag, mul_inv_cancel, rootDiag_one,
        mul_one])
  have hy : ∀ (b : Fin τ.rank → Kˣ) (i : Fin τ.rank) (c : K),
      rootDiagUnit τ b * yUnit τ K i c * (rootDiagUnit τ b)⁻¹ =
        yUnit τ K i (((b i)⁻¹ : Kˣ) * c) :=
    fun b i c => Units.ext (by
      rw [Units.val_mul, Units.val_mul, coe_yUnit, coe_yUnit]
      change rootDiag b * yOp τ K i c * rootDiag b⁻¹ = _
      rw [rootDiag_mul_yOp, mul_assoc, rootDiag_mul_rootDiag, mul_inv_cancel, rootDiag_one,
        mul_one])
  have hle : ∀ b : Fin τ.rank → Kˣ, ∀ g ∈ adjointGroup τ K,
      rootDiagUnit τ b * g * (rootDiagUnit τ b)⁻¹ ∈ adjointGroup τ K := by
    intro b g hg
    have hmap : adjointGroup τ K ≤ (adjointGroup τ K).comap
        (MulAut.conj (rootDiagUnit τ b)).toMonoidHom := by
      refine (Subgroup.closure_le _).2 ?_
      rintro g ⟨i, c, hg | hg⟩
      · rw [show g = xUnit τ K i c from Units.ext hg]
        simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
          MulAut.conj_apply, hx]
        exact xUnit_mem_adjointGroup i _
      · rw [show g = yUnit τ K i c from Units.ext hg]
        simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
          MulAut.conj_apply, hy]
        exact yUnit_mem_adjointGroup i _
    exact hmap hg
  have hinv : (rootDiagUnit τ a)⁻¹ = rootDiagUnit τ a⁻¹ := by
    refine Units.ext ?_
    rfl
  refine ⟨hx a, hy a, Subgroup.mem_normalizer_iff.2 fun g => ⟨hle a g, fun h => ?_⟩⟩
  have := hle a⁻¹ _ h
  rw [← hinv, inv_inv] at this
  simpa [mul_assoc] using this

end FourGroupChevalley

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem rootDiagUnit_one : rootDiagUnit τ (1 : Fin τ.rank → Kˣ) = 1 :=
  Units.ext rootDiag_one

end CFSG.LieType.Chevalley

namespace CFSG.StandardType.F4TwoNonToral
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem _root_.CFSG.ClassicalInvolution.Balance.Bootstrap.rootChar_mul_tuple' {L : Type} [Field L] (a b : Fin Tag.F4.rank → Lˣ)
    (v : Fin Tag.F4.rank → ℤ) :
    rootChar (a * b) v = rootChar a v * rootChar b v := by
  simp only [rootChar, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

end CFSG.StandardType.F4TwoNonToral

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Exc
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {L : Type} [Field L]

public theorem rootChar_pow_three_eq_one' {a : Fin τ.rank → Lˣ} (ha : ∀ i, a i ^ 3 = 1)
    (v : Fin τ.rank → ℤ) : rootChar a v ^ 3 = 1 := by
  unfold rootChar
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha i, one_zpow]

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Exc

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem rootDiagUnit_mul (a b : Fin τ.rank → Kˣ) :
    rootDiagUnit τ (a * b) = rootDiagUnit τ a * rootDiagUnit τ b :=
  Units.ext (rootDiag_mul_rootDiag a b).symm

end CFSG.LieType.Chevalley

namespace CFSG.ClassicalInvolution.G2D4Models
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped MatrixGroups
variable {τ : Tag} {K : Type} [Field K]

end CFSG.ClassicalInvolution.G2D4Models

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem peel_rootChar_neg {L : Type} [Field L] (b : Fin TwistTag.E6.tag.rank → Lˣ)
    (γ : Fin TwistTag.E6.tag.rank → ℤ) : rootChar b (-γ) = (rootChar b γ)⁻¹ := by
  rw [← zero_sub, rootChar_sub, rootChar_zero, one_mul]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner

namespace CFSG.SeitzReduction.F4Pilot
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {K : Type} [Field K]

public theorem _root_.CFSG.LieType.SeitzGeneration.ExcHigh.rootChar_mul_apply {τ : Tag} (a b : Fin τ.rank → Kˣ) (v : Fin τ.rank → ℤ) :
    rootChar (a * b) v = rootChar a v * rootChar b v := by
  simp only [rootChar, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.ClassicalInvolution.G2D4Models
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem rootChar_single_g2 (a : Fin Tag.G2.rank → Kˣ) (i : Fin Tag.G2.rank) :
    rootChar a (Pi.single i 1 : Fin Tag.G2.rank → ℤ) = a i := by
  have := rootChar_nsmul_single a i 1
  rw [one_smul, pow_one] at this
  exact this

end CFSG.ClassicalInvolution.G2D4Models

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.KSConn
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
set_option linter.unusedSectionVars false

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.KSConn

namespace CFSG.StandardType.SmallExc.E6Node
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {L : Type} [Field L]

public theorem _root_.CFSG.StandardType.ExcFrames.rootChar_mul_E6 (a b : Fin Tag.E6.rank → Lˣ) (v : Fin Tag.E6.rank → ℤ) :
    rootChar (a * b) v = rootChar a v * rootChar b v := by
  simp only [rootChar, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

end CFSG.StandardType.SmallExc.E6Node

namespace CFSG.StandardType.TableCRes
open CFSG.Blueprint.Chevalley
open CFSG.Blueprint
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem tc_range_rootDiagUnit_eq {τ : Tag} {Lf : Type} [Field Lf] {Dg : Subgroup (ModGL τ Lf)}
    (a : ↥Dg → Fin τ.rank → Lfˣ) (ha : ∀ u : ↥Dg, (u : ModGL τ Lf) = rootDiagUnit τ (a u)) :
    (Set.range fun u : ↥Dg => rootDiagUnit τ (a u)) = (Dg : Set (ModGL τ Lf)) := by
  have : (fun u : ↥Dg => rootDiagUnit τ (a u)) = Subtype.val := funext fun u => (ha u).symm
  rw [this]
  exact Subtype.range_coe

end CFSG.StandardType.TableCRes

namespace CFSG.HardMathSupport.Timmesfeld.Tables.T1b
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem _root_.CFSG.StandardType.RCKRP.rck_rootChar_zpow {τ : Tag} {K : Type} [Field K]
    (a : Fin τ.rank → Kˣ) (m : ℤ) (v : Fin τ.rank → ℤ) :
    rootChar (a ^ m) v = rootChar a v ^ m := by
  simp only [rootChar, Pi.pow_apply]
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun i _ => by rw [← zpow_mul, ← zpow_mul, mul_comm]

end CFSG.HardMathSupport.Timmesfeld.Tables.T1b

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped TensorProduct
variable {τ : Tag} {K : Type} [Field K]

public theorem rootDiag_coord (a : Fin τ.rank → Kˣ) (v : RootModule τ K) (b : Label τ) :
    rootDiag a v b = ((rootChar a (labelWt τ b) : Kˣ) : K) * v b := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, add_apply, add_apply, hf, hg, mul_add]
  | single c r =>
    have hs : Finsupp.single c r = r • Finsupp.single c (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, rootDiag_single, smul_smul, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Finsupp.single_apply]
    split_ifs with h
    · subst h
      ring
    · ring

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three

namespace CFSG.SeitzReduction.F4Pilot
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped commutatorElement
variable {K : Type} [Field K] {τ : Tag}

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.StandardType.F4TwoNonToral
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem _root_.CFSG.RankThree.PartTwo.Sec8.ReeF4Conj2Proof.rootChar_inv' {L : Type} [Field L] (a : Fin Tag.F4.rank → Lˣ)
    (v : Fin Tag.F4.rank → ℤ) :
    rootChar a⁻¹ v = (rootChar a v)⁻¹ := by
  simp only [rootChar, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib]

end CFSG.StandardType.F4TwoNonToral

namespace CFSG.LocalAnalysis.GLTheoremA.S267.BadExc
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner.rootChar_mulSingle_inv (j : Fin τ.rank) (c : Kˣ) (v : Fin τ.rank → ℤ) :
    rootChar (Pi.mulSingle j c) v = c ^ (v j) := by
  unfold rootChar
  rw [Finset.prod_eq_single j (fun i _ hij => by rw [Pi.mulSingle_eq_of_ne hij, one_zpow])
    (fun h => absurd (Finset.mem_univ j) h), Pi.mulSingle_eq_same]

end CFSG.LocalAnalysis.GLTheoremA.S267.BadExc

namespace CFSG.HardMathSupport.Lang.TwE6Step3
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω]

end CFSG.HardMathSupport.Lang.TwE6Step3

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.TriInn
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped MatrixGroups
variable {τ : Tag} {L : Type} [Field L] [IsAlgClosed L]

omit [IsAlgClosed L] in
public theorem _root_.CFSG.StandardType.rootChar_neg_unit {b : Fin τ.rank → Lˣ} (x : Fin τ.rank → ℤ) :
    rootChar b (-x) = (rootChar b x)⁻¹ := by
  rw [← zero_sub, rootChar_sub, rootChar_zero, one_mul]

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.TriInn

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem twE6CI_rootChar_single {L : Type} [Field L] (a : Fin TwistTag.E6.tag.rank → Lˣ)
    (j : Fin TwistTag.E6.tag.rank) : rootChar a (Pi.single j 1) = a j := by
  have h := rootChar_nsmul_single a j 1
  rwa [one_smul, pow_one] at h

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner

namespace CFSG.StandardType.TwE6TwA2K
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped MatrixGroups

public theorem rootChar_sum_aux {τ : Tag} {K : Type} [Field K] (x : Fin τ.rank → Kˣ)
    {ι : Type*} (s : Finset ι) (f : ι → Fin τ.rank → ℤ) :
    rootChar x (∑ i ∈ s, f i) = ∏ i ∈ s, rootChar x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, rootChar_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, rootChar_add, ih]

end CFSG.StandardType.TwE6TwA2K

namespace CFSG.RankThree.PartOne.KE.CTTorus
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped Matrix Polynomial
variable {τ : Tag} {K : Type} [Field K]

public theorem rootChar_one (u : Fin τ.rank → ℤ) : rootChar (1 : Fin τ.rank → Kˣ) u = 1 := by
  simp [rootChar]

end CFSG.RankThree.PartOne.KE.CTTorus

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSFourU
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {L : Type} [Field L]

public theorem rootDiagUnit_rootVec (a : Fin Tag.E6.rank → Lˣ) {β : Fin Tag.E6.rank → ℤ}
    (hβ : IsRoot Tag.E6 β) :
    (rootDiagUnit Tag.E6 a : Module.End L (RootModule Tag.E6 L)) (rootVec Tag.E6 L β) =
      ((rootChar a β : Lˣ) : L) • rootVec Tag.E6 L β := by
  rw [CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley.rootVec_eq_single hβ]
  change rootDiag a (Finsupp.single (Sum.inr ⟨β, hβ⟩) 1) = _
  rw [rootDiag_single]
  rfl

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSFourU

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns.I1433.A2Pair
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped MatrixGroups
set_option linter.unusedSectionVars false
variable {L : Type} [Field L]

public theorem _root_.CFSG.StandardType.TableBF4.rootChar_single_F4 (a : Fin Tag.F4.rank → Lˣ) (i : Fin Tag.F4.rank) :
    rootChar a (Pi.single i 1) = a i := by
  have := rootChar_nsmul_single a i 1
  rwa [one_smul, pow_one] at this

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns.I1433.A2Pair

namespace CFSG.LieType.SeitzGeneration.ExcHighThree
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem rootChar_neg_single_apply {τ : Tag} {K : Type} [Field K] (a : Fin τ.rank → Kˣ)
    (i : Fin τ.rank) : rootChar a (-Pi.single i 1) = (a i)⁻¹ := by
  simp [rootChar, Pi.single_apply]

end CFSG.LieType.SeitzGeneration.ExcHighThree

namespace CFSG.RankThree.Chevalley
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped Pointwise commutatorElement
variable {K : Type} [Field K]

public theorem rootChar_pi_single {τ : Tag} (a : Fin τ.rank → Kˣ) (i : Fin τ.rank) :
    rootChar a (Pi.single i 1) = a i := by
  simpa using rootChar_nsmul_single a i 1

end CFSG.RankThree.Chevalley

namespace CFSG.LocalAnalysis.GLTheoremA.T158
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem rootChar_pow_three' {L : Type} [Field L] {a : Fin Tag.E6.rank → Lˣ}
    (ha : ∀ j, a j ^ 3 = 1) (v : Fin Tag.E6.rank → ℤ) : rootChar a v ^ 3 = 1 := by
  simp only [rootChar, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha j, one_zpow]

end CFSG.LocalAnalysis.GLTheoremA.T158

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem fd_rootChar_zsmul {τ : Tag} {L : Type} [Field L] (a : Fin τ.rank → Lˣ) (k : ℤ)
    (v : Fin τ.rank → ℤ) : rootChar a (k • v) = rootChar a v ^ k := by
  unfold rootChar
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem rootDiagUnit_inv (a : Fin τ.rank → Kˣ) : (rootDiagUnit τ a)⁻¹ = rootDiagUnit τ a⁻¹ :=
  Units.ext rfl

end CFSG.LieType.Chevalley

namespace CFSG.HardMathSupport.Timmesfeld.Tables.T1b
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem _root_.CFSG.RankThree.PartOne.KE.CTTorus.rootChar_single (a : Fin τ.rank → Kˣ) (i : Fin τ.rank) :
    rootChar a (Pi.single i 1) = a i := by
  have h := rootChar_nsmul_single a i 1
  rwa [one_smul, pow_one] at h

end CFSG.HardMathSupport.Timmesfeld.Tables.T1b

namespace CFSG.HardMathSupport.C14Torus
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped Matrix

public theorem rootChar_inv_left {τ : Tag} {K : Type} [Field K] (t : Fin τ.rank → Kˣ) (v : Fin τ.rank → ℤ) :
    rootChar t⁻¹ v = (rootChar t v)⁻¹ := by
  simp only [rootChar, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib]

end CFSG.HardMathSupport.C14Torus

namespace CFSG.ClassicalInvolution.ModelFacts.Levi
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {k : Type} [Field k]

public theorem rootChar_mul (a b : Fin τ.rank → kˣ) (v : Fin τ.rank → ℤ) :
    rootChar (a * b) v = rootChar a v * rootChar b v := by
  simp only [rootChar, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

end CFSG.ClassicalInvolution.ModelFacts.Levi

namespace CFSG.HardMathSupport.C14Torus
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped Matrix

public theorem _root_.CFSG.LieType.Chevalley.rootChar_pow {τ : Tag} {K : Type} [Field K] (t : Fin τ.rank → Kˣ) (n : ℕ) (v : Fin τ.rank → ℤ) :
    rootChar (t ^ n) v = rootChar t v ^ n := by
  have := StandardType.RCKRP.rck_rootChar_zpow t n v
  simpa using this

end CFSG.HardMathSupport.C14Torus

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem rootDiagUnit_pow (b : Fin τ.rank → Kˣ) (n : ℕ) :
    rootDiagUnit τ b ^ n = rootDiagUnit τ (b ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, rootDiagUnit_one]
  | succ n ih => rw [pow_succ, ih, ← rootDiagUnit_mul, ← pow_succ]

end CFSG.LieType.Chevalley

namespace CFSG.SeitzReduction.F4Pilot
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {K : Type} [Field K]

public theorem _root_.CFSG.RankThree.PartOne.rootChar_one' {τ : Tag} (v : Fin τ.rank → ℤ) :
    rootChar (1 : Fin τ.rank → Kˣ) v = 1 := by
  simp only [rootChar, Pi.one_apply, one_zpow, Finset.prod_const_one]

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.StandardType.MpStdE6
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {t : Tag} {K : Type} [Field K]

public theorem rootDiagUnit_mul (a b : Fin t.rank → Kˣ) :
    rootDiagUnit t a * rootDiagUnit t b = rootDiagUnit t (a * b) :=
  Units.ext (rootDiag_mul_rootDiag a b)

end CFSG.StandardType.MpStdE6

namespace CFSG.HardMathSupport.Timmesfeld.Tables.T1b
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem eq_of_rootChar_eq {a b : Fin τ.rank → Kˣ} (h : ∀ v, rootChar a v = rootChar b v) :
    a = b :=
  funext fun i => by rw [← RankThree.PartOne.KE.CTTorus.rootChar_single a i, ← RankThree.PartOne.KE.CTTorus.rootChar_single b i, h]

end CFSG.HardMathSupport.Timmesfeld.Tables.T1b

namespace CFSG.StandardType.SmallExcC12
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem rootDiagUnit_pow_eq {τ : Tag} {K : Type} [Field K] (b : Fin τ.rank → Kˣ) (n : ℕ) :
    rootDiagUnit τ (b ^ n) = rootDiagUnit τ b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, CFSG.LieType.Chevalley.rootDiagUnit_one]
  | succ n ih => rw [pow_succ, CFSG.LieType.Chevalley.rootDiagUnit_mul, ih, pow_succ]

end CFSG.StandardType.SmallExcC12

namespace CFSG.StandardType.E6ThreeModel
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped Pointwise

public theorem rootDiagUnit_zpow {τ : Tag} {K : Type} [Field K] (b : Fin τ.rank → Kˣ)
    (n : ℤ) : rootDiagUnit τ b ^ n = rootDiagUnit τ (b ^ n) := by
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, rootDiagUnit_pow]
  · rw [zpow_negSucc, zpow_negSucc, rootDiagUnit_pow, rootDiagUnit_inv]

end CFSG.StandardType.E6ThreeModel
