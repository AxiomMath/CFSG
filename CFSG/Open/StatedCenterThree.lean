module

public import CFSG.Open.StatedAPI
import CFSG.Mathlib.Data.Matrix.Mul

public section

namespace CFSG.Open.StatedCenterThree

open Matrix

variable {K : Type} [Field K]

theorem card_rootsOfUnity_three [Finite K] (h3 : 3 ∣ Nat.card K - 1) :
    Nat.card (rootsOfUnity 3 K) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) 3 (by rwa [Nat.card_units])
  exact (IsPrimitiveRoot.iff_orderOf.mpr hζ).card_rootsOfUnity'

theorem card_center_statedSL_three [Finite K] (h3 : 3 ∣ Nat.card K - 1) :
    Nat.card (Subgroup.center ↥(StatedSL 3 K)) = 3 := by
  let e : SpecialLinearGroup (Fin 3) K ≃* StatedSL 3 K :=
    (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).trans
      (MulEquiv.subgroupCongr (StatedAPI.statedSL_eq_range_toGL 3 K).symm)
  rw [← Nat.card_congr (Subgroup.centerCongr e).toEquiv,
    Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 3)).toEquiv,
    Fintype.card_fin]
  exact card_rootsOfUnity_three h3

@[expose] def cyc3 : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

theorem cyc3_mul_transpose : (cyc3 : Matrix (Fin 3) (Fin 3) K) * cyc3ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyc3, Matrix.mul_apply, Fin.sum_univ_three]

theorem transpose_mul_cyc3 : (cyc3 : Matrix (Fin 3) (Fin 3) K)ᵀ * cyc3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyc3, Matrix.mul_apply, Fin.sum_univ_three]

@[expose] def cyc3GL : GL (Fin 3) K := ⟨cyc3, cyc3ᵀ, cyc3_mul_transpose, transpose_mul_cyc3⟩

theorem eq_of_diagonal_commute_cyc3 {x : Fin 3 → K}
    (h : diagonal x * cyc3 = cyc3 * diagonal x) : x 1 = x 0 ∧ x 2 = x 0 := by
  have h01 := congrFun (congrFun h 0) 1
  have h12 := congrFun (congrFun h 1) 2
  simp [cyc3, Matrix.mul_apply, Fin.sum_univ_three] at h01 h12
  exact ⟨h01.symm, h12.symm.trans h01.symm⟩

theorem cyc3GL_mem {q : ℕ} (hq : q ≠ 0) : (cyc3GL : GL (Fin 3) K) ∈ StatedSU 3 q K := by
  apply Subgroup.subset_closure
  refine ⟨by simp [cyc3GL, cyc3, det_fin_three], ?_⟩
  have hmap : (cyc3 : Matrix (Fin 3) (Fin 3) K).map (· ^ q) = cyc3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cyc3, zero_pow hq]
  change (cyc3.map (· ^ q))ᵀ * cyc3 = 1
  rw [hmap, transpose_mul_cyc3]

@[expose] def diagGL (a : Kˣ) : GL (Fin 3) K :=
  ⟨diagonal ![(a : K), ((a⁻¹ : Kˣ) : K), 1], diagonal ![((a⁻¹ : Kˣ) : K), (a : K), 1],
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      fin_cases i <;> simp,
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      fin_cases i <;> simp⟩

theorem diagGL_mem {q : ℕ} (hq : q ≠ 0) {a : Kˣ} (ha : a ^ (q + 1) = 1) :
    diagGL a ∈ StatedSU 3 q K := by
  have ha' : (a : K) ^ q * a = 1 := by
    rw [← pow_succ, ← Units.val_pow_eq_pow_val, ha, Units.val_one]
  have hb' : ((a⁻¹ : Kˣ) : K) ^ q * ((a⁻¹ : Kˣ) : K) = 1 := by
    rw [← pow_succ, ← Units.val_pow_eq_pow_val, inv_pow, ha, inv_one, Units.val_one]
  apply Subgroup.subset_closure
  refine ⟨by simp [diagGL, det_diagonal, Fin.prod_univ_three], ?_⟩
  change ((diagonal ![(a : K), ((a⁻¹ : Kˣ) : K), 1]).map (· ^ q))ᵀ *
    diagonal ![(a : K), ((a⁻¹ : Kˣ) : K), 1] = 1
  rw [diagonal_map (f := fun x : K => x ^ q) (zero_pow hq), diagonal_transpose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i
  · exact ha'
  · exact hb'
  · simp

theorem scalar_mem {q : ℕ} (hq : q ≠ 0) (h3 : 3 ∣ q + 1) {c : Kˣ} (hc : c ^ 3 = 1) :
    Matrix.GeneralLinearGroup.scalar (Fin 3) c ∈ StatedSU 3 q K := by
  have hc' : (c : K) ^ q * c = 1 := by
    obtain ⟨m, hm⟩ := h3
    rw [← pow_succ, hm, pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hc,
      one_pow, Units.val_one]
  apply Subgroup.subset_closure
  refine ⟨?_, ?_⟩
  · rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Units.val_pow_eq_pow_val, hc,
      Units.val_one]
  · change ((Matrix.scalar (Fin 3) (c : K)).map (· ^ q))ᵀ * Matrix.scalar (Fin 3) (c : K) = 1
    rw [Matrix.scalar_apply, diagonal_map (f := fun x : K => x ^ q) (zero_pow hq),
      diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact hc'

theorem two_le_of_card_eq_sq [Finite K] {q : ℕ} (hK : Nat.card K = q ^ 2) : 2 ≤ q := by
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  rw [hK] at h1
  by_contra h
  interval_cases q <;> simp at h1

theorem sq_sub_one_eq {q : ℕ} (hq : 1 ≤ q) : q ^ 2 - 1 = (q - 1) * (q + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  apply Nat.sub_eq_of_eq_add
  ring

theorem exists_orderOf_eq [Finite K] {q : ℕ} (hK : Nat.card K = q ^ 2) :
    ∃ a : Kˣ, orderOf a = q + 1 := by
  have hq := two_le_of_card_eq_sq hK
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  refine ⟨g ^ (q - 1), ?_⟩
  rw [orderOf_pow' g (by omega), hg, Nat.card_units, hK, sq_sub_one_eq (by omega),
    Nat.gcd_eq_right (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ (by omega)]

theorem card_center_statedSU_three [Finite K] {q : ℕ} (hK : Nat.card K = q ^ 2) (h3 : 3 ∣ q + 1) :
    Nat.card (Subgroup.center ↥(StatedSU 3 q K)) = 3 := by
  have hq2 := two_le_of_card_eq_sq hK
  have hq : q ≠ 0 := by omega
  obtain ⟨a, ha⟩ := exists_orderOf_eq hK
  have haq : a ^ (q + 1) = 1 := ha ▸ pow_orderOf_eq_one a
  have ha1 : (a : K) ≠ 1 := fun h => by
    have : a = 1 := Units.ext h
    rw [this, orderOf_one] at ha
    omega
  have ha2 : (a : K) ≠ ((a⁻¹ : Kˣ) : K) := fun h => by
    have h' : a ^ 2 = 1 := by
      rw [sq]
      nth_rw 2 [Units.ext h]
      exact mul_inv_cancel a
    have := orderOf_dvd_of_pow_eq_one h'
    rw [ha] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hb1 : ((a⁻¹ : Kˣ) : K) ≠ 1 := fun h => ha1 (by
    have : a⁻¹ = 1 := Units.ext h
    rw [inv_eq_one.mp this, Units.val_one])
  have hinj : Function.Injective ![(a : K), ((a⁻¹ : Kˣ) : K), 1] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  let S := StatedSU 3 q K
  let φ : rootsOfUnity 3 K → Subgroup.center ↥S := fun ζ =>
    ⟨⟨Matrix.GeneralLinearGroup.scalar (Fin 3) (ζ : Kˣ),
        scalar_mem hq h3 ((mem_rootsOfUnity 3 (ζ : Kˣ)).mp ζ.2)⟩,
      Subgroup.mem_center_iff.mpr fun g => Subtype.ext
        (Matrix.GeneralLinearGroup.scalar_commute (ζ : Kˣ) (g : GL (Fin 3) K)).symm⟩
  have hφi : Function.Injective φ := fun ζ₁ ζ₂ h => by
    have h' := congrArg (fun z : Subgroup.center ↥S =>
      ((((z : ↥S) : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) 0 0)) h
    simp only [φ, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      diagonal_apply_eq] at h'
    exact Subtype.ext (Units.ext h')
  have hφs : Function.Surjective φ := fun z => by
    set M : Matrix (Fin 3) (Fin 3) K := (((z : ↥S) : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)
    have hcomm : ∀ g : ↥S, ((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * M =
        M * ((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) := fun g => by
      have := Subgroup.mem_center_iff.mp z.2 g
      exact congrArg (fun x : ↥S => ((x : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)) this
    have hD := hcomm ⟨diagGL a, diagGL_mem hq haq⟩
    have hdiag := eq_diagonal_of_mul_diagonal_eq hinj hD.symm
    have hP := hcomm ⟨cyc3GL, cyc3GL_mem hq⟩
    change cyc3 * M = M * cyc3 at hP
    rw [hdiag] at hP
    obtain ⟨h1, h2⟩ := eq_of_diagonal_commute_cyc3 hP.symm
    have hMs : M = Matrix.scalar (Fin 3) (M 0 0) := by
      rw [hdiag, Matrix.scalar_apply]
      congr 1
      funext i
      fin_cases i
      · rfl
      · exact h1
      · exact h2
    have hdet := StatedAPI.det_of_mem_statedSU (z : ↥S).2
    change M.det = 1 at hdet
    rw [hMs, Matrix.scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hdet
    have hne : M 0 0 ≠ 0 := fun h0 => by rw [h0] at hdet; simp at hdet
    refine ⟨⟨Units.mk0 (M 0 0) hne, (mem_rootsOfUnity 3 _).mpr (Units.ext (by simpa using hdet))⟩,
      ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    simp only [φ, Matrix.GeneralLinearGroup.coe_scalar, Units.val_mk0]
    exact hMs.symm
  rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hφi, hφs⟩)]
  refine card_rootsOfUnity_three ?_
  rw [hK, sq_sub_one_eq (by omega)]
  exact Dvd.dvd.mul_left h3 _

end CFSG.Open.StatedCenterThree

end

namespace CFSG.ASVolI
open CFSG.Open
open Subgroup

open CFSG.Open.StatedCenterThree in
public theorem burnsideTA12_center_statedSU_le_scalars {K : Type} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) :
    center ↥(StatedSU 3 q K) ≤ (StatedScalars (Fin 3) K).subgroupOf (StatedSU 3 q K) := by
  intro z hz
  have hq2 := two_le_of_card_eq_sq hK
  have hq : q ≠ 0 := by omega
  obtain ⟨a, ha⟩ := exists_orderOf_eq hK
  have haq : a ^ (q + 1) = 1 := ha ▸ pow_orderOf_eq_one a
  have ha1 : (a : K) ≠ 1 := fun h => by
    have : a = 1 := Units.ext h
    rw [this, orderOf_one] at ha
    omega
  have ha2 : (a : K) ≠ ((a⁻¹ : Kˣ) : K) := fun h => by
    have h' : a ^ 2 = 1 := by
      rw [sq]
      nth_rw 2 [Units.ext h]
      exact mul_inv_cancel a
    have := orderOf_dvd_of_pow_eq_one h'
    rw [ha] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hb1 : ((a⁻¹ : Kˣ) : K) ≠ 1 := fun h => ha1 (by
    have : a⁻¹ = 1 := Units.ext h
    rw [inv_eq_one.mp this, Units.val_one])
  have hinj : Function.Injective ![(a : K), ((a⁻¹ : Kˣ) : K), 1] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin 3) (Fin 3) K,
      M = (((z : ↥(StatedSU 3 q K)) : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) := ⟨_, rfl⟩
  have hcomm : ∀ g : ↥(StatedSU 3 q K), ((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * M =
      M * ((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) := fun g => by
    have := Subgroup.mem_center_iff.mp hz g
    rw [hMdef]
    exact congrArg
      (fun x : ↥(StatedSU 3 q K) => ((x : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)) this
  have hD := hcomm ⟨diagGL a, diagGL_mem hq haq⟩
  have hdiag := eq_diagonal_of_mul_diagonal_eq hinj hD.symm
  have hP := hcomm ⟨cyc3GL, cyc3GL_mem hq⟩
  change cyc3 * M = M * cyc3 at hP
  rw [hdiag] at hP
  obtain ⟨h1, h2⟩ := eq_of_diagonal_commute_cyc3 hP.symm
  have hMs : M = Matrix.scalar (Fin 3) (M 0 0) := by
    rw [hdiag, Matrix.scalar_apply]
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact h1
    · exact h2
  have hdet := CFSG.Open.StatedAPI.det_of_mem_statedSU (z : ↥(StatedSU 3 q K)).2
  rw [← hMdef] at hdet
  rw [hMs, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hdet
  have hne : M 0 0 ≠ 0 := fun h0 => by rw [h0] at hdet; simp at hdet
  refine Subgroup.mem_subgroupOf.2 ⟨Units.mk0 (M 0 0) hne, ?_⟩
  apply Units.ext
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Units.val_mk0]
  rw [← hMdef]
  exact hMs.symm

end CFSG.ASVolI

namespace GL83.I713.UnitaryDiag
open Matrix
open CFSG.Open
variable {K : Type} [Field K]

open CFSG.Open.StatedCenterThree in
public theorem cyc3_pow_three : (cyc3 : Matrix (Fin 3) (Fin 3) K) ^ 3 = 1 := by
  rw [pow_succ, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyc3, Matrix.mul_apply, Fin.sum_univ_three]

end GL83.I713.UnitaryDiag

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open

public theorem k3_center_statedSU_three_eq {F : Type} [Field F] [Finite F] {q : ℕ}
    (hF : Nat.card F = q ^ 2) (h3 : 3 ∣ q + 1) :
    Subgroup.center (StatedSU 3 q F) = (StatedScalars (Fin 3) F).subgroupOf (StatedSU 3 q F) := by
  have hq2 := CFSG.Open.StatedCenterThree.two_le_of_card_eq_sq hF
  have hq : q ≠ 0 := by omega
  symm
  refine Subgroup.eq_of_le_of_card_ge (CFSG.Open.StatedAPI.statedScalars_subgroupOf_le_center _) ?_
  rw [CFSG.Open.StatedCenterThree.card_center_statedSU_three hF h3]
  have h3F : 3 ∣ Nat.card F - 1 := by
    rw [hF, CFSG.Open.StatedCenterThree.sq_sub_one_eq (by omega)]
    exact Dvd.dvd.mul_left h3 _
  have hr : Nat.card (rootsOfUnity 3 F) = 3 :=
    CFSG.Open.StatedCenterThree.card_rootsOfUnity_three h3F
  let f : rootsOfUnity 3 F → ↥((StatedScalars (Fin 3) F).subgroupOf (StatedSU 3 q F)) := fun ζ =>
    ⟨⟨Matrix.GeneralLinearGroup.scalar (Fin 3) (ζ : Fˣ),
      CFSG.Open.StatedCenterThree.scalar_mem hq h3 ((mem_rootsOfUnity 3 (ζ : Fˣ)).mp ζ.2)⟩,
      Subgroup.mem_subgroupOf.2 ⟨(ζ : Fˣ), rfl⟩⟩
  refine hr.symm.le.trans (Nat.card_le_card_of_injective f fun ζ₁ ζ₂ h => ?_)
  have h' : ((Matrix.GeneralLinearGroup.scalar (Fin 3) (ζ₁ : Fˣ) : GL (Fin 3) F) :
        Matrix (Fin 3) (Fin 3) F) 0 0 =
      ((Matrix.GeneralLinearGroup.scalar (Fin 3) (ζ₂ : Fˣ) : GL (Fin 3) F) :
        Matrix (Fin 3) (Fin 3) F) 0 0 :=
    congrArg (fun z : ↥((StatedScalars (Fin 3) F).subgroupOf (StatedSU 3 q F)) =>
      ((((z : StatedSU 3 q F) : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 0)) h
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] at h'
  exact Subtype.ext (Units.ext h')

end CFSG.LocalAnalysis.GLTheoremA
