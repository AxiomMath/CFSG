module

public import CFSG.ClassicalInvolution.Models.LinearPairs.Frame
public import CFSG.ClassicalInvolution.Phan.Frames.Action
import CFSG.Mathlib.Algebra.Field.MinimalAxioms

public section

namespace CFSG.ClassicalInvolution.Models

open CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary CFSG.ClassicalInvolution.Phan
  Module Matrix
open scoped MatrixGroups

variable {K : Type} [Field K] {σ : K ≃+* K} {n : ℕ}

@[expose] def suMat (x : SUid σ n) : Matrix (Fin n) (Fin n) K :=
  ((x : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)

@[simp] theorem suMat_mul (x y : SUid σ n) : suMat (x * y) = suMat x * suMat y := rfl

@[simp] theorem suMat_one : suMat (1 : SUid σ n) = 1 := rfl

theorem suMat_mul_suMat_inv (x : SUid σ n) : suMat x * suMat x⁻¹ = 1 := by
  rw [← suMat_mul, mul_inv_cancel, suMat_one]

theorem suMat_inv_mul_suMat (x : SUid σ n) : suMat x⁻¹ * suMat x = 1 := by
  rw [← suMat_mul, inv_mul_cancel, suMat_one]

theorem suMat_injective : Function.Injective (suMat : SUid σ n → Matrix (Fin n) (Fin n) K) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem suMat_smul (x : SUid σ n) (v : Fin n → K) : x • v = suMat x *ᵥ v := rfl

theorem det_suMat (x : SUid σ n) : (suMat x).det = 1 := x.2.1

@[expose] def suToSL (σ : K ≃+* K) (n : ℕ) : SUid σ n →* SL(n, K) where
  toFun x := ⟨suMat x, det_suMat x⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem coe_suToSL (x : SUid σ n) :
    ((suToSL σ n x : SL(n, K)) : Matrix (Fin n) (Fin n) K) = suMat x := rfl

theorem suToSL_injective : Function.Injective (suToSL σ n) := fun _ _ h =>
  suMat_injective (congrArg (fun z : SL(n, K) => (z : Matrix (Fin n) (Fin n) K)) h)

theorem herm_eq_zero_of_eigen (x : SUid σ n) {v w : Fin n → K} {a b : K}
    (hv : suMat x *ᵥ v = a • v) (hw : suMat x *ᵥ w = b • w) (hab : σ a * b ≠ 1) :
    herm σ v w = 0 := by
  have h := herm_smul_smul σ x v w
  rw [suMat_smul, suMat_smul, hv, hw, herm_smul_left, herm_smul_right, ← mul_assoc] at h
  have h' : (σ a * b - 1) * herm σ v w = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hab)

theorem map_signOf_eq_self (b : Bool) : σ (signOf K b) = signOf K b := by
  cases b <;> simp

theorem map_signOf_mul_signOf_ne_one (h2 : (2 : K) ≠ 0) {a b : Bool} (hab : a ≠ b) :
    σ (signOf K a) * signOf K b ≠ 1 := by
  rw [map_signOf_eq_self]
  cases a <;> cases b <;> simp_all [neg_one_ne_one_of_two h2]

theorem orth_eigSpace_neg_one_one (h2 : (2 : K) ≠ 0) (x : SUid σ n) :
    Orth σ (eigSpace (suMat x) (-1)) (eigSpace (suMat x) 1) := by
  intro v hv w hw
  rw [mem_eigSpace] at hv hw
  refine herm_eq_zero_of_eigen x hv hw ?_
  rw [map_neg, map_one, neg_mul, one_mul]
  exact neg_one_ne_one_of_two h2

theorem orth_jointEig (h2 : (2 : K) ≠ 0) (i₁ i₂ : SUid σ n) {s t : Bool × Bool} (hst : s ≠ t) :
    Orth σ (jointEig (suMat i₁) (suMat i₂) s) (jointEig (suMat i₁) (suMat i₂) t) := by
  intro v hv w hw
  rw [mem_jointEig] at hv hw
  by_cases h1 : s.1 = t.1
  · have h2' : s.2 ≠ t.2 := fun h => hst (Prod.ext h1 h)
    exact herm_eq_zero_of_eigen i₂ hv.2 hw.2 (map_signOf_mul_signOf_ne_one h2 h2')
  · exact herm_eq_zero_of_eigen i₁ hv.1 hw.1 (map_signOf_mul_signOf_ne_one h2 h1)

theorem nondeg_of_orth_of_iSup_eq_top {S : Type*} (E : S → Submodule K (Fin n → K))
    (hE : ⨆ s, E s = ⊤) (horth : ∀ s t, s ≠ t → Orth σ (E s) (E t)) (s : S) :
    Nondeg σ (E s) := by
  intro v hv hv'
  refine eq_zero_of_herm σ fun u => ?_
  have hle : (⨆ t, E t) ≤ LinearMap.ker (hermL σ v) := iSup_le fun t w hw => by
    rw [LinearMap.mem_ker, hermL_apply]
    by_cases hts : t = s
    · subst hts
      exact hv' w hw
    · exact horth s t (Ne.symm hts) v hv w hw
  have hu : u ∈ ⨆ t, E t := by
    rw [hE]
    trivial
  have := hle hu
  rwa [LinearMap.mem_ker, hermL_apply] at this

theorem nondeg_jointEig (h2 : (2 : K) ≠ 0) {i₁ i₂ : SUid σ n} (h₁ : suMat i₁ * suMat i₁ = 1)
    (h₂ : suMat i₂ * suMat i₂ = 1) (hc : suMat i₁ * suMat i₂ = suMat i₂ * suMat i₁)
    (s : Bool × Bool) : Nondeg σ (jointEig (suMat i₁) (suMat i₂) s) :=
  nondeg_of_orth_of_iSup_eq_top _
    (iSup_jointEigenspace h2 (toLin'_mul_self h₁) (toLin'_mul_self h₂) (toLin'_mul_comm hc))
    (fun _ _ => orth_jointEig h2 i₁ i₂) s

theorem exists_herm_orthonormal_family (hσ : IsUnitaryInvolution σ) :
    ∀ (d : ℕ) {S : Submodule K (Fin n → K)}, finrank K S = d → Nondeg σ S →
      ∃ b : Fin d → (Fin n → K), (∀ j, b j ∈ S) ∧
        ∀ j k, herm σ (b j) (b k) = if j = k then 1 else 0 := by
  intro d
  induction d with
  | zero => exact fun _ _ => ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ d ih =>
    intro S hS hnd
    have hne : S ≠ ⊥ := by
      rintro rfl
      simp at hS
    obtain ⟨v, hvS, hv⟩ := exists_aniso_of_nondeg hσ hnd hne
    obtain ⟨c, hc⟩ := exists_smul_norm_one hσ hv
    have hsS : c • v ∈ S := S.smul_mem c hvS
    have hs1 : herm σ (c • v) (c • v) ≠ 0 := by
      rw [hc]
      exact one_ne_zero
    have hdim := finrank_eq_inf_perp_add_one hσ hsS hs1
    obtain ⟨b', hb'S, hb'⟩ := ih (S := S ⊓ perp σ (K ∙ c • v)) (by omega)
      (Nondeg.inf_perp_span_singleton hσ hsS hs1 hnd)
    have hperp : ∀ j, herm σ (b' j) (c • v) = 0 := fun j =>
      mem_perp_span_singleton.mp (hb'S j).2
    have hperp' : ∀ j, herm σ (c • v) (b' j) = 0 := fun j =>
      herm_eq_zero_comm σ hσ.invol (hperp j)
    refine ⟨Fin.cons (c • v) b', fun j => ?_, fun j k => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hsS
      · simpa using (hb'S j).1
    · refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
      · rw [Fin.cons_zero, ite_eq_left rfl]
        exact hc
      · rw [Fin.cons_zero, Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero k).symm]
        exact hperp' k
      · rw [Fin.cons_succ, Fin.cons_zero, ite_eq_right (Fin.succ_ne_zero j)]
        exact hperp j
      · rw [Fin.cons_succ, Fin.cons_succ, hb' j k]
        simp

theorem exists_herm_orthonormal_adapted (hσ : IsUnitaryInvolution σ) {S : Type*} [DecidableEq S]
    (E : S → Submodule K (Fin n → K)) (hnd : ∀ s, Nondeg σ (E s))
    (horth : ∀ s t, s ≠ t → Orth σ (E s) (E t)) (ε : Fin n → S)
    (hε : ∀ s, Nat.card {j // ε j = s} = finrank K (E s)) :
    ∃ v : Fin n → (Fin n → K), (∀ j, v j ∈ E (ε j)) ∧
      ∀ j k, herm σ (v j) (v k) = if j = k then 1 else 0 := by
  choose b hbS hb using fun s => exists_herm_orthonormal_family hσ (finrank K (E s)) rfl (hnd s)
  let e : Fin n ≃ Σ s, Fin (finrank K (E s)) :=
    (Equiv.sigmaFiberEquiv ε).symm.trans
      (Equiv.sigmaCongrRight fun s => Finite.equivFinOfCardEq (hε s))
  let w : (Σ s, Fin (finrank K (E s))) → (Fin n → K) := fun x => b x.1 x.2
  have hw : ∀ x y, herm σ (w x) (w y) = if x = y then 1 else 0 := by
    rintro ⟨s, a⟩ ⟨t, c⟩
    by_cases hst : s = t
    · subst hst
      simp only [w, hb s a c, Sigma.mk.injEq, heq_eq_eq, true_and]
    · have hne : (⟨s, a⟩ : Σ s, Fin (finrank K (E s))) ≠ ⟨t, c⟩ := fun h =>
        hst (congrArg Sigma.fst h)
      rw [ite_eq_right hne]
      exact horth s t hst _ (hbS s a) _ (hbS t c)
  refine ⟨fun j => w (e j), fun j => hbS (e j).1 (e j).2, fun j k => ?_⟩
  rw [hw]
  exact if_congr e.injective.eq_iff rfl rfl

theorem exists_su_adapted (hσ : IsUnitaryInvolution σ) {S : Type*} [DecidableEq S] (hn : 0 < n)
    (E : S → Submodule K (Fin n → K)) (hnd : ∀ s, Nondeg σ (E s))
    (horth : ∀ s t, s ≠ t → Orth σ (E s) (E t)) (ε : Fin n → S)
    (hε : ∀ s, Nat.card {j // ε j = s} = finrank K (E s)) :
    ∃ g : SUid σ n, ∀ j, g • (Pi.single j 1 : Fin n → K) ∈ E (ε j) := by
  obtain ⟨v, hvE, hv⟩ := exists_herm_orthonormal_adapted hσ E hnd horth ε hε
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    obtain ⟨g, hg⟩ := exists_mem_SUid_smul_single (σ := σ) hv
    refine ⟨g, fun j => ?_⟩
    obtain ⟨a, -, ha⟩ := hg j
    rw [ha]
    exact (E (ε j)).smul_mem a (hvE j)

theorem exists_su_frame (hσ : IsUnitaryInvolution σ) (h2 : (2 : K) ≠ 0) (hn : 0 < n)
    {i₁ i₂ : SUid σ n} (h₁ : suMat i₁ * suMat i₁ = 1) (h₂ : suMat i₂ * suMat i₂ = 1)
    (hc : suMat i₁ * suMat i₂ = suMat i₂ * suMat i₁) (ε : Fin n → Bool × Bool)
    (hε : ∀ s, Nat.card {j // ε j = s} = finrank K (jointEig (suMat i₁) (suMat i₂) s)) :
    ∃ g : SUid σ n,
      suMat i₁ * suMat g = suMat g * Matrix.diagonal (fun j => signOf K (ε j).1) ∧
      suMat i₂ * suMat g = suMat g * Matrix.diagonal (fun j => signOf K (ε j).2) := by
  obtain ⟨g, hg⟩ := exists_su_adapted hσ hn (jointEig (suMat i₁) (suMat i₂))
    (nondeg_jointEig h2 h₁ h₂ hc) (fun _ _ => orth_jointEig h2 i₁ i₂) ε hε
  refine ⟨g, ?_, ?_⟩
  · ext a j
    rw [Matrix.mul_diagonal]
    have := congr_fun (mem_jointEig.mp (hg j)).1 a
    rw [suMat_smul, Matrix.mulVec_single_one] at this
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
  · ext a j
    rw [Matrix.mul_diagonal]
    have := congr_fun (mem_jointEig.mp (hg j)).2 a
    rw [suMat_smul, Matrix.mulVec_single_one] at this
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this

end CFSG.ClassicalInvolution.Models

end

namespace CFSG.ClassicalInvolution.RouteD.SCRSu4
open Matrix
open CFSG.ClassicalInvolution.Phan
open CFSG.ClassicalInvolution.Models
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K] {p : ℕ} {f : ℕ} [Fact p.Prime] [CharP K p]

public theorem conjTr_eq_neg_of_sq (B : Su K p f 2) (hB : suMat B * suMat B = -1) :
    conjTr (unitaryInvolution K p f) (suMat B) = -suMat B := by
  have h1 : conjTr (unitaryInvolution K p f) (suMat B) * suMat B = 1 := B.2.2
  calc conjTr (unitaryInvolution K p f) (suMat B) =
      conjTr (unitaryInvolution K p f) (suMat B) * (suMat B * suMat B) * (-1) := by
        rw [hB]; simp
    _ = -suMat B := by
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul, mul_neg_one]

end CFSG.ClassicalInvolution.RouteD.SCRSu4

namespace CFSG.ClassicalInvolution.RouteD.SCRSu4
open Matrix
open CFSG.ClassicalInvolution.Phan
open CFSG.ClassicalInvolution.Models
open CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K] {p : ℕ} {f : ℕ} [Fact p.Prime] [CharP K p]

public theorem exists_witt_pair (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι * ι = -1)
    (hσι : unitaryInvolution K p f ι = ι) (B : Su K p f 2) (hB : suMat B * suMat B = -1) :
    ∃ fp fm : Fin 2 → K, suMat B *ᵥ fp = ι • fp ∧ suMat B *ᵥ fm = (-ι) • fm ∧
      unitaryInvolution K p f (fp 0) * fp 0 + unitaryInvolution K p f (fp 1) * fp 1 = 0 ∧
      unitaryInvolution K p f (fm 0) * fm 0 + unitaryInvolution K p f (fm 1) * fm 1 = 0 ∧
      unitaryInvolution K p f (fp 0) * fm 0 + unitaryInvolution K p f (fp 1) * fm 1 = 1 := by
  set σ := unitaryInvolution K p f with hσdef
  set Bm := suMat B with hBm
  have hB' : conjTr σ Bm = -Bm := conjTr_eq_neg_of_sq B hB
  have hdet : Bm.det = 1 := B.2.1
  set Xp : Matrix (Fin 2) (Fin 2) K := Bm + ι • 1 with hXp
  set Xm : Matrix (Fin 2) (Fin 2) K := Bm - ι • 1 with hXm
  set Y : Matrix (Fin 2) (Fin 2) K := 1 + ι • Bm with hY
  have hBe : ∀ i j, σ (Bm j i) = -Bm i j := by
    intro i j
    have := congrFun (congrFun hB' i) j
    simpa [conjTr] using this
  have hone : ∀ i j, σ ((1 : Matrix (Fin 2) (Fin 2) K) j i) =
      (1 : Matrix (Fin 2) (Fin 2) K) i j := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  have hcXp : conjTr σ Xp = -Bm + ι • 1 := by
    ext a b
    simp only [hXp, conjTr, Matrix.transpose_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.neg_apply, map_add, map_mul, hσι, smul_eq_mul, hBe, hone]
  have hcXm : conjTr σ Xm = -Bm - ι • 1 := by
    ext a b
    simp only [hXm, conjTr, Matrix.transpose_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.neg_apply, map_sub, map_mul, hσι, smul_eq_mul, hBe, hone]
  have P1 : conjTr σ Xp * Xp = 0 := by
    rw [hcXp, hXp]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hB]
    match_scalars <;> first | ring1 | linear_combination hι
  have P2 : conjTr σ Xm * Xm = 0 := by
    rw [hcXm, hXm]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hB]
    match_scalars <;> first | ring1 | linear_combination hι
  have P3 : conjTr σ Xp * Xm = (2 : K) • Y := by
    rw [hcXp, hXm, hY]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hB]
    match_scalars <;> first | ring1 | linear_combination hι | linear_combination (-1 : K) * hι
  have P4 : Bm * Xp = ι • Xp := by
    rw [hXp]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, hB, hι]
    match_scalars <;> ring1
  have P5 : Bm * Xm = (-ι) • Xm := by
    rw [hXm]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, hB]
    match_scalars <;> first | ring1 | linear_combination hι | linear_combination (-1 : K) * hι
  have hι0 : ι ≠ 0 := by
    rintro rfl
    simp at hι
  have hY0 : Y ≠ 0 := by
    intro h0
    have e00 : 1 + ι * Bm 0 0 = 0 := by
      have := congrFun (congrFun h0 0) 0
      simpa [hY] using this
    have e11 : 1 + ι * Bm 1 1 = 0 := by
      have := congrFun (congrFun h0 1) 1
      simpa [hY] using this
    have e01 : ι * Bm 0 1 = 0 := by
      have := congrFun (congrFun h0 0) 1
      simpa [hY] using this
    have e10 : ι * Bm 1 0 = 0 := by
      have := congrFun (congrFun h0 1) 0
      simpa [hY] using this
    have b01 : Bm 0 1 = 0 := (mul_eq_zero.mp e01).resolve_left hι0
    have b10 : Bm 1 0 = 0 := (mul_eq_zero.mp e10).resolve_left hι0
    have b00 : Bm 0 0 = ι := by linear_combination (-ι) * e00 + (Bm 0 0) * hι
    have b11 : Bm 1 1 = ι := by linear_combination (-ι) * e11 + (Bm 1 1) * hι
    have := hdet
    rw [Matrix.det_fin_two, b00, b11, b01, b10] at this
    apply h2
    linear_combination hι - this
  obtain ⟨i, j, hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hY0 (by ext a b; exact hcon a b)
  set c : K := (2 * Y i j)⁻¹ with hc
  have h2Y : 2 * Y i j ≠ 0 := mul_ne_zero h2 hij
  have h4 : Bm *ᵥ (fun r => Xp r i) = ι • fun r => Xp r i := by
    ext r
    have := congrFun (congrFun P4 r) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have h5 : Bm *ᵥ (fun r => Xm r j) = (-ι) • fun r => Xm r j := by
    ext r
    have := congrFun (congrFun P5 r) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have g1 : σ (Xp 0 i) * Xp 0 i + σ (Xp 1 i) * Xp 1 i = 0 := by
    have := congrFun (congrFun P1 i) i
    simpa [conjTr, Matrix.mul_apply, Fin.sum_univ_two] using this
  have g2 : σ (Xm 0 j) * Xm 0 j + σ (Xm 1 j) * Xm 1 j = 0 := by
    have := congrFun (congrFun P2 j) j
    simpa [conjTr, Matrix.mul_apply, Fin.sum_univ_two] using this
  have g3 : σ (Xp 0 i) * Xm 0 j + σ (Xp 1 i) * Xm 1 j = 2 * Y i j := by
    have := congrFun (congrFun P3 i) j
    simpa [conjTr, Matrix.mul_apply, Fin.sum_univ_two] using this
  refine ⟨fun r => Xp r i, c • fun r => Xm r j, h4, ?_, g1, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, h5, smul_comm]
  · show σ (c * Xm 0 j) * (c * Xm 0 j) + σ (c * Xm 1 j) * (c * Xm 1 j) = 0
    simp only [map_mul]
    linear_combination (σ c * c) * g2
  · show σ (Xp 0 i) * (c * Xm 0 j) + σ (Xp 1 i) * (c * Xm 1 j) = 1
    have : c * (2 * Y i j) = 1 := by rw [hc]; exact inv_mul_cancel₀ h2Y
    linear_combination c * g3 + this

end CFSG.ClassicalInvolution.RouteD.SCRSu4
