module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace CFSG.QuasithinUnique.Lin2
open scoped MatrixGroups commutatorElement
variable {F : Type} [Field F]

public theorem eq_zero_of_fixed_by_sl2 {w : Fin 2 → F}
    (h : ∀ g : SL(2, F), (g : Matrix (Fin 2) (Fin 2) F).mulVec w = w) : w = 0 := by
  by_contra hw
  obtain ⟨w', hw'0, hw'⟩ : ∃ w' : Fin 2 → F, w' ≠ 0 ∧ w' ≠ w := by
    by_cases h1 : w = ![1, 0]
    · refine ⟨![0, 1], fun e => ?_, fun e => ?_⟩
      · have := congrFun e 1
        simp at this
      · have := congrFun (e.trans h1) 0
        simp at this
    · refine ⟨![1, 0], fun e => ?_, fun e => h1 e.symm⟩
      have := congrFun e 0
      simp at this
  obtain ⟨g, hg⟩ := exists_SL_mulVec_eq hw hw'0
  exact hw' (hg.symm.trans (h g))

end CFSG.QuasithinUnique.Lin2

namespace CFSG.Quasithin.H13.L32A.C.SL3N
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
public theorem eq_bot_or_eq_top (M : AddSubgroup (Fin 3 → F))
    (hM : ∀ (g : SL(3, F)), ∀ v ∈ M, (g : Matrix (Fin 3) (Fin 3) F) *ᵥ v ∈ M) :
    M = ⊥ ∨ M = ⊤ := by
  classical
  by_cases hb : M = ⊥
  · exact Or.inl hb
  right
  obtain ⟨⟨v, hvM⟩, hv0'⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hb
  have hv0 : v ≠ 0 := fun h => hv0' (Subtype.ext h)
  have hmove : ∀ w ∈ M, ∀ (i j : Fin 3) (hij : i ≠ j) (c : F), Pi.single i (c * w j) ∈ M := by
    intro w hw i j hij c
    have h := M.sub_mem (hM (SpecialLinearGroup.transvection hij c) w hw) hw
    rwa [transvection_mulVec_hom, add_sub_cancel_left] at h
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  have hline : ∀ i, i ≠ j → ∀ c : F, (Pi.single i c : Fin 3 → F) ∈ M := by
    intro i hij c
    have := hmove v hvM i j hij (c / v j)
    rwa [div_mul_cancel₀ c hj] at this
  have hall : ∀ (k : Fin 3) (c : F), (Pi.single k c : Fin 3 → F) ∈ M := by
    intro k c
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨i, hik⟩ : ∃ i : Fin 3, i ≠ k := by
        fin_cases k
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      have h1 := hmove (Pi.single i 1) (hline i hik 1) k i (Ne.symm hik) c
      simpa using h1
    · exact hline k hkj c
  rw [eq_top_iff]
  intro w _
  rw [← Finset.univ_sum_single w]
  exact AddSubgroup.sum_mem _ fun k _ => hall k (w k)

end CFSG.Quasithin.H13.L32A.C.SL3N

namespace CFSG.Quasithin.C41Pf.SL3N
open Matrix
open scoped commutatorElement
variable {K : Type} [Field K]

public theorem exists_scalar_of_commute (f : (Fin 2 → K) →+ (Fin 2 → K))
    (hf : ∀ A : SpecialLinearGroup (Fin 2) K, ∀ x,
      f ((A : Matrix (Fin 2) (Fin 2) K) *ᵥ x) = (A : Matrix (Fin 2) (Fin 2) K) *ᵥ f x) :
    ∃ c : K, ∀ x, f x = c • x := by
  set u : SpecialLinearGroup (Fin 2) K := ⟨!![1, 1; 0, 1], by simp⟩ with hu
  have he0 : (u : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0] = ![1, 0] := by
    funext i
    fin_cases i <;> simp [hu, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 := hf u ![1, 0]
  rw [he0] at h1
  have h11 : f ![1, 0] 1 = 0 := by
    have := congrFun h1 0
    simp [hu, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    exact this
  set c : K := f ![1, 0] 0 with hc
  have hfe : f ![1, 0] = c • ![1, 0] := by
    funext i
    fin_cases i <;> simp [h11, hc]
  refine ⟨c, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, smul_zero]
  obtain ⟨A, hA⟩ := exists_sl_mulVec_one_zero_eq hx
  rw [← hA, hf, hfe, Matrix.mulVec_smul]

end CFSG.Quasithin.C41Pf.SL3N

namespace CFSG.GH74.Generic.S3
open CFSG
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem sl2_sq_eq_one (hF : ringChar F ≠ 2) {A : SL(2, F)} (hA : A * A = 1) : A = 1 ∨ A = -1 := by
  have h := congrArg (fun B : SL(2, F) => (B : Matrix (Fin 2) (Fin 2) F)) hA
  have hdet := A.2
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  by_cases hs : (A : Matrix (Fin 2) (Fin 2) F) 0 0 + (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 0
  · exfalso
    have hd : (A : Matrix (Fin 2) (Fin 2) F) 1 1 = -(A : Matrix (Fin 2) (Fin 2) F) 0 0 := by
      linear_combination hs
    apply h2
    rw [hd] at hdet h11
    linear_combination -(hdet + h00)
  · have hb : (A : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
      have : (A : Matrix (Fin 2) (Fin 2) F) 0 1 * ((A : Matrix (Fin 2) (Fin 2) F) 0 0 + (A : Matrix (Fin 2) (Fin 2) F) 1 1) = 0 := by
        linear_combination h01
      exact (mul_eq_zero.1 this).resolve_right hs
    have hc : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
      have : (A : Matrix (Fin 2) (Fin 2) F) 1 0 * ((A : Matrix (Fin 2) (Fin 2) F) 0 0 + (A : Matrix (Fin 2) (Fin 2) F) 1 1) = 0 := by
        linear_combination h10
      exact (mul_eq_zero.1 this).resolve_right hs
    rw [hb, hc] at h00 h11 hdet
    have ha2 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 * (A : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := by linear_combination h00
    have hd2 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 * (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by linear_combination hdet
    have hd : (A : Matrix (Fin 2) (Fin 2) F) 1 1 = (A : Matrix (Fin 2) (Fin 2) F) 0 0 := by
      have h0 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := by
        intro h0; rw [h0] at ha2; simp at ha2
      apply mul_left_cancel₀ h0
      rw [hd2, ha2]
    apply sl2_scalar_eq (r := (A : Matrix (Fin 2) (Fin 2) F) 0 0) (by linear_combination ha2)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, hb, hc, hd]

end CFSG.GH74.Generic.S3

namespace CFSG.Quasithin.H13.L32NSet14

public theorem sl2_sq_of_two {s : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)} {k : ℕ}
    (h : s ^ 2 ^ k = 1) : s ^ 2 = 1 := by
  have h6 := orderOf_dvd_of_pow_eq_one (sl2_pow_six s)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h)
  have hi1 : i ≤ 1 := by
    by_contra hlt
    push Not at hlt
    exact absurd ((Nat.pow_dvd_pow 2 hlt).trans (hi ▸ h6)) (by decide)
  refine orderOf_dvd_iff_pow_eq_one.mp ?_
  rw [hi]
  simpa using Nat.pow_dvd_pow 2 hi1

end CFSG.Quasithin.H13.L32NSet14
