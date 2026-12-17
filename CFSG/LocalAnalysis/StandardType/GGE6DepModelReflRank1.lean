module

public import CFSG.LocalAnalysis.StandardType.GGE6DepModelDefs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.NoncommRing
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.LocalAnalysis.StandardType.GGE6DepModelDefs
import CFSG.Shared.Mathlib.Algebra.Field.ZMod_3
import CFSG.Shared.Mathlib.GroupTheory.Nilpotent
import CFSG.Shared.Mathlib.LinearAlgebra.Dimension.Localization_2

public section

namespace CFSG.StandardType

namespace E6Dep

private lemma zmod_refl_aux : ∀ a c d : ZMod 3, a - (2 * c) * d = a + c * d := by
  decide +kernel

private lemma zmod_key_aux : ∀ x a q : ZMod 3, -x + a * (-q) = x → x = a * q := by
  decide +kernel

private lemma zmod_solve_two : ∀ x y : ZMod 3, x = y * 2 → y = -x := by
  decide +kernel

private lemma neg_eq_neg_one_smul (w : Vec6) : -w = (-1 : ZMod 3) • w := by
  funext i
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [zmod_neg_one_mul]

private lemma bil6_neg_right (u w : Vec6) : bil6 u (-w) = -bil6 u w := by
  rw [neg_eq_neg_one_smul w, bil6_smul_right, zmod_neg_one_mul]

private lemma gram6_mulVec_eq_zero : ∀ c : Vec6, gram6.mulVec c = 0 → c = 0 := by
  decide +kernel

private lemma reflNorm_mulVec (u v : Vec6) :
    (reflNorm v).mulVec u = u + bil6 u v • v := by
  simp only [reflNorm, reflMat, bil6, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  rw [smul_dotProduct, dotProduct_comm]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact zmod_refl_aux (u i) (u ⬝ᵥ Matrix.mulVec gram6 v) (v i)

private lemma reflMat_gram_mulVec (c u : Vec6) :
    (reflMat (gram6.mulVec c) c).mulVec u = u - bil6 u c • c := by
  rw [reflMat_mulVec, dotProduct_comm, bil6]

theorem isRefl6_cases {T : Mat6} (h5 : ∀ v : Vec6, (T.mulVec v) 5 = v 5)
    (hiso : T.transpose * gram6 * T = gram6) (h2 : T * T = 1)
    (hfix : Fintype.card {v : Vec6 // T.mulVec v = v} * 3 = 3 ^ 6) :
    ∃ c : Vec6, c 5 = 0 ∧
      ((norm6 c = 1 ∧ T = reflNorm c) ∨ (norm6 c = 2 ∧ T = reflMat (gram6.mulVec c) c)) := by
  classical
  set N : Mat6 := T - 1 with hN
  have hT : T = N + 1 := by rw [hN, sub_add_cancel]
  have hNN : N * N = N := by rw [hN]; exact mat_sub_one_sq h2
  have hker : Fintype.card {v : Vec6 // N.mulVec v = 0} = 243 := by
    have hc : Fintype.card {v : Vec6 // N.mulVec v = 0}
        = Fintype.card {v : Vec6 // T.mulVec v = v} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun v => ?_)
      show N.mulVec v = 0 ↔ T.mulVec v = v
      rw [hN, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    rw [hc]
    omega
  obtain ⟨c, l, hc0, hNc, hNl⟩ := exists_vecMulVec_of_idem N hNN hker
  have hNm : ∀ u : Vec6, N.mulVec u = (l ⬝ᵥ u) • c := by
    intro u
    rw [hNl, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  have hTm : ∀ u : Vec6, T.mulVec u = u + (l ⬝ᵥ u) • c := by
    intro u
    rw [hT, Matrix.add_mulVec, Matrix.one_mulVec, hNm u, add_comm]
  have hlc : l ⬝ᵥ c = 1 := by
    have h : (l ⬝ᵥ c) • c = c := (hNm c).symm.trans hNc
    obtain ⟨i, hi⟩ : ∃ i : Fin 6, c i ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hc0 (funext fun i => h' i)
    have hi' := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi'
    exact zmod_mul_eq_self (l ⬝ᵥ c) (c i) hi' hi
  have hTc : T.mulVec c = -c := by
    rw [hTm c, hlc, one_smul]
    ext i
    simpa only [Pi.add_apply, Pi.neg_apply] using zmod_add_self (c i)
  have hkey : ∀ u : Vec6, bil6 u c = (l ⬝ᵥ u) * norm6 c := by
    intro u
    have h := isometry_bil6 hiso u c
    rw [hTm u, hTc, bil6_add_left, bil6_smul_left, bil6_neg_right, bil6_neg_right] at h
    exact zmod_key_aux (bil6 u c) (l ⬝ᵥ u) (bil6 c c) h
  have hnc_ne : norm6 c ≠ 0 := by
    intro h0
    have hgm : gram6.mulVec c = 0 := by
      funext i
      have hh := hkey (Pi.single i 1)
      rw [h0, mul_zero] at hh
      simpa only [bil6, single_one_dotProduct, Pi.zero_apply] using hh
    exact hc0 (gram6_mulVec_eq_zero c hgm)
  have hc5 : c 5 = 0 := by
    have h := congrFun hNc 5
    rw [hN, Matrix.sub_mulVec, Matrix.one_mulVec] at h
    simp only [Pi.sub_apply] at h
    rw [h5 c] at h
    simp only [sub_self] at h
    exact h.symm
  refine ⟨c, hc5, ?_⟩
  rcases zmod3_eq_one_or_two (norm6 c) hnc_ne with hnc | hnc
  · left
    refine ⟨hnc, ?_⟩
    rw [Matrix.ext_iff_mulVec]
    intro u
    rw [hTm u, reflNorm_mulVec]
    have h := hkey u
    rw [hnc, mul_one] at h
    rw [h]
  · right
    refine ⟨hnc, ?_⟩
    rw [Matrix.ext_iff_mulVec]
    intro u
    rw [hTm u, reflMat_gram_mulVec, sub_eq_add_neg, ← neg_smul]
    have h := hkey u
    rw [hnc] at h
    have hlu : l ⬝ᵥ u = -bil6 u c := zmod_solve_two (bil6 u c) (l ⬝ᵥ u) h
    rw [hlu]

end E6Dep

end CFSG.StandardType

end
