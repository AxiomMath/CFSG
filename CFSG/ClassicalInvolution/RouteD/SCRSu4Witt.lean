module

public import CFSG.ClassicalInvolution.RouteD.SCRSu4Base

public section

namespace CFSG.ClassicalInvolution.RouteD.SCRSu4

open Matrix CFSG.ClassicalInvolution.Phan CFSG.ClassicalInvolution.Models
  CFSG.LieType.Universal.Unitary CFSG.ClassicalGroups.Unitary CFSG.LieType.BorelTits
open scoped MatrixGroups
open CFSG.ClassicalInvolution.ModelFacts.Orth15.OuterU4 (aSU suMat_aSU suMat_blockEmb_zero
  suMat_blockEmb_two suMat_rootInvSU_four)

variable {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]


@[expose] def wittW (fp fm gp gm : Fin 2 → K) : Matrix (Fin 4) (Fin 4) K :=
  !![fp 0, 0, 0, fm 0; fp 1, 0, 0, fm 1; 0, gp 0, gm 0, 0; 0, gp 1, gm 1, 0]

theorem wittW_gram (fp fm gp gm : Fin 2 → K)
    (hσ : IsUnitaryInvolution (unitaryInvolution K p f))
    (h1 : unitaryInvolution K p f (fp 0) * fp 0 + unitaryInvolution K p f (fp 1) * fp 1 = 0)
    (h2 : unitaryInvolution K p f (fm 0) * fm 0 + unitaryInvolution K p f (fm 1) * fm 1 = 0)
    (h3 : unitaryInvolution K p f (fp 0) * fm 0 + unitaryInvolution K p f (fp 1) * fm 1 = 1)
    (k1 : unitaryInvolution K p f (gp 0) * gp 0 + unitaryInvolution K p f (gp 1) * gp 1 = 0)
    (k2 : unitaryInvolution K p f (gm 0) * gm 0 + unitaryInvolution K p f (gm 1) * gm 1 = 0)
    (k3 : unitaryInvolution K p f (gp 0) * gm 0 + unitaryInvolution K p f (gp 1) * gm 1 = 1) :
    conjTr (unitaryInvolution K p f) (wittW fp fm gp gm) * wittW fp fm gp gm = antidiag 4 := by
  set σ := unitaryInvolution K p f with hσdef
  have h3' : σ (fm 0) * fp 0 + σ (fm 1) * fp 1 = 1 := by
    have := congrArg σ h3
    simp only [map_add, map_mul, hσ.invol, map_one] at this
    linear_combination this
  have k3' : σ (gm 0) * gp 0 + σ (gm 1) * gp 1 = 1 := by
    have := congrArg σ k3
    simp only [map_add, map_mul, hσ.invol, map_one] at this
    linear_combination this
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [wittW, conjTr, Matrix.mul_apply, Fin.sum_univ_four, antidiag, Fin.rev, h1, h2, h3, h3',
      k1, k2, k3, k3']

theorem wittW_det_ne_zero (fp fm gp gm : Fin 2 → K)
    (hgram : conjTr (unitaryInvolution K p f) (wittW fp fm gp gm) * wittW fp fm gp gm =
      antidiag 4) : (wittW fp fm gp gm).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det hgram
  rw [Matrix.det_mul, h, mul_zero] at this
  exact det_antidiag_ne_zero 4 this.symm

theorem xU_mul_wittW (fp fm gp gm : Fin 2 → K) :
    suMat (xU K p f) * wittW fp fm gp gm =
      wittW fp fm gp gm * Matrix.diagonal ![-1, 1, 1, -1] := by
  simp only [xU, suMat_rootInvSU_four]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [wittW, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]

theorem phiU_mul_wittW {ι : K} (B B' : Su K p f 2) (fp fm gp gm : Fin 2 → K)
    (hfp : suMat B *ᵥ fp = ι • fp) (hfm : suMat B *ᵥ fm = (-ι) • fm)
    (hgp : suMat B' *ᵥ gp = ι • gp) (hgm : suMat B' *ᵥ gm = (-ι) • gm) :
    suMat (phiU K p f (B, B')) * wittW fp fm gp gm =
      wittW fp fm gp gm * Matrix.diagonal ![ι, ι, -ι, -ι] := by
  have e1 := fun r => congrFun hfp r
  have e2 := fun r => congrFun hfm r
  have e3 := fun r => congrFun hgp r
  have e4 := fun r => congrFun hgm r
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4
  rw [phiU_apply, suMat_mul, suMat_blockEmb_zero, suMat_blockEmb_two]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [wittW, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
  all_goals first
    | linear_combination e1 0 | linear_combination e1 1
    | linear_combination e2 0 | linear_combination e2 1
    | linear_combination e3 0 | linear_combination e3 1
    | linear_combination e4 0 | linear_combination e4 1

end CFSG.ClassicalInvolution.RouteD.SCRSu4
