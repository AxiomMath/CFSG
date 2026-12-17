module

public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismData
import CFSG.LocalAnalysis.ComponentInitial.LinearHigherFieldInvolution
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1.Ln
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K] [Finite K] {n : ℕ}

public theorem eq_scalar_of_conjAut_eq_one (hn : 3 ≤ n) {A : GL (Fin n) K} (h : conjAut n K A = 1) :
    ∃ c : Kˣ, Matrix.GeneralLinearGroup.scalar (Fin n) c = A := by
  obtain ⟨-, c, hc⟩ := eq_one_of_conjAut_mul_fieldAut_eq_one hn A 1 (by simpa using h)
  exact ⟨c, hc⟩

end CFSG.GH74.GLS.Stage2.Bender.Thm1.Ln

namespace CFSG.GH74.Generic.BProg.B2.GenLocL3NFAux
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix
variable {K : Type} [Field K] [Finite K]

public theorem _root_.CFSG.Quasithin.H13.NQTerm.conj_injective_projectiveSL_three : Function.Injective
    (MulAut.conj : projectiveSL 3 K →* MulAut (projectiveSL 3 K)) := by
  rw [injective_iff_map_eq_one]
  intro s hs
  obtain ⟨g, rfl⟩ := LinearFlag.proj_surjective 3 K s
  rw [← conjAut_toGL] at hs
  have h1 : LinearFlag.conjAut 3 K (SpecialLinearGroup.toGL g) * LinearFlag.fieldAut 3 K 1 = 1 := by
    rw [map_one, mul_one]; exact hs
  obtain ⟨-, u, hu⟩ := eq_one_of_conjAut_mul_fieldAut_eq_one (by norm_num) _ _ h1
  have hgu : (g : Matrix (Fin 3) (Fin 3) K) = scalar (Fin 3) (u : K) := by
    have h2 := congrArg (fun M : GL (Fin 3) K => (M : Matrix (Fin 3) (Fin 3) K)) hu
    simpa [GeneralLinearGroup.coe_scalar] using h2.symm
  have hun : u ^ 3 = 1 := by
    apply Units.ext
    have h3 := g.2
    rw [hgu, scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h3
    rw [Units.val_pow_eq_pow_val, h3, Units.val_one]
  exact (QuotientGroup.eq_one_iff g).2 ⟨u, hun, hgu⟩

end CFSG.GH74.Generic.BProg.B2.GenLocL3NFAux

namespace CFSG.LieType.SeitzGeneration
open Module
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {F : Type} [Field F]

public theorem sgo_conjAut_range {p : ℕ} {g : GL (Fin p) F} {μ : Fˣ}
    (hμ : (g : Matrix (Fin p) (Fin p) F).det = (μ : F) ^ p) :
    conjAut p F g ∈ (MulAut.conj : projectiveSL p F →* MulAut (projectiveSL p F)).range := by
  obtain ⟨g', hg'⟩ : ∃ g' : GL (Fin p) F,
      g' = GeneralLinearGroup.scalar (Fin p) μ⁻¹ * g := ⟨_, rfl⟩
  have hdet : (g' : Matrix (Fin p) (Fin p) F).det = 1 := by
    rw [hg', Units.val_mul, coe_scalarGL, smul_mul, one_mul, Matrix.det_smul, Fintype.card_fin,
      hμ, ← mul_pow, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero μ), one_pow]
  obtain ⟨X₁, hgX⟩ : ∃ X₁ : SpecialLinearGroup (Fin p) F,
      SpecialLinearGroup.toGL X₁ = g' :=
    ⟨⟨(g' : Matrix (Fin p) (Fin p) F), hdet⟩, Units.ext rfl⟩
  have h1 : conjAut p F g = conjAut p F g' := by
    rw [hg', map_mul, conjAut_scalar, one_mul]
  rw [h1, ← hgX]
  have h2 : conjAut p F (SpecialLinearGroup.toGL X₁) = MulAut.conj (proj p F X₁) :=
    LocalAnalysis.RankFourTheoremC.l212in_conjAut_toGL X₁
  rw [h2]
  exact MonoidHom.mem_range.2 ⟨proj p F X₁, rfl⟩

end CFSG.LieType.SeitzGeneration
