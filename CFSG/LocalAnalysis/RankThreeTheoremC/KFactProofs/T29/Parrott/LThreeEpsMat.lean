module

public import CFSG.RankThree.PartTwo.Sec4.LThreePiTypes
import CFSG.Mathlib.Combinatorics.SimpleGraph.AdjMatrix

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.T29.Parrott

open Matrix CFSG.RankThree.PartTwo.Sec4 CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial

section Group

end Group

section Field

variable {K : Type} [Field K]

theorem diagUnits_mem_statedScalars_iff (a b c : Kˣ) :
    diagUnits a b c ∈ StatedScalars (Fin 3) K ↔ b = a ∧ c = a := by
  have h := diagHom_mem_statedScalars_iff (a, b, c)
  change diagUnits a b c ∈ StatedScalars (Fin 3) K ↔ _ at h
  rw [h]
  simp only [ratioHom, MonoidHom.coe_mk, OneHom.coe_mk, Prod.mk_eq_one, mul_inv_eq_one]

theorem not_mem_statedScalars_of_entry_eq_zero {A : GL (Fin 3) K} (i : Fin 3)
    (h : (A : Matrix (Fin 3) (Fin 3) K) i i = 0) : A ∉ StatedScalars (Fin 3) K := by
  rintro ⟨c, rfl⟩
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, diagonal_apply_eq] at h
  exact c.ne_zero h

theorem conj_mem_statedScalars_iff (g A : GL (Fin 3) K) :
    g * A * g⁻¹ ∈ StatedScalars (Fin 3) K ↔ A ∈ StatedScalars (Fin 3) K := by
  have h := inv_conj_mem_statedScalars_iff g⁻¹ A
  rwa [inv_inv] at h

theorem diagTau_eq_diagUnits' {τ : K} (hτ : τ ^ 3 = 1) :
    ∃ t : Kˣ, (t : K) = τ ∧ diagTau hτ = diagUnits t (t ^ 2) 1 := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  exact ⟨Units.mk0 τ hτ0, rfl, diagTau_eq_diagUnits hτ hτ0⟩

theorem cycThree_mul_diagUnits_not_mem (a b c : Kˣ) :
    cycThree * diagUnits a b c ∉ StatedScalars (Fin 3) K := by
  refine not_mem_statedScalars_of_entry_eq_zero 0 ?_
  rw [Units.val_mul, coe_cycThree, coe_diagUnits]
  simp

theorem frobGL_diagTau {σ : K ≃+* K} (hσ : orderOf σ = 3) {τ : K} (hτ : τ ^ 3 = 1) :
    frobGL σ (diagTau hτ) = diagTau hτ := by
  have h := apply_eq_of_pow_three_eq_one hσ hτ
  apply Units.ext
  rw [coe_frobGL, coe_diagTau]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h]

theorem frobGL_scalar_of_pow_three {σ : K ≃+* K} (hσ : orderOf σ = 3) {ζ : Kˣ}
    (hζ : (ζ : K) ^ 3 = 1) :
    frobGL σ (GeneralLinearGroup.scalar (Fin 3) ζ) = GeneralLinearGroup.scalar (Fin 3) ζ := by
  rw [frobGL_scalar]
  congr 1
  exact Units.ext (apply_eq_of_pow_three_eq_one hσ hζ)

variable {π : Bool} {p f : ℕ}

theorem exists_mem_slPi_mul_diag (hK : PiField π p f K) {g : GL (Fin 3) K}
    (hg : g ∈ glPi π 3 (p ^ f) K) :
    ∃ t : Kˣ, t ∈ rootsOfUnity (qSubPi π (p ^ f)) K ∧ g * diagUnits t 1 1 ∈ slPi π 3 (p ^ f) K := by
  have hπ : π = false → UnitaryFieldData p f K := fun h => by subst h; exact hK.unitary
  have hdet := det_mem_rootsOfUnity hK hg
  refine ⟨(GeneralLinearGroup.det g)⁻¹, inv_mem hdet, ?_⟩
  rw [mem_slPi_iff hπ]
  refine ⟨mul_mem hg (diagUnits_mem_glPi hK (inv_mem hdet) (one_mem _) (one_mem _)), ?_⟩
  rw [Units.val_mul, det_mul, coe_diagUnits, det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Units.val_one, mul_one]
  rw [Units.val_inv_eq_inv_val, GeneralLinearGroup.val_det_apply]
  exact mul_inv_cancel₀ (g.isUnit.map (Matrix.detMonoidHom : Matrix (Fin 3) (Fin 3) K →* K)).ne_zero

theorem exists_slPi_conj_diagUnits (hK : PiField π p f K) {g : GL (Fin 3) K}
    (hg : g ∈ glPi π 3 (p ^ f) K) :
    ∃ s ∈ slPi π 3 (p ^ f) K, ∀ a b c : Kˣ,
      s * diagUnits a b c * s⁻¹ = g * diagUnits a b c * g⁻¹ := by
  obtain ⟨t, -, hs⟩ := exists_mem_slPi_mul_diag hK hg
  refine ⟨_, hs, fun a b c => ?_⟩
  have hc := RankThree.PartTwo.Sec12.KS128Move.diagUnits_comm t 1 1 a b c
  calc g * diagUnits t 1 1 * diagUnits a b c * (g * diagUnits t 1 1)⁻¹
      = g * (diagUnits t 1 1 * diagUnits a b c) * (diagUnits t 1 1)⁻¹ * g⁻¹ := by group
    _ = g * (diagUnits a b c * diagUnits t 1 1) * (diagUnits t 1 1)⁻¹ * g⁻¹ := by rw [hc]
    _ = g * diagUnits a b c * g⁻¹ := by group

end Field

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.T29.Parrott
