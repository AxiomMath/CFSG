module

public import CFSG.RankThree.PartTwo.Sec4.LThreePiTypes
public import CFSG.Assembly.RankThreeEvenDefs
import CFSG.RankThree.PartTwo.Sec16.Item1613StepsProofFixMat
import CFSG.RankThree.PartTwo.Sec4.LThreePiProj
import CFSG.RankThree.PartTwo.Sec4.LThreePiCaseI
import CFSG.RankThree.PartTwo.Sec12.KS128NotHJPGL
import CFSG.RankThree.PartTwo.Sec4.LThreePiFieldFour
import CFSG.Shared.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs_2

public section

namespace CFSG.RankThree.PartTwo.Sec16.Proof1613Res

open CFSG CFSG.RankThree.PartTwo.Sec4
open CFSG.Assembly.LowTwoRank (StatedScalars)
open CFSG.Assembly.RankThreeEven (projImage)
open CFSG.LocalAnalysis.ComponentInitial (UnitaryFieldData)
open Matrix (ProjGenLinGroup GeneralLinearGroup)
open scoped Matrix

variable {K : Type} [Field K]

theorem commute_of_commute_diagTau {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1) {h k : GL (Fin 3) K}
    (hh : h * diagTau hτ = diagTau hτ * h) (hk : k * diagTau hτ = diagTau hτ * k) :
    h * k = k * h := by
  have zh := Sec4.offdiag_eq_zero_of_commute_diagTau hτ hτ1 hh
  have zk := Sec4.offdiag_eq_zero_of_commute_diagTau hτ hτ1 hk
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  have h01 := zh 0 1 (by decide)
  have h02 := zh 0 2 (by decide)
  have h10 := zh 1 0 (by decide)
  have h12 := zh 1 2 (by decide)
  have h20 := zh 2 0 (by decide)
  have h21 := zh 2 1 (by decide)
  have k01 := zk 0 1 (by decide)
  have k02 := zk 0 2 (by decide)
  have k10 := zk 1 0 (by decide)
  have k12 := zk 1 2 (by decide)
  have k20 := zk 2 0 (by decide)
  have k21 := zk 2 1 (by decide)
  fin_cases i <;> fin_cases j <;>
    simp [h01, h02, h10, h12, h20, h21, k01, k02, k10, k12, k20, k21, mul_comm]

variable {p f : ℕ} {π : Bool}

theorem type1_of_commute_type3 (hK : PiField π p f K) (hq : ModThree π (p ^ f))
    {y : GL (Fin 3) K} (hy3 : Type123 π (p ^ f) K y 3) {s : GL (Fin 3) K}
    (hs : s ∈ slPi π 3 (p ^ f) K) (hs1 : ProjGenLinGroup.mk s ≠ 1)
    (hs3 : ProjGenLinGroup.mk s ^ 3 = 1)
    (hys : ProjGenLinGroup.mk y * ProjGenLinGroup.mk s * (ProjGenLinGroup.mk y)⁻¹ =
      ProjGenLinGroup.mk s) :
    Type123 π (p ^ f) K s 1 := by
  have hπ : π = false → UnitaryFieldData p f K := fun h => by subst h; exact hK.unitary
  have hq' : π = false → ModThree false (p ^ f) := fun h => by subst h; exact hq
  have h3 := hK.three_ne_zero hq
  obtain ⟨τ, hτ, hτ1⟩ := exists_tau hK hq
  have hsH : s ∈ glPi π 3 (p ^ f) K := slPi_le_glPi hπ hs
  have hsZ : s ∉ StatedScalars (Fin 3) K := fun hsZ =>
    hs1 ((mk_eq_one_iff_mem_statedScalars).mpr hsZ)
  have hs3' : s ^ 3 ∈ StatedScalars (Fin 3) K := by
    rw [← mk_eq_one_iff_mem_statedScalars, map_pow, hs3]
  have hsdet : (s : Matrix (Fin 3) (Fin 3) K).det = 1 := ((mem_slPi_iff hπ).mp hs).2
  have hysZ : y * s * y⁻¹ * s⁻¹ ∈ StatedScalars (Fin 3) K := by
    rw [← mk_eq_one_iff_mem_statedScalars, map_mul, map_mul, map_mul, map_inv, map_inv, hys,
      mul_inv_cancel]
  obtain ⟨lam, hlam⟩ := hysZ
  have hysl : y * s * y⁻¹ = GeneralLinearGroup.scalar (Fin 3) lam * s := by
    rw [hlam]
    group
  have hlam1 : lam ≠ 1 := by
    intro hlam1
    refine Sec12.KS128NotHJTC.false_of_commute_irreducible hτ hτ1 h3 hsdet hs3' hsZ ?_ hy3.2.2
    rw [hlam1, map_one, one_mul] at hysl
    calc y * s = y * s * y⁻¹ * y := by group
      _ = s * y := by rw [hysl]
  have htr := trace_eq_zero_of_conj_eq_scalar_mul hlam1 hysl
  have hsZ' : s ∉ zPi π 3 (p ^ f) K := fun hz =>
    hsZ (mem_statedScalars_of_mem_zPi hK hq hτ hτ1 hz)
  have hs3'' : s ^ 3 ∈ zPi π 3 (p ^ f) K := by
    rw [zPi_eq hπ hq' hτ hτ1]
    exact ⟨pow_mem hsH 3, hs3'⟩
  rcases type123_exhaust hK hq hsH hsZ' hs3'' with h1 | h2 | h3'
  · exact h1
  · exact absurd htr (trace_ne_zero_of_type2 hK hq h2)
  · exact absurd ⟨s, hs, fun m _ => rfl⟩ (not_inner_of_type3 hK hq hsH h3')

theorem commute_of_sq_of_commute_type1 (hK : PiField π p f K) (hq : ModThree π (p ^ f))
    {s : GL (Fin 3) K} (hs1 : Type123 π (p ^ f) K s 1) {h k : GL (Fin 3) K}
    (hh2 : h ^ 2 ∈ StatedScalars (Fin 3) K) (hk2 : k ^ 2 ∈ StatedScalars (Fin 3) K)
    (hhs : ProjGenLinGroup.mk h * ProjGenLinGroup.mk s =
      ProjGenLinGroup.mk s * ProjGenLinGroup.mk h)
    (hks : ProjGenLinGroup.mk k * ProjGenLinGroup.mk s =
      ProjGenLinGroup.mk s * ProjGenLinGroup.mk k) :
    ProjGenLinGroup.mk h * ProjGenLinGroup.mk k =
      ProjGenLinGroup.mk k * ProjGenLinGroup.mk h := by
  obtain ⟨τ, hτ, hτ1, z, hz, g, -, hD⟩ := hs1
  obtain ⟨ζ, -, hζ⟩ := exists_scalar_of_mem_zPi hK hq hτ hτ1 hz
  have hsc : ∀ (c : Kˣ) (A : GL (Fin 3) K),
      A * GeneralLinearGroup.scalar (Fin 3) c = GeneralLinearGroup.scalar (Fin 3) c * A :=
    fun c A => (CFSG.ClassicalGroups.UnitaryFlag.commute_scalar c A).eq
  have hcomm : ∀ x : GL (Fin 3) K, x ^ 2 ∈ StatedScalars (Fin 3) K →
      ProjGenLinGroup.mk x * ProjGenLinGroup.mk s =
        ProjGenLinGroup.mk s * ProjGenLinGroup.mk x → x * s = s * x := by
    intro x hx2 hxs
    have hxsZ : x * s * x⁻¹ * s⁻¹ ∈ StatedScalars (Fin 3) K := by
      rw [← mk_eq_one_iff_mem_statedScalars]
      simp only [map_mul, map_inv]
      rw [hxs]
      group
    obtain ⟨μ, hμ⟩ := hxsZ
    have hxs' : x * s * x⁻¹ = GeneralLinearGroup.scalar (Fin 3) μ * s := by
      rw [hμ]
      group
    have hμ1 := Proof1613Fix.eq_one_of_conj_eq_scalar_mul_of_sq hxs' hx2
    rw [hμ1, map_one, one_mul] at hxs'
    calc x * s = x * s * x⁻¹ * x := by group
      _ = s * x := by rw [hxs']
  have hhs' := hcomm h hh2 hhs
  have hks' := hcomm k hk2 hks
  have hconj : ∀ x : GL (Fin 3) K, x * s = s * x →
      (g⁻¹ * x * g) * diagTau hτ = diagTau hτ * (g⁻¹ * x * g) := by
    intro x hxs
    rw [← hD]
    have hxz : x * z = z * x := by rw [← hζ]; exact (hsc ζ x)
    calc g⁻¹ * x * g * (g⁻¹ * (s * z) * g) = g⁻¹ * (x * s) * z * g := by
          rw [show g⁻¹ * x * g * (g⁻¹ * (s * z) * g) = g⁻¹ * (x * s * z) * g by group]
          group
      _ = g⁻¹ * (s * x) * z * g := by rw [hxs]
      _ = g⁻¹ * s * (x * z) * g := by group
      _ = g⁻¹ * s * (z * x) * g := by rw [hxz]
      _ = g⁻¹ * (s * z) * g * (g⁻¹ * x * g) := by group
  have hc := commute_of_commute_diagTau hτ hτ1 (hconj h hhs') (hconj k hks')
  have hhk : h * k = k * h := by
    calc h * k = g * ((g⁻¹ * h * g) * (g⁻¹ * k * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * k * g) * (g⁻¹ * h * g)) * g⁻¹ := by rw [hc]
      _ = k * h := by group
  rw [← map_mul, ← map_mul, hhk]

end CFSG.RankThree.PartTwo.Sec16.Proof1613Res
