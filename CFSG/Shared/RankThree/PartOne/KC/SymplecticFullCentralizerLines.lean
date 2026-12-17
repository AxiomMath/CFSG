module

public import CFSG.RankThree.PartOne.KC.SymplecticFullCentralizerLines
import CFSG.Mathlib.LinearAlgebra.Transvection.Basic

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
open CFSG.Open
open Polynomial
open CFSG.RankThree.PartOne.KCSpFull
open CFSG.RankThree.Classical
open CFSG.RankThree.PartOne.KCPrimary
open CFSG.RankThree.PartOne.KCUnitary
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.RankThree.PartOne.KCOrthogonal (reciprocalPolynomial)
variable {ℓ : ℕ} {f : ℕ} {p : ℕ} {r : ℕ} {K : Type} [Field K] {Ahat : Subgroup (StatedSp r K)}

public theorem exists_mixing_element_of_paired_sp_uni (S : SpPlaneSetup ℓ f p r K Ahat) {x : StatedSp r K}
    (hxA : x ∈ Ahat) (hx1 : x ≠ 1) {h : primaryFactors (spEnd x)}
    (hne : (h : K[X]) ≠ reciprocalPolynomial (h : K[X]))
    {u w : Fin r ⊕ Fin r → K} (hu : u ∈ primaryComponent (spEnd x) (h : K[X]))
    (hw : w ∈ primaryComponent (spEnd x) (h : K[X]))
    (hind : LinearIndependent (AdjoinRoot (h : K[X]))
      ![(⟨u, hu⟩ : primaryComponent (spEnd x) (h : K[X])), ⟨w, hw⟩]) :
    ∃ g : StatedSp r K, g * x = x * g ∧ g ^ ringChar K = 1 ∧ spEnd g w = w + u := by
  obtain ⟨φ, hφ1, -⟩ := ((S.blocks hxA hx1).paired h hne).factor
  set W := primaryComponent (spEnd x) (h : K[X]) with hWdef
  set E := AdjoinRoot (h : K[X]) with hEdef
  set u₀ : W := ⟨u, hu⟩ with hu₀
  set w₀ : W := ⟨w, hw⟩ with hw₀
  have hwnot : w₀ ∉ Submodule.span E {u₀} := by
    intro hmem
    obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := (LinearIndependent.pair_iff.mp hind) e (-1) (by
      simp only [neg_smul, one_smul]
      rw [he]
      exact add_neg_cancel _)
    exact one_ne_zero (neg_eq_zero.mp h1.2)
  obtain ⟨φ₀, hφ₀w, hφ₀u⟩ := Submodule.exists_le_ker_of_notMem hwnot
  set ψ : Module.Dual E W := (φ₀ w₀)⁻¹ • φ₀ with hψ
  have hψw : ψ w₀ = 1 := by
    rw [hψ, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ₀w]
  have hψu : ψ u₀ = 0 := by
    have h1 : φ₀ u₀ = 0 := hφ₀u (Submodule.mem_span_singleton_self u₀)
    rw [hψ, LinearMap.smul_apply, h1, smul_zero]
  let γ₀ : blockGL (spEnd x) (h : K[X]) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.transvection hψu)
  have hγr : γ₀ ^ ringChar K = 1 := by
    refine ofLinearEquiv_transvection_pow_eq_one hψu ?_
    rw [← map_natCast (algebraMap K E), ringChar.Nat.cast_ringChar, map_zero]
  refine ⟨(φ.symm γ₀ : StatedSp r K), (mem_spSupported.mp (φ.symm γ₀).2).1, ?_, ?_⟩
  · rw [← SubgroupClass.coe_pow, ← map_pow, hγr, map_one, OneMemClass.coe_one]
  · have hg := hφ1 (φ.symm γ₀) w hw
    rw [MulEquiv.apply_symm_apply] at hg
    rw [← hg]
    have hγ : blockApply γ₀ w hw = w + ((ψ w₀ • u₀ : W) : Fin r ⊕ Fin r → K) := rfl
    rw [hγ, hψw, one_smul]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311d
