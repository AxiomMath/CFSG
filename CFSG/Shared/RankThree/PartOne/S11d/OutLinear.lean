module

public import CFSG.Assembly.GL83LieDefs
public import CFSG.LocalAnalysis.ComponentInitial.SymplecticHigherAutomorphismData
public import CFSG.RankThree.PartTwo.KFacts.AutKinds
import CFSG.RankThree.Classical.SteinbergBYSymplecticFieldDescent
import CFSG.RankThree.PartOne.KC.OrthogonalNoninnerPlaneModel
import CFSG.RankThree.PartOne.S11d.OutLinear

namespace CFSG.HardMathSupport.Dickson.Sec6.OutSpOrth
open CFSG
open CFSG.Open
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.RankThree.PartTwo.KFacts
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.RankThree.PartOne
open CFSG.GroupTheory.SteinbergBK (semilinearFixedSubfield)

public theorem psp_field_descent {r : ℕ} (hr : 2 ≤ r) {K : Type} [Field K] [Finite K] {p f : ℕ}
    (hp : p.Prime) (hf : 1 ≤ f) (hK : Nat.card K = p ^ f)
    {ψ : MulAut (StatedProj (StatedSp r K))} (hψ3 : ψ ^ 3 = 1) (hninn : ¬ IsInnerAut ψ) :
    ∃ (γ : MulAut (StatedProj (StatedSp r K))) (σ : K ≃+* K), orderOf σ = 3 ∧
      ψ = γ * fieldAut r K σ * γ⁻¹ := by
  obtain ⟨-, -, -, -, -, -, -, hidx, hrel, hdesc⟩ :=
    CFSG.RankThree.Classical.SteinbergBY.symplectic_prime_semilinear_field_descent hp hf hr hK
  have hidx' : (spSemilinearAutGroup r K).index ≤ 2 := Nat.le_of_dvd (by norm_num) hidx
  have hE : ψ ∈ spSemilinearAutGroup r K :=
    OutStructure.mem_of_pow_mem_of_index_le_two _ hidx' (by decide : Odd 3)
      (by rw [hψ3]; exact Subgroup.one_mem _)
  have hD : ψ ∉ spLinearAutGroup r K := by
    intro hD
    have hrel2 : (inner (StatedProj (StatedSp r K))).relIndex (spLinearAutGroup r K) ∣ 2 :=
      hrel.trans (Nat.gcd_dvd_left _ _)
    have := inner_normal (StatedProj (StatedSp r K))
    have hmem : ψ ∈ inner (StatedProj (StatedSp r K)) := by
      rcases (Nat.dvd_prime Nat.prime_two).1 hrel2 with hk | hk
      · exact KCOrthogonalNoninner.mem_of_pow_eq_one_of_relIndex_eq_two_pow
          (H := inner (StatedProj (StatedSp r K))) (k := 0) (by rw [hk]; rfl) Nat.prime_three
          (by norm_num) hD hψ3
      · exact KCOrthogonalNoninner.mem_of_pow_eq_one_of_relIndex_eq_two_pow
          (H := inner (StatedProj (StatedSp r K))) (k := 1) (by rw [hk]; rfl) Nat.prime_three
          (by norm_num) hD hψ3
    exact hninn hmem
  have hψord : orderOf ψ = 3 := by
    refine orderOf_eq_prime hψ3 ?_
    intro h1
    exact hninn (h1 ▸ ⟨1, by simp⟩)
  obtain ⟨h3f, σ, hσ, -, h, hhD, hψh⟩ := hdesc 3 Nat.prime_three ψ hE hD hψord
  exact ⟨h, σ, hσ, hψh⟩

end CFSG.HardMathSupport.Dickson.Sec6.OutSpOrth
