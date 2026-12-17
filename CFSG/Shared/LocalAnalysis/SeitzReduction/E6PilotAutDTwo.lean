module

public import CFSG.LieType.Chevalley.ExactNormalFormE
import CFSG.LocalAnalysis.SeitzReduction.E6PilotAutDTwo
import CFSG.RankThree.PartOne.KE.A2Shape

namespace CFSG.StandardType.KGE6
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.SeitzReduction
open CFSG.SeitzReduction.E6Pilot
variable {K : Type} [Field K] [CharP K 2]

public theorem exactNormalAutGL_pinnedX {a : Fin Tag.E6.rank → Kˣ} {σ : K ≃+* K}
    {ε : Fin (exactE .E6)} {γ : Fin Tag.E6.rank → ℤ} (hγ : IsRoot .E6 γ) (c : K) :
    exactNormalAutGL .E6 K a σ ε (pinnedX .E6 K γ c) =
      pinnedX .E6 K (permLattice (exactPerm .E6 ε) γ)
        (((rootChar a (permLattice (exactPerm .E6 ε) γ) : K)) * σ c) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hσ : Units.map (entrywiseHom σ.toRingHom) (pinnedX .E6 K γ c) =
      pinnedX .E6 K γ (σ c) :=
    CFSG.RankThree.PartOne.KE.units_map_entrywiseHom_pinnedX σ.toRingHom γ c
  have hperm : permLattice (exactPerm .E6 (ε : ℕ)) γ =
      permLattice (TwistTag.E6.perm ^ (ε : ℕ)) γ := rfl
  rw [exactNormalAutGL_apply, hσ]
  rcases (show (ε : ℕ) = 0 ∨ (ε : ℕ) = 1 by
    have := ε.isLt
    change (ε : ℕ) < 2 at this
    omega) with h | h
  · have h1 : permLattice (exactPerm .E6 0) γ = γ := rfl
    rw [h, exactQ_zero, h1]
    simp only [mul_one, inv_one]
    exact rootDiagUnit_conj_pinnedX a hγ (σ c)
  · rw [show exactQ .E6 K (ε : ℕ) = exactQ .E6 K 1 by rw [h], hperm, h, pow_one]
    rw [show rootDiagUnit .E6 a * exactQ .E6 K 1 * pinnedX .E6 K γ (σ c) * (exactQ .E6 K 1)⁻¹ *
        (rootDiagUnit .E6 a)⁻¹ = rootDiagUnit .E6 a *
        (exactQ .E6 K 1 * pinnedX .E6 K γ (σ c) * (exactQ .E6 K 1)⁻¹) *
        (rootDiagUnit .E6 a)⁻¹ from by group,
      exactQ_one_conj_pinnedX h2 hγ (σ c)]
    exact rootDiagUnit_conj_pinnedX a (IsRoot.permLattice (TwistTag.cartan_perm TwistTag.E6) hγ)
      (σ c)

end CFSG.StandardType.KGE6
