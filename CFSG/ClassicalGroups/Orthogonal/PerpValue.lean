module

public import CFSG.ClassicalGroups.Orthogonal.InvariantPairing

public section

namespace CFSG.ClassicalGroups.Orthogonal

open QuadraticMap

theorem exists_perp_map_eq {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    [Finite K] [CharP K 2] {Q' : QuadraticForm K (ι → K)}
    (hQ : (QuadraticMap.polarBilin Q').Nondegenerate) (h3 : 3 ≤ Module.finrank K (ι → K))
    {u : ι → K} (hu0 : u ≠ 0) (κ : K) :
    ∃ v : ι → K, QuadraticMap.polar Q' u v = 0 ∧ Q' v = κ := by
  obtain ⟨w, hw, hQw⟩ := exists_perp_vector_map_ne_zero hQ h3 hu0
  obtain ⟨c, hc⟩ : ∃ c : K, c ^ 2 = κ / Q' w := by
    refine ⟨(frobeniusEquiv K 2).symm (κ / Q' w), ?_⟩
    have h := (frobeniusEquiv K 2).apply_symm_apply (κ / Q' w)
    rwa [frobeniusEquiv_def] at h
  refine ⟨c • w, by rw [polar_smul_right, hw, smul_zero], ?_⟩
  rw [QuadraticMap.map_smul, smul_eq_mul, ← _root_.sq, hc, div_mul_cancel₀ κ hQw]

end CFSG.ClassicalGroups.Orthogonal

end
