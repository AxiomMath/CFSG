module

public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.LocalAnalysis.SectionRank.CentralLift

public section

namespace CFSG.RankThree.PartTwo.Sec19.Census194.RonanC194

open CFSG.Open CFSG.Assembly.LowTwoRank Matrix CFSG.SectionRank

theorem four_le_pRank_statedProj {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    [Finite K] {H : Subgroup (GL ι K)} {p : ℕ} [hp : Fact p.Prime] {x y z w : GL ι K}
    (hxH : x ∈ H) (hyH : y ∈ H) (hzH : z ∈ H) (hwH : w ∈ H)
    (hx : x ^ p = 1) (hy : y ^ p = 1) (hz : z ^ p = 1) (hw : w ^ p = 1)
    (hxy : Commute x y) (hxz : Commute x z) (hxw : Commute x w) (hyz : Commute y z)
    (hyw : Commute y w) (hzw : Commute z w)
    (hx1 : x ∉ StatedScalars ι K)
    (hy1 : ∀ n : ℕ, ∀ c ∈ StatedScalars ι K, x ^ n * c ≠ y)
    (hz1 : ∀ n m : ℕ, ∀ c ∈ StatedScalars ι K, x ^ n * y ^ m * c ≠ z)
    (hw1 : ∀ n m k : ℕ, ∀ c ∈ StatedScalars ι K, x ^ n * y ^ m * z ^ k * c ≠ w) :
    4 ≤ CFSG.Open.pRank p (⊤ : Subgroup (StatedProj H)) := by
  let N := (StatedScalars ι K).subgroupOf H
  let π : H →* StatedProj H := QuotientGroup.mk' N
  have hpow : ∀ (a : GL ι K) (ha : a ∈ H), a ^ p = 1 → π ⟨a, ha⟩ ^ p = 1 := fun a ha h => by
    rw [← map_pow]
    have : (⟨a, ha⟩ : H) ^ p = 1 := Subtype.ext (by rw [SubgroupClass.coe_pow]; exact h)
    rw [this, map_one]
  have hcomm : ∀ (a b : GL ι K) (ha : a ∈ H) (hb : b ∈ H), Commute a b →
      Commute (π ⟨a, ha⟩) (π ⟨b, hb⟩) := fun a b ha hb h =>
    Commute.map (show Commute (⟨a, ha⟩ : H) ⟨b, hb⟩ from Subtype.ext h.eq) π
  have hmem : ∀ u v : H, π u = π v → ((u : GL ι K)⁻¹ * v) ∈ StatedScalars ι K := fun u v h => by
    change QuotientGroup.mk' N u = QuotientGroup.mk' N v at h
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Subgroup.mem_subgroupOf] at h
    simpa using h
  refine LocalAnalysis.RankThreeTheoremC.SmallRankE3.FongNoncyc.four_le_pRank_of_gens (hpow x hxH hx) (hpow y hyH hy) (hpow z hzH hz)
    (hpow w hwH hw) (hcomm _ _ _ _ hxy) (hcomm _ _ _ _ hxz) (hcomm _ _ _ _ hxw)
    (hcomm _ _ _ _ hyz) (hcomm _ _ _ _ hyw) (hcomm _ _ _ _ hzw) (fun h => hx1 ?_)
    (fun n h => ?_) (fun n m h => ?_) (fun n m k h => ?_)
  · have := hmem _ _ (h.trans (map_one π).symm)
    simpa using this
  · rw [← map_pow] at h
    have := hmem _ _ h
    simp only [SubgroupClass.coe_pow] at this
    exact hy1 n _ this (mul_inv_cancel_left _ _)
  · rw [← map_pow, ← map_pow, ← map_mul] at h
    have := hmem _ _ h
    simp only [Subgroup.coe_mul, SubgroupClass.coe_pow] at this
    exact hz1 n m _ this (mul_inv_cancel_left _ _)
  · rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul] at h
    have := hmem _ _ h
    simp only [Subgroup.coe_mul, SubgroupClass.coe_pow] at this
    exact hw1 n m k _ this (mul_inv_cancel_left _ _)

end CFSG.RankThree.PartTwo.Sec19.Census194.RonanC194
