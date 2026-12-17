module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10Notation
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem sec11_hatCent_conj {t z : G} (ht2 : t * t = 1) (hz2 : z * z = 1) (htz : t * z = z * t)
    (ht1 : t ≠ 1) (hne : t ≠ z) {p : G} (hp : p ∈ hatCent t z) :
    p * t * p⁻¹ = t ∨ p * t * p⁻¹ = t * z := by
  obtain ⟨hpc, hpn⟩ := Subgroup.mem_inf.mp hp
  have hpz : p * z * p⁻¹ = z := by
    rw [Subgroup.mem_centralizer_singleton_iff.mp hpc, mul_assoc, mul_inv_cancel, mul_one]
  have hmem : p * t * p⁻¹ ∈ zpowers t ⊔ zpowers z :=
    ((Subgroup.mem_normalizer_iff.mp hpn) t).mp (Subgroup.mem_sup_left (Subgroup.mem_zpowers t))
  obtain ⟨a, ha, b, hb, hab⟩ :=
    LocalAnalysis.RankThreeTheoremC.u3l42_decomp (zpowers_commute htz) hmem
  rcases CFSG.eq_one_or_eq_of_mem_zpowers_of_mul_self ht2 ha with ha' | ha' <;>
    rcases CFSG.eq_one_or_eq_of_mem_zpowers_of_mul_self hz2 hb with hb' | hb' <;> rw [ha', hb'] at hab
  · exact absurd (conj_eq_one_iff.mp (by rw [hab, one_mul])) ht1
  · refine absurd ?_ hne
    exact mul_left_cancel (mul_right_cancel (by rw [hab, one_mul, hpz]))
  · left
    rw [hab, mul_one]
  · right
    exact hab

end CFSG.OddStandard.SmallF3.Omega
