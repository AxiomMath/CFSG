module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Sporadic.J4.Group
import CFSG.Sporadic.Schreier.J4SThree

namespace CFSG.Quasithin.H13.KGT3J4
open CFSG.Sporadic.J4
open CFSG.ComponentClassification.OuterAutomorphisms

open CFSG.Sporadic.J4Schreier in
open CFSG.LocalAnalysis.ComponentInitial in
public theorem _root_.CFSG.RankThree.PartTwo.Sec21.Hering214.not_dvd_three_card_outer_J :
    ¬ 3 ∣ Nat.card (Outer J) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hCp : ¬ 3 ∣ Nat.card (pointwiseFixingAut H) := by
    intro h
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp
      CTU_J4_pointwise_local_binary_subgroup_automorphism_kernel_is_two_group.2
    rw [hk] at h
    exact absurd (Nat.prime_three.dvd_of_dvd_pow h) (by norm_num)
  exact not_dvd_card_outer_of_sylow_bound (by norm_num : 3 ≠ 2) S0Sylow N H
    (by rw [S0Sylow_coe]; exact N_le_S0) (by rw [S0Sylow_coe]; exact S0_le_H) isPGroup_N
    normalizer_N QT_unique_J4_local_normal_module_irreducible.2.2.2.2.2.2.2.2.2.le hCp
    (R3E_J4_Sylow_two_automorphism_group_is_two_group S0Sylow).2

end CFSG.Quasithin.H13.KGT3J4
