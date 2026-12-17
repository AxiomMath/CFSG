module

public import CFSG.RankThree.Native.Fi22FiveDefs
import CFSG.HardMathSupport.Solomon.Coordinator.B3SporFiveKit
import CFSG.RankThree.Native.Fi22FiveCentralizers

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Monster.B.Fischer
open CFSG.RankThree.Native
set_option linter.unusedSectionVars false

public theorem exists_conj_into_Q
    {R : Subgroup (Equiv.Perm (Fin 3510))} (hRP : R ≤ fi22P) (hR : Nat.card R = 25) :
    ∃ g ∈ fi22P, ∀ q ∈ fi22FiveQ, g * q * g⁻¹ ∈ R := by
  obtain ⟨⟨hQP, -, -, hQsyl⟩, -⟩ := R3E_Fi22_full_five_centralizers_common_outer_involution
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hQ : Nat.card fi22FiveQ = 5 ^ (Nat.card fi22P).factorization 5 :=
    card_eq_of_sylow_subgroupOf hQP hQsyl
  have hR' : Nat.card R = 5 ^ (Nat.card fi22P).factorization 5 := by
    rw [hR, factorization_card_fi22P_five]; norm_num
  let SQ : Sylow 5 fi22P := Sylow.ofCard (fi22FiveQ.subgroupOf fi22P)
    (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQP).toEquiv, hQ])
  let SR : Sylow 5 fi22P := Sylow.ofCard (R.subgroupOf fi22P)
    (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRP).toEquiv, hR'])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq fi22P SQ SR
  refine ⟨(g : Equiv.Perm (Fin 3510)), g.2, fun q hq => ?_⟩
  have hqS : (⟨q, hQP hq⟩ : fi22P) ∈ (SQ : Subgroup fi22P) := by
    rw [Sylow.coe_ofCard]
    exact hq
  have h1 : (g * (⟨q, hQP hq⟩ : fi22P) * g⁻¹ : fi22P) ∈ ((g • SQ : Sylow 5 fi22P) : Subgroup fi22P) := by
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
      MulAut.smul_def, MulAut.conj_apply, inv_inv]
    have e : g⁻¹ * (g * (⟨q, hQP hq⟩ : fi22P) * g⁻¹) * g = ⟨q, hQP hq⟩ := by group
    rw [e]
    exact hqS
  rw [hg, Sylow.coe_ofCard] at h1
  simpa using Subgroup.mem_subgroupOf.1 h1

end CFSG.HardMathSupport.Solomon.Coordinator
