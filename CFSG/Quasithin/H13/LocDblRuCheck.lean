module

import all CFSG.Blueprint.NativeSporadic
import Certificates.Kernel.Ru7032.Cover
public import CFSG.Quasithin.H13.LocDblRuCoverInputs

set_option maxRecDepth 100000

public section

namespace CFSG.Quasithin.H13.LocDbl.RuCert

open CFSG.QuasithinUnique CFSG.QuasithinUnique.K1.SporadicPerm CFSG.Sporadic.SmallF2
open CFSG.Quasithin.H13.LocDbl.RuCov
open CFSG.Sporadic.Ru.Native (ruData)

section Cert

theorem ru_over_dvd : ∀ Y : Subgroup (J ruData), ruS ≤ Y → Y ≠ ⊤ →
    ∃ N ∈ [245760, 344064], Nat.card Y ∣ N := by
  intro Y hY hne
  rcases KD.Ru7032.over_le Y hY hne with h | h
  · exact ⟨245760, by simp, KD.Ru7032.card_VA ▸ Subgroup.card_dvd_of_le h⟩
  · exact ⟨344064, by simp, KD.Ru7032.card_VB ▸ Subgroup.card_dvd_of_le h⟩

end Cert

theorem ru_sq : ∀ N ∈ [245760, 344064],
    N ≠ 0 ∧ (N.primeFactors.filter fun r => r ^ 2 ∣ N).card ≤ 2 := by
  intro N hN
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hN
  rcases hN with h | h <;> rw [h] <;> refine ⟨by norm_num, ?_⟩ <;> simp [Nat.primeFactors] <;>
    decide

theorem ru_S_index :
    ruS.index = 8906625 := by
  have h1 := ruS.card_mul_index
  rw [KD.Ru7032.card_S, ru_card] at h1
  omega

theorem ru_S_sylow :
    IsSylowTwoOf ruS ⊤ := by
  refine ⟨le_top, IsPGroup.of_card KD.Ru7032.card_S, ?_⟩
  have h : (ruS.subgroupOf ⊤).index = ruS.index := Subgroup.relIndex_top_right ruS
  rw [h, ru_S_index]
  decide

end CFSG.Quasithin.H13.LocDbl.RuCert

end
