module

import Certificates.Kernel.CertF8.Glue9640
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanChevOuterD48SylowGroup

public section

open CFSG.Open

namespace CFSG.AGLEmbedding.ChevOuterD48

theorem sylowGroup_le_range {L : Type*} [Group L] (ψ : L →* GL (Fin 8) GF512)
    (hmem : ∀ k, k < 24 → letterGL k ∈ ψ.range) : sylowGroup ≤ ψ.range := by
  have hw : ∀ w : List ℕ, (∀ l ∈ w, l < 24) → wordGL w ∈ ψ.range := fun w hw =>
    Subgroup.list_prod_mem _ fun x hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      exact hmem l (hw l hl)
  rw [sylowGroup, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact hw _ sylowWordA_lt
  · exact Subgroup.pow_mem _ (hw _ sylowWordT_lt) _

theorem rank_le_nine_of_letters {L : Type*} [Group L] [Finite L]
    (ψ : L →* GL (Fin 8) GF512) (hψ : Function.Injective ψ)
    (hmem : ∀ k, k < 24 → letterGL k ∈ ψ.range)
    (hcard : (Nat.card L).factorization 3 = 6) :
    ∀ E : Subgroup L, IsElemAbelian 3 E → Nat.card E ≤ 3 ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hP, hrank⟩ := Certificates.Kernel.CertF8.C9640.facts9640
  have hle := sylowGroup_le_range ψ hmem
  have hmap : (sylowGroup.comap ψ).map ψ = sylowGroup := Subgroup.map_comap_eq_self hle
  refine fun E hE => rank_le_of_sylow_card (sylowGroup.comap ψ) ?_ ?_ E hE
  · have h1 : Nat.card (sylowGroup.comap ψ) = Nat.card sylowGroup := by
      have := Subgroup.card_map_of_injective (K := sylowGroup.comap ψ) hψ
      rw [hmap] at this
      exact this.symm
    rw [h1, hP, hcard]
  · intro E' hE' hEA
    have hmap' : E'.map ψ ≤ sylowGroup := by
      rw [← hmap]
      exact Subgroup.map_mono hE'
    have := hrank (E'.map ψ) hmap'
      (isElemAbelian_of_equiv_le hEA le_rfl (Subgroup.equivMapOfInjective E' ψ hψ).symm)
    rwa [Subgroup.card_map_of_injective hψ] at this

end CFSG.AGLEmbedding.ChevOuterD48
