module

public import CFSG.RankThree.PartTwo.Sec21.FF79Vocab

public section

namespace CFSG.RankThree.PartTwo.Sec21.FF79.L13b

open CFSG CFSG.RankThree.PartTwo.Sec21

variable {G : Type} [Group G] [Finite G]

theorem isSylowOf_inf_normal {H B N : Subgroup G} (hB : IsSylowOf 3 B H) (hNH : N ≤ H)
    (hnorm : ∀ g ∈ H, ∀ n ∈ N, g * n * g⁻¹ ∈ N) : IsSylowOf 3 (B ⊓ N) N := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨Q, hQ⟩ := exists_sylowOf (G := G) N
  obtain ⟨k, hkH, hk⟩ := exists_conj_le_sylowOf hB (hQ.1.trans hNH) hQ.2.1
  let Q' : Subgroup G := Q.map (MulAut.conj k).toMonoidHom
  have hQ'le : Q' ≤ B ⊓ N := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hk x hx, hnorm k hkH x (hQ.1 hx)⟩
  have hQ'card : Nat.card Q' = 3 ^ (Nat.card N).factorization 3 := by
    rw [Subgroup.card_map_of_injective (MulAut.conj k).injective]
    exact TLn.sylowOf_card hQ
  have hQ'syl : IsSylowOf 3 Q' N := L14.isSylowOf_of_card (hQ'le.trans inf_le_right) hQ'card
  refine ⟨inf_le_right, hB.2.1.to_le inf_le_left, ?_⟩
  have h1 := Subgroup.relIndex_mul_relIndex Q' (B ⊓ N) N hQ'le inf_le_right
  have h2 : Nat.Coprime 3 (Q'.relIndex N) := hQ'syl.2.2
  rw [← h1] at h2
  exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) h2

end CFSG.RankThree.PartTwo.Sec21.FF79.L13b
