module

public import CFSG.LocalAnalysis.QuasithinUnique.K1.EvenClassicalStrong

public section

namespace CFSG.Quasithin.ModH

open CFSG.Open CFSG.QuasithinUnique

theorem eq_bot_of_normal_odd {G : Type*} [Group G] (hO : CFSG.oddCore G = ⊥)
    (N : Subgroup G) (hN : N.Normal) (hodd : Odd (Nat.card N)) : N = ⊥ :=
  le_bot_iff.1 (hO ▸ le_sSup ⟨hN, hodd⟩)

theorem exists_sylow_center_of_equiv {G H : Type} [Group G] [Group H] (φ : G ≃* H)
    {Q : Subgroup G} {zG : G} (hQ : IsSylowTwoOf Q ⊤)
    (hz : ∀ c ∈ Q, (∀ q ∈ Q, c * q = q * c) → c = 1 ∨ c = zG) :
    ∃ (T : Subgroup H) (z : H), IsSylowTwoOf T ⊤ ∧ IsPGroup 2 T ∧
      ∀ c ∈ T, (∀ t ∈ T, c * t = t * c) → c = 1 ∨ c = z := by
  have hT := AGLEmbeddingD2.Tits.MsideParabolicEscape.ChevGen.isSylowTwoOf_top_map_equiv φ hQ
  refine ⟨Q.map φ.toMonoidHom, φ zG, hT, (K1.isSylowTwoOf_top_iff.1 hT).1, ?_⟩
  rintro _ ⟨q, hq, rfl⟩ hc
  have hqc : ∀ q' ∈ Q, q * q' = q' * q := fun q' hq' =>
    φ.injective (by simpa using hc (φ q') ⟨q', hq', rfl⟩)
  rcases hz q hq hqc with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

end CFSG.Quasithin.ModH
