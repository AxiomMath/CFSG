module

public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.Case2Basic
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83Generic5Quot

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
open CFSG.RankThreeCoreUniqueness.Helpers
open CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3
variable {p : ℕ}

public theorem centSeries_quot {G : Type} [Group G] [Finite G] (hp : p.Prime) {M P N : Subgroup G}
    {x : G} (hxM : x ∈ M) (hx : orderOf x = p)
    (hser : CentSeries p (M ⊓ Subgroup.centralizer ({x} : Set G)) P N) :
    ∃ N' : Subgroup (↥M ⧸ primeComplementCore (G := ↥M) p),
      CentSeries p (Subgroup.centralizer
          ({QuotientGroup.mk' (primeComplementCore (G := ↥M) p) ⟨x, hxM⟩} :
            Set (↥M ⧸ primeComplementCore (G := ↥M) p)))
        ((P.subgroupOf M).map (QuotientGroup.mk' (primeComplementCore (G := ↥M) p))) N' := by
  have hao : orderOf (⟨x, hxM⟩ : ↥M) = p := by rw [Subgroup.orderOf_mk]; exact hx
  have hPM : P ≤ M := fun y hy => (hser.P_le hy).1
  have hNM : N ≤ M := fun y hy => (hser.N_le hy).1
  have himg : ∀ c : ↥M, (c : G) ∈ Subgroup.centralizer ({x} : Set G) →
      QuotientGroup.mk' (primeComplementCore (G := ↥M) p) c ∈ Subgroup.centralizer
        ({QuotientGroup.mk' (primeComplementCore (G := ↥M) p) ⟨x, hxM⟩} :
          Set (↥M ⧸ primeComplementCore (G := ↥M) p)) := by
    intro c hc
    rw [Subgroup.mem_centralizer_singleton_iff] at hc ⊢
    have hc' : Commute c (⟨x, hxM⟩ : ↥M) := Subtype.ext hc.eq
    exact hc'.map (QuotientGroup.mk' (primeComplementCore (G := ↥M) p))
  have hlift : ∀ c ∈ Subgroup.centralizer
        ({QuotientGroup.mk' (primeComplementCore (G := ↥M) p) ⟨x, hxM⟩} :
          Set (↥M ⧸ primeComplementCore (G := ↥M) p)),
      ∃ c₀ : ↥M, (c₀ : G) ∈ M ⊓ Subgroup.centralizer ({x} : Set G) ∧
        QuotientGroup.mk' (primeComplementCore (G := ↥M) p) c₀ = c := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := centralizer_mk_le_map hp hao hc
    refine ⟨c₀, ⟨c₀.2, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hc₀)
  refine ⟨((N.subgroupOf M).map (QuotientGroup.mk' (primeComplementCore (G := ↥M) p))), ?_⟩
  exact {
    P_le := by
      rintro _ ⟨c, hc, rfl⟩
      exact himg c (hser.P_le (show (c : G) ∈ P from hc)).2
    N_le := by
      rintro _ ⟨c, hc, rfl⟩
      exact himg c (hser.N_le (show (c : G) ∈ N from hc)).2
    N_norm := by
      intro c hc n hn
      obtain ⟨c₀, hc₀, rfl⟩ := hlift c hc
      obtain ⟨n₀, hn₀, rfl⟩ := hn
      refine ⟨c₀ * n₀ * c₀⁻¹, ?_, by simp⟩
      exact hser.N_norm (c₀ : G) hc₀ (n₀ : G) hn₀
    PN_norm := by
      intro c hc q hq
      obtain ⟨c₀, hc₀, rfl⟩ := hlift c hc
      have hPN : (P.subgroupOf M).map (QuotientGroup.mk' (primeComplementCore (G := ↥M) p)) ⊔
          (N.subgroupOf M).map (QuotientGroup.mk' (primeComplementCore (G := ↥M) p)) =
          ((P ⊔ N).subgroupOf M).map (QuotientGroup.mk' (primeComplementCore (G := ↥M) p)) := by
        rw [← Subgroup.map_sup, ← Subgroup.subgroupOf_sup hPM hNM]
      rw [hPN] at hq ⊢
      obtain ⟨q₀, hq₀, rfl⟩ := hq
      exact ⟨c₀ * q₀ * c₀⁻¹, hser.PN_norm (c₀ : G) hc₀ (q₀ : G) hq₀, by simp⟩
    N_cop := by
      rintro _ ⟨n₀, hn₀, rfl⟩
      have h1 : orderOf (QuotientGroup.mk' (primeComplementCore (G := ↥M) p) n₀) ∣
          orderOf (n₀ : G) := by
        rw [Subgroup.orderOf_coe]
        exact orderOf_map_dvd _ n₀
      exact Nat.Coprime.coprime_dvd_right h1 (hser.N_cop (n₀ : G) hn₀) }

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
