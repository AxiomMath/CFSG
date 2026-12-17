module

public import CFSG.LocalAnalysis.StandardType.GGTypeABstarFarProofGlueCtx
import CFSG.LocalAnalysis.StandardType.GGTypeAFarConfig
import CFSG.LocalAnalysis.StandardType.GGTypeAFarEnd

namespace CFSG.StandardType

public theorem ggGlue_dvd_card_J {G : Type} [Group G] [Finite G] {p : ℕ}
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {n f : ℕ} {y : G} {K : Subgroup G}
    (h : GGTypeANbrCfg p B Bs x L D J n f y K)
    {φ₁ φ₂ : Matrix.SpecialLinearGroup (Fin (n + 1)) (GaloisField 2 f) →* G}
    (hC : GGFarCtx p Bs φ₁ φ₂ x y)
    (hJ : (φ₁.comp (slLowerBlockHom n (GaloisField 2 f))).range = J) :
    p ∣ Nat.card J := by
  have hp : p.Prime := hC.prime
  have : Fact p.Prime := ⟨hp⟩
  have hn : 3 ≤ n := hC.three_le
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN3 : 3 ≤ N + 1 := hC.three_le
  have hFp : p ∣ Nat.card (GaloisField 2 f)ˣ := h.dvd_natCard_units
  obtain ⟨g, hg, hg1, hgp⟩ :=
    exists_orderP_mem_lowerLower (F := GaloisField 2 f) (X := G) (p := p) hFp (m := N)
      (by omega) hC.lifts.ker₁
  have hgJ : g ∈ J := by
    obtain ⟨s, hs⟩ := hg
    rw [← hs, ← hJ]
    exact ⟨slLowerBlockHom N (GaloisField 2 f) s, rfl⟩
  have h1 : orderOf (⟨g, hgJ⟩ : J) = p := by
    rw [Subgroup.orderOf_mk]
    exact orderOf_eq_prime hgp hg1
  rw [← h1]
  exact orderOf_dvd_natCard _

end CFSG.StandardType
