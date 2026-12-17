module

public import Mathlib.GroupTheory.Sylow
import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.Case2Cyclic

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
open CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

public theorem burnside_normalizer_le_centralizer {Y : Type*} [Group Y] [Finite Y] {p : ℕ}
    (hp : p.Prime) (Q : Sylow p Y) (hQc : IsCyclic (Q : Subgroup Y)) {x : Y}
    (hxQ : x ∈ (Q : Subgroup Y)) (hxo : orderOf x = p) (hxc : ∀ y : Y, y * x = x * y) :
    Subgroup.normalizer ((Q : Subgroup Y) : Set Y) ≤ Subgroup.centralizer
      ((Q : Subgroup Y) : Set Y) := by
  have := hQc
  have : Fact p.Prime := ⟨hp⟩
  intro g hg
  set Qs : Subgroup Y := (Q : Subgroup Y) with hQs
  set φ : Subgroup.normalizer (Qs : Set Y) →* MulAut Qs := Qs.normalizerMonoidHom with hφ
  set s : ℕ := φ.ker.index with hs
  have hQN : Qs ≤ Subgroup.normalizer (Qs : Set Y) := Subgroup.le_normalizer
  have hle : Qs.subgroupOf (Subgroup.normalizer (Qs : Set Y)) ≤ φ.ker := by
    intro n hn
    rw [hφ, Subgroup.normalizerMonoidHom_ker]
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact Subgroup.le_centralizer Qs hn
  have hcop : Nat.Coprime p s := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    apply Q.not_dvd_index
    refine hdvd.trans ?_
    refine (Subgroup.index_dvd_of_le hle).trans ?_
    exact Subgroup.relIndex_dvd_index_of_le hQN
  have hgD : ∀ d ∈ Qs, g * d * g⁻¹ ∈ Qs := fun d hd => ((Subgroup.mem_normalizer_iff.mp hg) d).mp hd
  have hgx : g * x * g⁻¹ = x := by rw [hxc g, mul_assoc, mul_inv_cancel, mul_one]
  have hDp : ∀ d ∈ Qs, ∃ k : ℕ, d ^ (p ^ k) = 1 := by
    intro d hd
    obtain ⟨k, hk⟩ := Q.isPGroup ⟨d, hd⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hgs : ∀ d ∈ Qs, (g ^ s) * d * (g ^ s)⁻¹ = d := by
    intro d hd
    have h1 : (⟨g, hg⟩ : Subgroup.normalizer (Qs : Set Y)) ^ s ∈ φ.ker := Subgroup.pow_index_mem _ _
    rw [hφ, Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf,
      Subgroup.mem_centralizer_iff] at h1
    have h2 := h1 d hd
    simp only [Subgroup.coe_pow] at h2
    rw [mul_inv_eq_iff_eq_mul]
    exact h2.symm
  have key := cyclic_coprime_aut_trivial hp (D := Qs) hDp hxQ hxo hgD hgx hcop hgs
  rw [Subgroup.mem_centralizer_iff]
  intro d hd
  have := key d hd
  rw [mul_inv_eq_iff_eq_mul] at this
  exact this.symm

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
