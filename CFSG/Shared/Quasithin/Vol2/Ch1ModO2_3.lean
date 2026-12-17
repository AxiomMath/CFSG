module

public import CFSG.Quasithin.Vol2.Ch1ModO2
import CFSG.Quasithin.Background.E1Defs

namespace CFSG.Quasithin.Vol2.Ch11.SecS
variable {G : Type} [Group G] [Finite G]

public theorem exists_card_eq_mul {J A : Subgroup G} (hAJ : A ≤ J) :
    ∃ t : ℕ, Nat.card ↥A = Nat.card ↥(modO2Image J A) * 2 ^ t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set φ := (QuotientGroup.mk' (CFSG.pCore 2 ↥J)).comp (A.subgroupOf J).subtype with hφ
  have h1 : modO2Image J A = φ.range := by
    unfold modO2Image
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hp : IsPGroup 2 ↥φ.ker := by
    intro k
    have hk : ((k : ↥(A.subgroupOf J)) : ↥J) ∈ CFSG.pCore 2 ↥J := by
      have h2 : QuotientGroup.mk' (CFSG.pCore 2 ↥J) ((k : ↥(A.subgroupOf J)) : ↥J) = 1 := k.2
      rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h2
    obtain ⟨n, hn⟩ := (CFSG.pCore_isPGroup (p := 2) (G := ↥J)) ⟨_, hk⟩
    exact ⟨n, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hn))⟩
  obtain ⟨t, ht⟩ := IsPGroup.iff_card.mp hp
  refine ⟨t, ?_⟩
  rw [h1, ← ht, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAJ).toEquiv).symm

end CFSG.Quasithin.Vol2.Ch11.SecS
