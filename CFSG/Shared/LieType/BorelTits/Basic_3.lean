module

public import CFSG.Open.LocalVocabulary
import CFSG.LieType.BorelTits.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG.Quasithin
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem centralizer_le_pCore_of_kernel {L Q U : Subgroup G}
    (hQL : Q ≤ Subgroup.normalizer (L : Set G)) (hLQU : L ⊔ Q ≤ Subgroup.normalizer (U : Set G))
    (hker : IsPGroup 2 ↥(L ⊓ Subgroup.centralizer (U : Set G))) (hQ : IsPGroup 2 ↥Q) :
    (L ⊔ Q) ⊓ Subgroup.centralizer (U : Set G) ≤ pCoreOf 2 (L ⊔ Q) := by
  have hXN : L ⊔ Q ≤ Subgroup.normalizer (((L ⊔ Q) ⊓ Subgroup.centralizer (U : Set G) : Subgroup G) :
      Set G) := fun x hx =>
    Subgroup.inf_normalizer_le_normalizer_inf ⟨Subgroup.le_normalizer hx,
      normalizer_le_centralizer_normalizer U (hLQU hx)⟩
  have hX2 : IsPGroup 2 ↥((L ⊔ Q) ⊓ Subgroup.centralizer (U : Set G)) := by
    rintro ⟨x, hxLQ, hxC⟩
    have hxLQ' : x ∈ ((L ⊔ Q : Subgroup G) : Set G) := hxLQ
    rw [Subgroup.coe_mul_of_right_le_normalizer_left L Q hQL] at hxLQ'
    obtain ⟨l, hl, q, hq, hlq⟩ := hxLQ'
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hQ
    obtain ⟨l', hl', hpow⟩ := mul_pow_mem_of_normalizing hQL hl hq (Nat.card ↥Q)
    have hq1 : q ^ Nat.card ↥Q = 1 := by
      have : (⟨q, hq⟩ : ↥Q) ^ Nat.card ↥Q = 1 := pow_card_eq_one'
      exact congrArg Subtype.val this
    have hlq' : l * q = x := hlq
    rw [hq1, mul_one, hlq'] at hpow
    have hmem : x ^ Nat.card ↥Q ∈ L ⊓ Subgroup.centralizer (U : Set G) :=
      ⟨by rw [hpow]; exact hl', Subgroup.pow_mem _ hxC _⟩
    obtain ⟨k, hk⟩ := hker ⟨_, hmem⟩
    have h1 : (x ^ Nat.card ↥Q) ^ 2 ^ k = 1 := by
      have := congrArg Subtype.val hk
      simpa using this
    refine ⟨a + k, Subtype.ext ?_⟩
    have h2 : x ^ 2 ^ (a + k) = 1 := by
      rw [← h1, ← pow_mul, ha, pow_add]
    simpa using h2
  exact CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 inf_le_left hXN hX2

end CFSG.Quasithin
