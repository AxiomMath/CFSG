module

public import CFSG.Quasithin.Background.A4Defs
public import CFSG.Quasithin.Background.A1cTransfer
import CFSG.Mathlib.GroupTheory.Index

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique
open scoped commutatorElement

namespace S153E59

section CommCentral

variable {G : Type*} [Group G]

end CommCentral

section Product

variable {G : Type*} [Group G]

theorem isPGroup_sup_of_normalizes [Finite G] {p : ℕ} [Fact p.Prime] {T D : Subgroup G}
    (hT : T ≤ Subgroup.normalizer (D : Set G)) (hTp : IsPGroup p T) (hDp : IsPGroup p D) :
    IsPGroup p ↥(T ⊔ D) := by
  obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := p)).mp hTp
  obtain ⟨b, hb⟩ := (IsPGroup.iff_card (p := p)).mp hDp
  have h := EvenSmallLie.UnitarySix.YamadaEnd.card_sup_mul_card_inf hT
  have hdvd : Nat.card ↥(T ⊔ D) ∣ p ^ (a + b) := by
    refine Dvd.intro (Nat.card ↥(T ⊓ D)) ?_
    rw [h, ha, hb, pow_add]
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
  exact (IsPGroup.iff_card (p := p)).mpr ⟨k, hk⟩

end Product

section Conj

variable {G : Type*} [Group G]

end Conj

end S153E59

end CFSG.Quasithin
