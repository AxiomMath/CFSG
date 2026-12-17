module

public import CFSG.Quasithin.Background.A4Four
public import CFSG.Quasithin.Background.F1Models
public import CFSG.Quasithin.EmptyFaithful.S153Setup

namespace CFSG.Quasithin.S153D
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {Mc : Subgroup G} {M : Subgroup G}

public theorem pRank_OTwoQuot_le (h : Hyp153 G T Mc M) :
    CFSG.Open.pRank 3 (⊤ : Subgroup (OTwoQuot M)) ≤ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set N : Subgroup ↥M := CFSG.Open.pCore 2 ↥M with hN
  have hnd : ¬ 3 ∣ Nat.card N := by
    intro hd
    obtain ⟨k, hk⟩ := (CFSG.LieType.BorelTits.pCore_isPGroup (G := ↥M) 2).exists_card_eq
    rw [hk] at hd
    exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow hd)) (by norm_num)
  have h1 := CFSG.SectionRank.pRank_quotient_eq (p := 3) N hnd
  have h2 := pRank_top_subtype (p := 3) M
  have h3 := pRank_le_two_of_isTwoLocal h.qtfe.qtke h.inM.1.1 Nat.prime_three (by norm_num)
  calc CFSG.Open.pRank 3 (⊤ : Subgroup (OTwoQuot M)) = CFSG.Open.pRank 3 (⊤ : Subgroup ↥M) := h1
    _ = CFSG.Open.pRank 3 M := h2
    _ ≤ 2 := h3

end CFSG.Quasithin.S153D
