module

public import CFSG.Quasithin.Background.ASVolIRu.BridgeOne
public import CFSG.Quasithin.Background.ASVolIRu.BridgeTwo
public import CFSG.Quasithin.Recognition.RuTypeNorm2
public import CFSG.Quasithin.Recognition.RuTypeJ22c
public import CFSG.Quasithin.Recognition.RuTypeJ22d

public section

namespace CFSG.ASVolI.ChIJK.RuType

open CFSG.Quasithin.RuType

variable {G : Type} [Group G] [Finite G] {L V T : Subgroup G}

theorem isTypeRu (hSt : StUniqueStatement) (h : RuType G L V T) : IsTypeRu G :=
  h.isTypeRu_of_two hSt (h.ruTwo fun _ hl hc => h.centralizer_V_le_S hl hc)

theorem exists_ruData (hSt : StUniqueStatement) (h : RuType G L V T) :
    ∃ R : RuData G, R.L = L ∧ R.T = h.sylowT := by
  have h1 := h.ruOne hSt
  have h2 := h.ruTwo fun _ hl hc => h.centralizer_V_le_S hl hc
  obtain ⟨θ, hθs, hθk, ⟨ψV, hψV⟩, ⟨χ, hχk, hχt, hχs, hχe⟩⟩ := h1.modules
  obtain ⟨σ5, hσs, hσk⟩ := h2.symmetric
  obtain ⟨φ, ψU, hφs, hφk, hψs, hψk, hψe⟩ := h2.natural
  exact ⟨⟨L, h.sylowT, h1, h2, θ, hθs, hθk, ψV, hψV, χ, hχk, hχt, hχs, hχe, σ5, hσs, hσk, φ, hφs,
    hφk, ψU, hψs, hψk, hψe⟩, rfl, rfl⟩

theorem exists_ruDataM (hSt : StUniqueStatement) (h : RuType G L V T) :
    ∃ M : RuDataM G, M.L = L ∧ M.T = h.sylowT := by
  obtain ⟨R, hL, hT⟩ := h.exists_ruData hSt
  exact ⟨R.normalize.normalizeS, hL, hT⟩

end CFSG.ASVolI.ChIJK.RuType

end

namespace CFSG.ASVolI

open CFSG.Quasithin.RuType in
public theorem burnsideJ7_sylow5_cyclic {G : Type} [Group G] [Finite G] (M : RuDataM G)
    {B5 : Subgroup G} (hB5 : ChIJK.IsSylowIn 5 B5 (ruH M.T)) :
    ∃ b : G, b ∈ ruH M.T ∧ orderOf b = 5 ∧ B5 = Subgroup.zpowers b := by
  obtain ⟨hle, hp, hidx⟩ := hB5
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp hp
  have h1 := Subgroup.card_mul_index (B5.subgroupOf (ruH M.T))
  rw [GH74.GLS.TwoThin.card_subgroupOf_eq hle, hk, M.card_H] at h1
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · exfalso
        apply hidx
        rw [pow_zero, one_mul] at h1
        rw [h1]
        norm_num
      · rfl
    · exfalso
      have : 5 ^ 2 ∣ 2 ^ 11 * 120 := by
        rw [← h1]
        exact Dvd.dvd.mul_right (pow_dvd_pow 5 hk2) _
      norm_num at this
  subst hk1
  have hcard : Nat.card B5 = 5 := by rw [hk]; norm_num
  have h5 : 1 < Nat.card B5 := by rw [hcard]; norm_num
  have : Nontrivial B5 := Finite.one_lt_card_iff_nontrivial.mp h5
  obtain ⟨⟨b, hb⟩, hb1⟩ := exists_ne (1 : B5)
  have hb1' : b ≠ 1 := fun h => hb1 (Subtype.ext h)
  have hord : orderOf b = 5 := by
    have hd : orderOf b ∣ 5 := by
      have := Subgroup.orderOf_dvd_natCard B5 hb
      rwa [hcard] at this
    rcases (Nat.dvd_prime (by norm_num)).mp hd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hb1'
    · exact h
  refine ⟨b, hle hb, hord, ?_⟩
  symm
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hb) ?_
  rw [Nat.card_zpowers, hord, hcard]

end CFSG.ASVolI
