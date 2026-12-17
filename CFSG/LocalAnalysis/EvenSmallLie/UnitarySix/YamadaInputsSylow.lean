module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.Positivity.Finset
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas

public section

namespace CFSG.EvenSmallLie.UnitarySix.YamadaInputs

open Subgroup CFSG.ABGLocalTools

variable {G H : Type*} [Group G] [Group H] {p : ℕ}

theorem isSylowOf_map [Finite G] [Finite H] [Fact p.Prime] (f : G →* H) {P S : Subgroup G}
    (h : IsSylowOf p P S) : IsSylowOf p (P.map f) (S.map f) := by
  obtain ⟨Q, rfl⟩ := h
  set f' : S →* S.map f := (f.comp S.subtype).codRestrict (S.map f) fun s => ⟨s, s.2, rfl⟩
  have hf' : Function.Surjective f' := by
    rintro ⟨_, s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  refine ⟨Q.mapSurjective hf', ?_⟩
  rw [Sylow.coe_mapSurjective, Subgroup.map_map, Subgroup.map_map]
  rfl

theorem exists_isSylowOf_ge [Finite G] [Fact p.Prime] {Q R : Subgroup G} (hQ : IsPGroup p Q)
    (hQR : Q ≤ R) : ∃ T : Subgroup G, IsSylowOf p T R ∧ Q ≤ T := by
  have hQ' : IsPGroup p (Q.subgroupOf R) := hQ.comap_subtype
  obtain ⟨T', hT'⟩ := hQ'.exists_le_sylow
  refine ⟨(T' : Subgroup R).map R.subtype, ⟨T', rfl⟩, fun q hq => ?_⟩
  exact ⟨⟨q, hQR hq⟩, hT' (show (⟨q, hQR hq⟩ : R) ∈ Q.subgroupOf R from hq), rfl⟩

end CFSG.EvenSmallLie.UnitarySix.YamadaInputs

end

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section12
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem ne_bot_inf_of_isSylowOf_of_three_dvd {O P S : Subgroup G}
    (hSyl : CFSG.ABGLocalTools.IsSylowOf 3 S P) (hOP : O ≤ P)
    (hPN : P ≤ Subgroup.normalizer (O : Set G)) (hdvd : 3 ∣ Nat.card O) :
    S ⊓ O ≠ ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hSylO : CFSG.ABGLocalTools.IsSylowOf 3 (S ⊓ O) O :=
    hSyl.inf_of_le_normalizer hOP hPN
  have hk : 0 < (Nat.card O).factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three Nat.card_pos.ne' hdvd
  intro hbot
  have h1 : 3 ^ (Nat.card O).factorization 3 = 1 := by
    rw [← hSylO.card_eq, hbot, Subgroup.card_bot]
  have h2 : 3 ≤ 3 ^ (Nat.card O).factorization 3 :=
    Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hk) 3
  omega

end CFSG.LocalAnalysis.AGL81TheoremCD.Section12
