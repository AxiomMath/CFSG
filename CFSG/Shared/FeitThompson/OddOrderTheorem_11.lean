module

public import CFSG.Open.RankThreeDefs
import CFSG.FeitThompson.OddOrderTheorem
import CFSG.LieType.BorelTits.Basic
import CFSG.LocalAnalysis.RankThreeUC.TheoremDClauseCCore

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {x : G}

public theorem exists_prime_pCoreOf_ne_bot {D : Subgroup G} (hO : rankThreePrimeCore 2 D ≠ ⊥) :
    ∃ f : ℕ, f.Prime ∧ f ≠ 2 ∧ pCoreOf f D ≠ ⊥ := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hND, hDN, hcop⟩ := CFSG.LocalAnalysis.RankThreeUC.rankThreePrimeCore_spec 2 D
  set N : Subgroup G := rankThreePrimeCore 2 D with hNdef
  have hodd : Odd (Nat.card N) := Nat.coprime_two_left.1 hcop
  have hsolv : Group.IsSolvable ↥N := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
  classical
  have hex : ∃ n, Subgroup.derivedSeries ↥N n = ⊥ := hsolv.solvable
  have hk : Subgroup.derivedSeries ↥N (Nat.find hex) = ⊥ := Nat.find_spec hex
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, Subgroup.derivedSeries_zero] at hk
    refine hO (eq_bot_iff.2 fun x hx => ?_)
    have : (⟨x, hx⟩ : ↥N) ∈ (⊥ : Subgroup ↥N) := hk ▸ Subgroup.mem_top _
    simpa using congrArg Subtype.val (Subgroup.mem_bot.1 this)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero hk0
  let A : Subgroup ↥N := Subgroup.derivedSeries ↥N m
  have hchar : A.Characteristic := Subgroup.derivedSeries_characteristic ↥N m
  have hAne : A ≠ ⊥ := Nat.find_min hex (by omega)
  have hAab : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    intro x hx y hy
    have hc : ⁅x, y⁆ ∈ ⁅A, A⁆ := Subgroup.commutator_mem_commutator hx hy
    have : ⁅A, A⁆ = ⊥ := by
      have := hk
      rw [hm, Subgroup.derivedSeries_succ] at this
      exact this
    rw [this, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
    exact hc
  have hAcard : Nat.card A ≠ 1 := fun h => hAne (Subgroup.card_eq_one.1 h)
  obtain ⟨f, hfp, hfA⟩ := Nat.exists_prime_and_dvd hAcard
  have hf2 : f ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hodd)
      (even_iff_two_dvd.2 (hfA.trans (Subgroup.card_subgroup_dvd_card A)))
  have : Fact f.Prime := ⟨hfp⟩
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' f hfA
  let A' : Subgroup G := A.map N.subtype
  have hA'comm : ∀ x ∈ A', ∀ y ∈ A', x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congrArg Subtype.val (hAab x hx y hy)
  let V : Subgroup G :=
    { carrier := {x | x ∈ A' ∧ x ^ f = 1}
      one_mem' := ⟨one_mem _, one_pow f⟩
      mul_mem' := fun {u v} hu hv => ⟨mul_mem hu.1 hv.1, by
        rw [(show Commute u v from hA'comm u hu.1 v hv.1).mul_pow, hu.2, hv.2, one_mul]⟩
      inv_mem' := fun {u} hu => ⟨inv_mem hu.1, by rw [inv_pow, hu.2, inv_one]⟩ }
  have hVD : V ≤ D := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hx.1
    exact hND y.2
  have hVp : IsPGroup f V := fun x => ⟨1, Subtype.ext (by simpa using x.2.2)⟩
  have hnormA' : ∀ d ∈ D, d ∈ normalizer (A' : Set G) := fun d hd =>
    Holt.General.NoRelevant.normalizer_le_normalizer_map A (hDN hd)
  have hconj : ∀ d ∈ D, ∀ x ∈ V, d * x * d⁻¹ ∈ V := by
    intro d hd x hx
    refine ⟨(Subgroup.mem_normalizer_iff.1 (hnormA' d hd) x).1 hx.1, ?_⟩
    rw [conj_pow, hx.2, mul_one, mul_inv_cancel]
  have hnormV : D ≤ normalizer (V : Set G) := fun d hd => by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨hconj d hd x, fun hx => ?_⟩
    have := hconj d⁻¹ (inv_mem hd) _ hx
    simpa [mul_assoc] using this
  have hVnormal : (V.subgroupOf D).Normal := (normal_subgroupOf_iff_le_normalizer hVD).2 hnormV
  have hle : V ≤ pCoreOf f D := CFSG.LieType.BorelTits.le_pCoreOf f hVD hVnormal hVp
  have hcN : ((c : ↥A) : ↥N) ^ f = 1 := by
    have := pow_orderOf_eq_one c
    rw [hc] at this
    exact congrArg Subtype.val this
  have hcG : (((c : ↥A) : ↥N) : G) ∈ V :=
    ⟨⟨(c : ↥A).1, (c : ↥A).2, rfl⟩, by simpa using congrArg Subtype.val hcN⟩
  have hc1 : (((c : ↥A) : ↥N) : G) ≠ 1 := by
    intro h1
    have hc1' : c = 1 := Subtype.ext (Subtype.ext h1)
    rw [hc1', orderOf_one] at hc
    exact hfp.one_lt.ne hc
  refine ⟨f, hfp, hf2, fun h0 => hc1 ?_⟩
  have := hle hcG
  rw [h0, Subgroup.mem_bot] at this
  exact this

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
