module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HSStd.Zassenhaus.XFiveLemma
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Open.FusionDefs_3

public section

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA

open Subgroup

section Sup

variable {X : Type*} [Group X]

end Sup

section OddCore

variable (X : Type*) [Group X]

variable {X}

theorem fusionOddCore_quotient_eq_bot' (X : Type*) [Group X] [Finite X] :
    Open.fusionOddCore (X ⧸ Open.fusionOddCore X) = ⊥ := by
  let π : X →* X ⧸ Open.fusionOddCore X := QuotientGroup.mk' (Open.fusionOddCore X)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hker : π.ker = Open.fusionOddCore X := QuotientGroup.ker_mk' _
  let N : Subgroup X := (Open.fusionOddCore (X ⧸ Open.fusionOddCore X)).comap π
  have hNnormal : N.Normal :=
    (inferInstance : (Open.fusionOddCore (X ⧸ Open.fusionOddCore X)).Normal).comap π
  have hcard : Nat.card N =
      Nat.card (Open.fusionOddCore X) *
        Nat.card (Open.fusionOddCore (X ⧸ Open.fusionOddCore X)) := by
    rw [natCard_comap_eq_card_ker_mul π hπ, hker]
  have hodd : Odd (Nat.card N) := by
    rw [hcard]
    exact (CGT.Timmesfeld75.odd_card_fusionOddCore X).mul (CGT.Timmesfeld75.odd_card_fusionOddCore _)
  have hle : N ≤ Open.fusionOddCore X := M23Std.le_fusionOddCore_of_odd hodd
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := hπ x
  have hy : y ∈ Open.fusionOddCore X := hle hx
  have : π y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
  rw [this]
  exact one_mem _

end OddCore

section Five

variable {X : Type*} [Group X]

theorem inf_eq_bot_of_odd {K : Subgroup X} (e : K ≃* Equiv.Perm (Fin 5)) {N : Subgroup X}
    [N.Normal] [Finite N] (hN : Odd (Nat.card N)) : N ⊓ K = ⊥ := by
  have hnorm : (N.subgroupOf K).Normal := inferInstance
  have hM : ((N.subgroupOf K).map e.toMonoidHom).Normal :=
    Subgroup.Normal.map hnorm e.toMonoidHom e.surjective
  let f : N.subgroupOf K →* N :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro a b hab
    have h' : (f a).1 = (f b).1 := by rw [hab]
    exact Subtype.ext (Subtype.ext h')
  have hdvd : Nat.card (N.subgroupOf K) ∣ Nat.card N := Subgroup.card_dvd_of_injective f hf
  have hodd : Odd (Nat.card ((N.subgroupOf K).map e.toMonoidHom)) := by
    rw [Subgroup.card_map_of_injective e.injective]
    exact Odd.of_dvd_nat hN hdvd
  have hbot := eq_bot_of_normal_odd_perm_five _ hodd
  rw [eq_bot_iff]
  intro n hn
  rw [mem_bot]
  have hnK : n ∈ K := hn.2
  have hmem : e ⟨n, hnK⟩ ∈ (N.subgroupOf K).map e.toMonoidHom := ⟨⟨n, hnK⟩, hn.1, rfl⟩
  rw [hbot, mem_bot] at hmem
  have : (⟨n, hnK⟩ : K) = 1 := e.injective (by rw [hmem, map_one])
  exact congrArg Subtype.val this

end Five

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA
