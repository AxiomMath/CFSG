module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.YamadaG23.Lit.LitDefs
import Mathlib.Order.CompletePartialOrder

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {X : Type*} [Group X] [Finite X] {Z : Subgroup X} {A : Subgroup X} [Z.Normal]

public theorem litP_card (h : LitCtx Z A) :
    Nat.card (litP Z) = 4 * Nat.card (CFSG.oddCore X) := by
  have hZO : Z ⊓ CFSG.oddCore X = ⊥ := by
    apply Subgroup.card_eq_one.mp
    have hcop : Nat.Coprime 4 (Nat.card (CFSG.oddCore X)) :=
      Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr (ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore X))
    have h1 : Nat.card (Z ⊓ CFSG.oddCore X : Subgroup X) ∣ 4 := by
      have := Subgroup.card_dvd_of_le (inf_le_left : Z ⊓ CFSG.oddCore X ≤ Z)
      rwa [h.card_Z] at this
    have h2 : Nat.card (Z ⊓ CFSG.oddCore X : Subgroup X) ∣ Nat.card (CFSG.oddCore X) :=
      Subgroup.card_dvd_of_le inf_le_right
    exact Nat.eq_one_of_dvd_coprimes hcop h1 h2
  have hsub : Z.subgroupOf (CFSG.oddCore X) = ⊥ := by
    rw [eq_bot_iff]
    intro o ho
    apply Subtype.ext
    have hoZ : (o : X) ∈ Z := ho
    have hmem : (o : X) ∈ Z ⊓ CFSG.oddCore X := ⟨hoZ, o.2⟩
    rw [hZO, Subgroup.mem_bot] at hmem
    exact hmem
  have hsubidx : Z.relIndex (CFSG.oddCore X) = Nat.card (CFSG.oddCore X) := by
    change (Z.subgroupOf (CFSG.oddCore X)).index = Nat.card (CFSG.oddCore X)
    rw [hsub, Subgroup.index_bot]
  have hcard : Nat.card Z * Z.relIndex (Z ⊔ CFSG.oddCore X) =
      Nat.card (Z ⊔ CFSG.oddCore X : Subgroup X) := by
    have hmul := (Z.subgroupOf (Z ⊔ CFSG.oddCore X)).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv] at hmul
    exact hmul
  rw [h.card_Z, Subgroup.relIndex_sup_left (H := CFSG.oddCore X) (K := Z), hsubidx] at hcard
  exact hcard.symm

end CFSG.OddStandard.HigherRank.YamadaG23
