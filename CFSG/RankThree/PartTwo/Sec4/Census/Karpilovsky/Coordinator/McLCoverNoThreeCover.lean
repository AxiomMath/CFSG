module

public import CFSG.Sporadic.Recognition.LyonsAmalgamExtOutMcL
public import CFSG.Quasithin.Vol2.Ch11SecJ4MultA
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator

open Subgroup CFSG.Quasithin.Vol2.Ch11.SecS.J4Mult CFSG.Sporadic.Recognition
open scoped commutatorElement

theorem noPerfectCentralCover_three_of_central_quotient {Q J : Type} [Group Q] [Group J]
    [Finite Q] (q : Q →* J) (hq : Function.Surjective q) (hqc : q.ker ≤ center Q)
    (hq3 : Nat.card q.ker = 3)
    (hJ : ∀ (E : Type) [Group E] [Group.IsPerfect E] (f : E →* J), Function.Surjective f →
      f.ker ≤ center E → Nat.card f.ker ∣ 3) :
    NoPerfectCentralCover 3 Q := by
  intro K _ π hπ hK hc hcard
  have : Finite π.ker := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have : Finite (K ⧸ π.ker) :=
    Finite.of_injective (QuotientGroup.kerLift π) (QuotientGroup.kerLift_injective π)
  have : Finite K := Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := π.ker)).symm
  have : Finite J := Finite.of_surjective q hq
  have hf : Function.Surjective (q.comp π) := hq.comp hπ
  have hfc : (q.comp π).ker ≤ center K := fun z hz =>
    mem_center_of_map_mem_center π hc (hqc (MonoidHom.mem_ker.1 hz))
  have h1 := card_eq_mul_card_ker π hπ
  have h2 := card_eq_mul_card_ker q hq
  have h3 := card_eq_mul_card_ker (q.comp π) hf
  rw [hcard] at h1
  rw [hq3] at h2
  have hJpos : 0 < Nat.card J := Nat.card_pos
  have h9 : Nat.card (q.comp π).ker = 9 := by
    have : Nat.card J * Nat.card (q.comp π).ker = Nat.card J * 9 := by
      rw [← h3, h1, h2]
      ring
    exact Nat.eq_of_mul_eq_mul_left hJpos this
  have hd := hJ K (q.comp π) hf hfc
  rw [h9] at hd
  omega

theorem noPerfectCentralCover_three_mclCover :
    NoPerfectCentralCover 3 McLMultiplier.MclCover := by
  have hP := McLMultiplier.isPresentation_mclGen_of_certificate
  have hwg := McLMultiplier.lift_mclCommW_of_certificate
  have hS : Subgroup.center CFSG.Sporadic.McL.J = ⊥ :=
    LyonsSims.center_eq_bot_of_equiv_mcl CFSG.Sporadic.McL.mclEquivJ.symm
  have hfin := LyonsSims.finite_mclCover
  have hqc := CFSG.LieType.Multipliers.coverMap_ker_le_center hP hwg
  refine noPerfectCentralCover_three_of_central_quotient
    (CFSG.LieType.Multipliers.coverMap hP hwg) (CFSG.LieType.Multipliers.coverMap_surjective hP hwg)
    hqc ?_ ?_
  · rw [ker_eq_center_of_surjective _ (CFSG.LieType.Multipliers.coverMap_surjective hP hwg)
      hqc hS]
    exact LyonsSims.card_center_mclCover
  · intro E _ _ f hf hfc
    exact McLMultiplier.card_ker_dvd_three_of_certificate f hf hfc

end CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Coordinator
