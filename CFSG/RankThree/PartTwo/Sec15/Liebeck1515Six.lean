module

public import CFSG.RankThree.PartTwo.Sec14.Ronan148WA5Normal
import CFSG.RankThree.PartTwo.Sec14.Ronan148JNA6
import CFSG.RankThree.PartTwo.Sec14.Ronan148VDelta
import CFSG.RankThree.PartTwo.Sec15.Read148PerfProof
import CFSG.RankThree.PartTwo.Sec15.Item152ExclSL2Orders
import CFSG.RankThree.PartTwo.Sec19.Step1914Tri
import CFSG.RankThree.PartTwo.KFacts.K72SylowL3
import CFSG.Sporadic.ON
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

public section

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck1515

open CFSG CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec14
open scoped commutatorElement

@[expose] def IsType1483 (X : Type*) [Group X] : Prop :=
  Sec4.IsTripleCover X CFSG.Blueprint.NativeSporadic.ON ∨ IsCentralProductA6Covers X ∨
    IsA6CoverTimesA5 X ∨
    Nonempty (X ≃* alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) ∨
    Nonempty (X ≃* alternatingGroup (Fin 7)) ∨
    (∃ _ : Fact (Nat.Prime 7),
      Nonempty (X ≃* CFSG.Assembly.RankThreeEven.projSL 3 (GaloisField 7 1)))

theorem noNormal3_of_isType1483 {X : Type*} [Group X] [Finite X]
    (h : IsType1483 X) : Ronan148W.NoNormal3 X := by
  rcases h with hON | hcp | ha5 | h55 | h7 | ⟨hp7, hL37⟩
  · exact Ronan148W.noNormal3_of_isTripleCover_ON hON
  · exact Ronan148W.noNormal3_of_isCentralProductA6Covers hcp
  · exact noNormal3_of_isA6CoverTimesA5 ha5
  · obtain ⟨e⟩ := h55
    exact Ronan148W.noNormal3_congr e.symm Ronan148W.noNormal3_alternating_five_sq
  · obtain ⟨e⟩ := h7
    exact Ronan148W.noNormal3_congr e.symm Ronan148W.noNormal3_alternatingGroup_seven
  · have := hp7
    obtain ⟨e⟩ := hL37
    exact Ronan148W.noNormal3_congr e.symm Ronan148W.noNormal3_projSL_three_seven

theorem twentyFive_dvd_card {X : Type*} [Group X] [Finite X]
    (h : IsCentralProductA6Covers X ∨ IsA6CoverTimesA5 X ∨
      Nonempty (X ≃* alternatingGroup (Fin 5) × alternatingGroup (Fin 5))) :
    25 ∣ Nat.card X := by
  rcases h with hcp | ha5 | h55
  · rw [Ronan148V.card_of_isCentralProductA6Covers hcp]
    norm_num
  · rw [card_of_isA6CoverTimesA5 ha5]
    norm_num
  · obtain ⟨e⟩ := h55
    rw [Nat.card_congr e.toEquiv, Nat.card_prod,
      KFacts.KS14.card_alternatingGroup_five_seven_ten.1]
    norm_num

theorem card_ge_of_isType1483 {X : Type*} [Group X] [Finite X]
    (h : IsType1483 X) : 2520 ≤ Nat.card X := by
  rcases h with hON | hcp | ha5 | h55 | h7 | ⟨hp7, hL37⟩
  · rw [HJRes2.card_of_isTripleCover_ON hON]
    norm_num
  · rw [Ronan148V.card_of_isCentralProductA6Covers hcp]
    norm_num
  · rw [card_of_isA6CoverTimesA5 ha5]
    norm_num
  · obtain ⟨e⟩ := h55
    rw [Nat.card_congr e.toEquiv, Nat.card_prod,
      KFacts.KS14.card_alternatingGroup_five_seven_ten.1]
    norm_num
  · obtain ⟨e⟩ := h7
    rw [Nat.card_congr e.toEquiv, KFacts.KS14.card_alternatingGroup_five_seven_ten.2.1]
  · have := hp7
    obtain ⟨e⟩ := hL37
    rw [Nat.card_congr e.toEquiv, Sec15.card_projSL_three_seven]
    norm_num

private theorem cubeComm_of_isType1483 {X : Type*} [Group X]
    (h : IsType1483 X) : Read148Perf.CubeComm X := by
  have hA6 : Group.IsPerfect (alternatingGroup (Fin 6)) :=
    alternatingGroup_six_isPerfect
  have hA5 : Read148Perf.CubeComm (alternatingGroup (Fin 5)) :=
    Read148Perf.cubeComm_alternatingGroup 5 le_rfl
  rcases h with hON | hcp | ha5 | h55 | h7 | ⟨hp7, hL37⟩
  · have : IsSimpleGroup CFSG.Blueprint.NativeSporadic.ON :=
      CFSG.Sporadic.ON.isSimpleGroup_ON
    have hONp : Group.IsPerfect CFSG.Blueprint.NativeSporadic.ON :=
      Read148Perf.isPerfect_of_isSimpleGroup_of_not_prime
        (by rw [CFSG.Sporadic.ON.card_ON_eq]; norm_num)
    exact Read148Perf.CubeComm.of_isTripleCover hON hONp
  · obtain ⟨U, V, -, -, hsup, hcomm, -, hU, hV⟩ := hcp
    exact Read148Perf.CubeComm.of_sup hsup hcomm
      (Read148Perf.CubeComm.of_isTripleCover hU hA6)
      (Read148Perf.CubeComm.of_isTripleCover hV hA6)
  · obtain ⟨U, V, hUn, hVn, hint, hsup, hU, ⟨eV⟩⟩ := ha5
    have hcomm : ⁅U, V⁆ = ⊥ := le_bot_iff.mp (hint ▸ Subgroup.commutator_le_inf U V)
    exact Read148Perf.CubeComm.of_sup hsup hcomm
      (Read148Perf.CubeComm.of_isTripleCover hU hA6) (hA5.of_mulEquiv eV)
  · obtain ⟨e⟩ := h55
    exact (hA5.prod hA5).of_mulEquiv e
  · obtain ⟨e⟩ := h7
    exact (Read148Perf.cubeComm_alternatingGroup 7 (by norm_num)).of_mulEquiv e
  · have := hp7
    obtain ⟨e⟩ := hL37
    have := Sec19.Step1914TriProof.isSimpleGroup_projSL_three_of_field (GaloisField 7 1)
    have : IsSimpleGroup X := e.isSimpleGroup
    exact Read148Perf.CubeComm.of_isSimpleGroup (KFacts.three_dvd_card_of_mulEquiv_projSL e)

theorem isPerfect_of_isType1483 {X : Type*} [Group X]
    (h : IsType1483 X)
    (h3 : ∀ (N : Subgroup X) [N.Normal], IsPGroup 3 (X ⧸ N) → N = ⊤) : Group.IsPerfect X := by
  have hcube := cubeComm_of_isType1483 h
  refine ⟨h3 (commutator X) fun q => ?_⟩
  induction q using QuotientGroup.induction_on with | H x => ?_
  refine ⟨1, ?_⟩
  rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact hcube x

end CFSG.RankThree.PartTwo.Sec15.Liebeck1515
