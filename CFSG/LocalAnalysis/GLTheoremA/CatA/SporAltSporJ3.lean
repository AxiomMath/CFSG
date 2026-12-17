module

public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabJ3Shape
public import CFSG.LocalAnalysis.GLTheoremA.CatA.I1416SporAutSylow
public import CFSG.LocalAnalysis.GLTheoremA.CatA.SporAltSporRows
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa

public section

set_option linter.unusedSectionVars false

namespace CFSG.HardMathSupport.Dickson.I271.SporAltJ3

open CFSG.HardMathSupport.Dickson.I271
open Subgroup CFSG.RankThree.PartTwo.KFacts.K426 CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
  CFSG.Certificates CFSG.Certificates.Native CFSG.Monster.B.Mathieu CFSG.Monster.B.Fischer
  CFSG.RankThree.Native CFSG.RankThree.PartOne CFSG.Sporadic.Schreier CFSG.CosetTable
  CFSG.Blueprint CFSG.RankThree.PartTwo.Sec4.Census.CoverCenterThreeRest
  CFSG.RankThree.Asc83Table CFSG.RankThree.PartTwo CFSG.AGLEmbeddingD2.Wilson
  CFSG.AGLEmbeddingD2.Wilson.NormalizerAction
open CFSG.LocalAnalysis.GLTheoremA.I1416Rows CFSG.LocalAnalysis.GLTheoremA.SporAltRows
open scoped commutatorElement


theorem scompOK_j3A (hb : CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridge) (y : ↥j3P)
    (hy : Subgroup.centralizer ({(y : Equiv.Perm (Fin 6156))} : Set (Equiv.Perm (Fin 6156))) =
      Subgroup.centralizer ({j3tXA} : Set (Equiv.Perm (Fin 6156)))) : SCompOK 3 y := by
  obtain ⟨eD⟩ := Census228Spor.nonempty_mulEquiv_D_alt6
  have hDC : closure (Set.range j3tD) ≤
      centralizer ({j3tXA} : Set (Equiv.Perm (Fin 6156))) ⊓ j3P :=
    le_inf Census228Spor.closure_j3tD_le_centralizer tabJ3_D_le
  have hs : IsSimpleGroup ↥(closure (Set.range j3tD)) :=
    @MulEquiv.isSimpleGroup _ _ _ _
      (alternatingGroup.isSimpleGroup (by simp)) eD
  have : Finite ↥(closure (Set.range j3tD)) :=
    Nat.finite_of_card_ne_zero (by rw [j3t_derived.2]; norm_num)
  have hnab : ∃ a b : ↥(closure (Set.range j3tD)), a * b ≠ b * a :=
    Sec4.Census.Karpilovsky.UniversalCoverMonster.PointSig.exists_noncomm_of_card
      (by rw [j3t_derived.2]; norm_num)
  have hsh : ShapeRkAt 3 STypeThree (fun _ _ => True) y := by
    refine shapeRkAt_of_subgroup_data Nat.prime_three stypeThree_of_equiv
      (fun _ _ _ _ _ h => h) j3P y (closure (Set.range j3tD)) (by rw [hy]; exact hDC)
      ?_ hs hnab (by rw [j3t_derived.2]; norm_num) (k := 1) ?_ (stypeOK_A6 hb eD) trivial
    · intro g hg l hl
      rw [hy] at hg
      have h1 : ⁅g, l⁆ ∈ ⁅centralizer ({j3tXA} : Set (Equiv.Perm (Fin 6156))) ⊓ j3P,
          centralizer ({j3tXA} : Set (Equiv.Perm (Fin 6156))) ⊓ j3P⁆ :=
        Subgroup.commutator_mem_commutator hg (hDC hl)
      have h3 : g * l * g⁻¹ = ⁅g, l⁆ * l := by
        rw [commutatorElement_def]
        group
      rw [h3]
      exact (closure (Set.range j3tD)).mul_mem (j3t_derived.1 h1) hl
    · rw [hy, Census228Spor.card_centralizer_XA, j3t_derived.2]
      norm_num
  exact scompOK_of_shapeRkAt Nat.prime_three hsh fun _ _ h => h

theorem scompOK_j3B (y : ↥j3P)
    (hy : Subgroup.centralizer ({(y : Equiv.Perm (Fin 6156))} : Set (Equiv.Perm (Fin 6156))) =
      Subgroup.centralizer ({j3tXB} : Set (Equiv.Perm (Fin 6156)))) : SCompOK 3 y := by
  refine scompOK_of_pConstrained Nat.prime_three
    (pConstrainedShape_of_map_injective j3P.subtype j3P.subtype_injective ?_)
  rw [map_centralizer_subtype', hy]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 ↥(centralizer ({j3tXB} : Set (Equiv.Perm (Fin 6156))) ⊓ j3P) :=
    IsPGroup.of_card (n := 5) (by rw [Census228Spor.card_centralizer_XB]; norm_num)
  exact ⟨_, le_rfl, fun g hg q hq => Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hq)
    (Subgroup.inv_mem _ hg), hp, inf_le_left⟩

theorem scompOK_j3P (hb : CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridge) (k : ↥j3P) (hk : orderOf k = 3) : SCompOK 3 k := by
  have hs3 : orderOf (k : Equiv.Perm (Fin 6156)) = 3 := by
    rw [Subgroup.orderOf_coe, hk]
  obtain ⟨k₀, hk₀, c, hc, e, he, hkeq⟩ := j3t_fusion k.2 hs3
  let K₀ : ↥j3P := ⟨k₀, hk₀⟩
  let y : ↥j3P := K₀⁻¹ * k * K₀
  have hy : (y : Equiv.Perm (Fin 6156)) = c ^ e := by
    show k₀⁻¹ * (k : Equiv.Perm (Fin 6156)) * k₀ = c ^ e
    rw [hkeq]
    group
  have hok : SCompOK 3 y := by
    rcases hc with rfl | rfl
    · refine scompOK_j3A hb y ?_
      rw [hy]
      exact centralizer_pow_eq_of_pow_three (j3tReps_spec (c := 0) (by norm_num)).2 he
    · refine scompOK_j3B y ?_
      rw [hy]
      exact centralizer_pow_eq_of_pow_three (j3tReps_spec (c := 1) (by norm_num)).2 he
  have hconj := SCompOK.of_mulEquiv Nat.prime_three (MulAut.conj K₀) hok
  have hk' : (MulAut.conj K₀) y = k := by
    rw [MulAut.conj_apply]
    simp only [y]
    group
  rw [hk'] at hconj
  exact hconj

theorem srow_J3_three
    (hOut : CFSG.HardMathSupport.Timmesfeld.Coordinator.SporadicOuterLeTwo)
    (hbr : CFSG.HardMathSupport.Timmesfeld.Tables.Census.SporadicBridges)
    (hb : CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridge) :
    SRow .J3 3 := by
  have e : NativeSporadic.Carrier .J3 ≃* ↥j3P :=
    CFSG.RankThree.PartTwo.Sec21.Item228CensusProof.j3CarrierEquiv
  have hc : Nat.card (NativeSporadic.Carrier .J3) = 50232960 := CFSG.Sporadic.J3.card_J3
  have : Finite (NativeSporadic.Carrier .J3) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have : IsSimpleGroup (NativeSporadic.Carrier .J3) := CFSG.Sporadic.J3.isSimpleGroup_J3
  have : Finite ↥j3P := Finite.of_equiv _ e.toEquiv
  have : IsSimpleGroup ↥j3P := @MulEquiv.isSimpleGroup _ _ _ _ inferInstance e.symm
  have hc' : Nat.card ↥j3P = 50232960 := (Nat.card_congr e.toEquiv).symm.trans hc
  exact srow_of_model hOut (e.symm.trans (hbr .J3).some)
    (Sec4.Census.Karpilovsky.UniversalCoverMonster.PointSig.exists_noncomm_of_card (by rw [hc']; norm_num))
    (scompOK_j3P hb)

end CFSG.HardMathSupport.Dickson.I271.SporAltJ3
