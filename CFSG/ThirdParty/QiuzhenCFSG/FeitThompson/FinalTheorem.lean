module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGappendixC.theorem_C
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection16.theorem_16_II
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.MinCE
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection3.PFsection3_9
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection8.PFsection8_8
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection12.PFsection12_7
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection14.PFsection14_1
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection14.PFsection14_Conclusion
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection8.SourceTypePBridge
import CFSG.Mathlib.GroupTheory.Coset.Card
import CFSG.Shared.Mathlib.GroupTheory.Index

namespace CFSG
end CFSG
open CFSG

/-!
# Final odd-order theorem wiring

This module records the final interface between Peterfalvi Section 14 and BG
Appendix C. The remaining mathematical bridge is the identification of the PF
Section 14 configuration with Appendix C hypothesis `(B)`.
-/

noncomputable section

open scoped BigOperators Pointwise

universe u

/-- The Feit-Thompson odd order theorem, as a proposition. -/
@[expose] public def CFSG.oddOrderTheorem : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G

/-- The standard minimal-counterexample reduction for the odd order theorem. -/
@[expose] public def CFSG.minimalCounterexampleReduction : Prop :=
  ¬ oddOrderTheorem.{u} →
    ∃ (G : Type u) (hG : Group G) (hfin : Finite G), @IsMinCE G hG hfin



/-- The PF Section 14 data package that supplies `q < p` and the conclusion of
PF `(14.2)`. -/
@[expose] public def CFSG.pfSection14FinalData
    (G : Type u) [Group G] [Finite G] : Prop :=
  ∃ (Smax Tmax W W1 W2 P Q U V C D : Subgroup G)
    (Sfam : Finset (Section1.ClassFunction Smax))
    (Tfam : Finset (Section1.ClassFunction Tmax))
    (τS : Section1.ClassFunction Smax →ₗ[ℂ] Section1.ClassFunction G)
    (τT : Section1.ClassFunction Tmax →ₗ[ℂ] Section1.ClassFunction G)
    (p q u v c d : ℕ),
      Section13.hypothesis_13_1_data Smax Tmax W W1 W2 P Q U V C D
        Sfam Tfam τS τT p q u v c d ∧
      Section13.hypothesis_13_1_sourceData Smax Tmax W W1 W2 P Q U V C D
        Sfam Tfam τS τT p q u v c d ∧
      (Section14.hypothesis_14_context_data Smax Tmax W W1 W2 P Q U V C D
          Sfam Tfam τS τT p q u v c d →
        Section14.theorem_14_2_a_data P U W2 p q ∧
          Section14.theorem_14_2_b_data Q W1 W2 U q) ∧
      Section14.hypothesis_14_1_statement p q

/-- The all-Type-I branch in the BG Section 16 final alternative. -/
@[expose] public def CFSG.bg16AllMaximalTypeI
    (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ M : Subgroup G, M ∈ section9MaximalSubgroups G →
    ∃ MF : Subgroup G, section16MFSubgroup M MF ∧ section16TypeI M MF

/-- The non-Type-I structural branch in the BG Section 16 final alternative,
using the PF Section 8 case `(8.8)(b)` package. -/
@[expose] public def CFSG.bg16CaseBData
    (G : Type u) [Group G] [Finite G] : Prop :=
  ∃ W W1 W2 S T SF TF : Subgroup G,
    Section8.theorem_8_8_case_b_data W W1 W2 S T SF TF

/-- The remaining bridge from the completed local-analysis alternative to the
PF Section 14 final data. The first component rules out the all-Type-I branch;
the second extracts the Section 13/14 source data from the case `(8.8)(b)`
branch. -/
@[expose] public def CFSG.pfSection14FinalDataBridge
    (G : Type u) [Group G] [Finite G] : Prop :=
  IsMinCE G →
    (bg16AllMaximalTypeI G → False) ∧
      (bg16CaseBData G → pfSection14FinalData G)

/-- The Section 13 setup data that should be extracted from BG16 case `(8.8)(b)`,
together with the final inequality `q < p`. -/
@[expose] public def CFSG.pfSection13CaseBFinalData
    (G : Type u) [Group G] [Finite G] : Prop :=
  ∃ (Smax Tmax W W1 W2 P Q U V C D : Subgroup G)
    (Sfam : Finset (Section1.ClassFunction Smax))
    (Tfam : Finset (Section1.ClassFunction Tmax))
    (τS : Section1.ClassFunction Smax →ₗ[ℂ] Section1.ClassFunction G)
    (τT : Section1.ClassFunction Tmax →ₗ[ℂ] Section1.ClassFunction G)
    (p q u v c d : ℕ),
      Section13.hypothesis_13_1_data Smax Tmax W W1 W2 P Q U V C D
        Sfam Tfam τS τT p q u v c d ∧
      Section13.hypothesis_13_1_sourceData Smax Tmax W W1 W2 P Q U V C D
        Sfam Tfam τS τT p q u v c d ∧
      Section14.hypothesis_14_1_statement p q


/-- The raw-aligned Type-P common-complement data needed once the case `(8.8)(b)`
subgroups `W, W1, W2, S, T, P, Q` are fixed. -/
@[expose] public def CFSG.pfSection13TypePDataForCaseB
    {G : Type u} [Group G] [Finite G]
    (_W W1 W2 Smax Tmax P Q : Subgroup G) : Prop :=
  ∃ U V : Subgroup G,
    Section8.typePData Smax P U W1 W2 ∧
      Section8.typePData Tmax Q V W2 W1

/-- The additional Section 13 setup data needed once the raw case `(8.8)(b)`
subgroups `W, W1, W2, S, T, P, Q` are fixed. This isolates the
raw-aligned Type-P witnesses, character-family, cardinal, centralizer, and
`q < p` choices that are not part of `Section8.theorem_8_8_case_b_data`
itself. -/
@[expose] public def CFSG.pfSection13SetupDataForCaseB
    {G : Type u} [Group G] [Finite G]
    (_W W1 W2 Smax Tmax P Q : Subgroup G) : Prop :=
  ∃ (U V C D : Subgroup G)
    (Sfam : Finset (Section1.ClassFunction Smax))
    (Tfam : Finset (Section1.ClassFunction Tmax))
    (τS : Section1.ClassFunction Smax →ₗ[ℂ] Section1.ClassFunction G)
    (τT : Section1.ClassFunction Tmax →ₗ[ℂ] Section1.ClassFunction G)
    (p q u v c d : ℕ),
      p = Nat.card W2 ∧
      q = Nat.card W1 ∧
      C = subgroupCentralizerIn U P ∧
      D = subgroupCentralizerIn V Q ∧
      Section8.typePData Smax P U W1 W2 ∧
      Section8.typePData Tmax Q V W2 W1 ∧
      Nat.card U = u * c ∧
      Nat.card V = v * d ∧
      Section5.hypothesis_5_2_b_statement Sfam τS ∧
      Section5.hypothesis_5_2_b_statement Tfam τT ∧
      Section13.nonkernelInducedFamily Smax (P ⊔ U) P Sfam ∧
      Section13.nonkernelInducedFamily Tmax (Q ⊔ V) Q Tfam ∧
      Section13.dadeIsometryRelativeToAZero Smax P Sfam τS ∧
      Section13.dadeIsometryRelativeToAZero Tmax Q Tfam τT ∧
      Section13.hypothesis_13_1_characterNotationData Smax Tmax _W W1 W2 p q ∧
        Section13.hypothesis_13_1_dadeDifferenceDataFor Smax Tmax _W W1 W2
          τS τT p q ∧
        Section13.hypothesis_13_1_zeroBaseDegreeDataFor Smax Tmax _W W1 W2 p q ∧
        Section13.hypothesis_13_1_conjugateIndexDataFor Smax Tmax _W W1 W2 p q ∧
        Section13.hypothesis_13_1_conjugateBetaTauDataFor Smax Tmax _W W1 W2
          P Q τS τT p q ∧
          Section13.hypothesis_13_1_sourceChoiceData G ∧
          Section13.typePFourSixTauSourceData Smax P U W1 W2 τS ∧
          Section13.typePFourSixTauSourceData Tmax Q V W2 W1 τT ∧
          c = Nat.card C ∧
          d = Nat.card D ∧
        Section14.hypothesis_14_1_statement p q


/-- The compatible source PF `(13.1)` tail package for a case-B branch.

The families are chosen together with the nonkernel, `A₀`-relative Dade, and
character-notation data; choosing a generic punctured family first is too weak
for the later PF13 source fields. -/
@[expose] public def CFSG.pfSection13SourceTailSetupForCaseB
    {G : Type u} [Group G] [Finite G]
    (W W1 W2 Smax Tmax P Q U V : Subgroup G) : Prop :=
  ∃ (Sfam : Finset (Section1.ClassFunction Smax))
    (Tfam : Finset (Section1.ClassFunction Tmax))
    (τS : Section1.ClassFunction Smax →ₗ[ℂ] Section1.ClassFunction G)
    (τT : Section1.ClassFunction Tmax →ₗ[ℂ] Section1.ClassFunction G),
      Section5.hypothesis_5_2_b_statement Sfam τS ∧
      Section5.hypothesis_5_2_b_statement Tfam τT ∧
      Section13.nonkernelInducedFamily Smax (P ⊔ U) P Sfam ∧
      Section13.nonkernelInducedFamily Tmax (Q ⊔ V) Q Tfam ∧
      Section13.dadeIsometryRelativeToAZero Smax P Sfam τS ∧
      Section13.dadeIsometryRelativeToAZero Tmax Q Tfam τT ∧
        Section13.hypothesis_13_1_characterNotationData Smax Tmax W W1 W2
          (Nat.card W2) (Nat.card W1) ∧
        Section13.hypothesis_13_1_dadeDifferenceDataFor Smax Tmax W W1 W2
          τS τT (Nat.card W2) (Nat.card W1) ∧
        Section13.hypothesis_13_1_zeroBaseDegreeDataFor Smax Tmax W W1 W2
          (Nat.card W2) (Nat.card W1) ∧
        Section13.hypothesis_13_1_conjugateIndexDataFor Smax Tmax W W1 W2
          (Nat.card W2) (Nat.card W1) ∧
        Section13.hypothesis_13_1_conjugateBetaTauDataFor Smax Tmax W W1 W2
          P Q τS τT (Nat.card W2) (Nat.card W1) ∧
        Section13.hypothesis_13_1_sourceChoiceData G ∧
          Section13.typePFourSixTauSourceData Smax P U W1 W2 τS ∧
          Section13.typePFourSixTauSourceData Tmax Q V W2 W1 τT


/-- PF Section 14 theorem `(14.2)` for the final Section 13 setup. -/
@[expose] public def CFSG.pfSection14StatementBridge
    (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ {Smax Tmax W W1 W2 P Q U V C D : Subgroup G}
    {Sfam : Finset (Section1.ClassFunction Smax)}
    {Tfam : Finset (Section1.ClassFunction Tmax)}
    {τS : Section1.ClassFunction Smax →ₗ[ℂ] Section1.ClassFunction G}
    {τT : Section1.ClassFunction Tmax →ₗ[ℂ] Section1.ClassFunction G}
    {p q u v c d : ℕ},
      Section13.hypothesis_13_1_data Smax Tmax W W1 W2 P Q U V C D
        Sfam Tfam τS τT p q u v c d →
      Section14.hypothesis_14_1_statement p q →
        Section14.hypothesis_14_context_data Smax Tmax W W1 W2 P Q U V C D
            Sfam Tfam τS τT p q u v c d →
          Section14.theorem_14_2_a_data P U W2 p q ∧
            Section14.theorem_14_2_b_data Q W1 W2 U q


/-- Assemble full PF Section 14 final data from the explicit Section 13 data
and PF `(14.2)` bridge. -/
public theorem CFSG.pfSection14FinalData_of_pfSection13CaseBFinalData
    {G : Type u} [Group G] [Finite G]
    (hdata : pfSection13CaseBFinalData G)
    (h14 : pfSection14StatementBridge G) :
    pfSection14FinalData G := by
  rcases hdata with
    ⟨Smax, Tmax, W, W1, W2, P, Q, U, V, C, D,
      Sfam, Tfam, τS, τT, p, q, u, v, c, d, h13, hsource, h14_1⟩
  exact ⟨Smax, Tmax, W, W1, W2, P, Q, U, V, C, D,
    Sfam, Tfam, τS, τT, p, q, u, v, c, d, h13, hsource,
    h14 h13 h14_1, h14_1⟩

/-- The exact source-facing type fields still missing in the conversion from
the BG16-aligned PF `(8.8)(b)` package to the literal source package.

The debt is case-B-specific: the broad reverse implications
`section16Type* M MF → Section8.type*DefinitionData M MF` are not valid with
the currently recorded hypotheses, because the source definitions also need
Type-F/Type-P witnesses and source complement fields. The PF `(8.8)` source
theorem supplies an existential source case, but not for these already-selected
BG16 case-B witnesses. -/
public theorem CFSG.section8_source_type_fields_of_case_b_data_core
    {G : Type u} [Group G] [Finite G]
    {W W1 W2 Smax Tmax P Q : Subgroup G}
    (hmin : IsMinCE G)
    (hcase : Section8.theorem_8_8_case_b_data W W1 W2 Smax Tmax P Q) :
    (Section8.typeIIDefinitionData Smax P ∨
        Section8.typeIIDefinitionData Tmax Q) ∧
      (Section8.typeIIDefinitionData Smax P ∨
        Section8.typeIIIDefinitionData Smax P ∨
          Section8.typeIVDefinitionData Smax P ∨
            Section8.typeVDefinitionData Smax P) ∧
      (Section8.typeIIDefinitionData Tmax Q ∨
        Section8.typeIIIDefinitionData Tmax Q ∨
          Section8.typeIVDefinitionData Tmax Q ∨
            Section8.typeVDefinitionData Tmax Q) ∧
      (∀ M : Subgroup G, M ∈ section9MaximalSubgroups G →
        (∃ g : G, M = Smax.conjBy g) ∨
          (∃ g : G, M = Tmax.conjBy g) ∨
            ∃ MF : Subgroup G, section16MFSubgroup M MF ∧
              Section8.typeIDefinitionData M MF) := by
  let : IsMinCE G := hmin
  exact Section8.theorem_8_8_source_type_fields_of_case_b_data hcase

/-- In a complement decomposition, if the left factor is Hall then the right
factor is Hall for its own prime set. -/
public theorem CFSG.section12ComplementIn_right_isHall_of_left_hall_for_final
    {G : Type u} [Group G] [Finite G]
    {M H K : Subgroup G}
    (hcomp : section12ComplementIn M H K)
    (hHnormal : (H.subgroupOf M).Normal)
    (hHHall : section16HallSubgroupOf H M) :
    section16HallSubgroupOf K M := by
  classical
  let : (H.subgroupOf M).Normal := hHnormal
  rcases hcomp with ⟨hHM, hKM, hsup, hdisj⟩
  have hcomp' : (K.subgroupOf M).IsComplement' (H.subgroupOf M) := by
    have hsup_local : K.subgroupOf M ⊔ H.subgroupOf M = ⊤ := by
      calc
        K.subgroupOf M ⊔ H.subgroupOf M = (K ⊔ H).subgroupOf M := by
          symm
          exact Subgroup.subgroupOf_sup (A := K) (A' := H) (B := M) hKM hHM
        _ = ⊤ := by
          rw [sup_comm, hsup]
          simp
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      intro x hxK hxH
      apply Subtype.ext
      exact hdisj.le_bot ⟨by simpa [Subgroup.mem_subgroupOf] using hxH,
        by simpa [Subgroup.mem_subgroupOf] using hxK⟩
    · simpa [hsup_local] using
        (Subgroup.mul_normal (K.subgroupOf M) (H.subgroupOf M)).symm
  rcases hHHall with ⟨_hHM, hHHallSub⟩
  refine ⟨hKM, ?_⟩
  refine isHallSubgroup_of (G := M) (π := subgroupPrimeSet K)
    (H := K.subgroupOf M) ?_ ?_
  · intro p hpK
    have hcardK : Nat.card (K.subgroupOf M) = Nat.card K :=
      CFSG.rankThree_card_subgroupOf_eq K M hKM
    simpa [subgroupPrimeSet, hcardK] using hpK
  · intro p hpK hpidxK
    have hpHcard : p.val ∣ Nat.card (H.subgroupOf M) := by
      simpa [hcomp'.symm.index_eq_card] using hpidxK
    have hpHπ : p ∈ subgroupPrimeSet H :=
      hHHallSub.p_in_pi_of_p_dvd_card p (by
        have hcardH : Nat.card (H.subgroupOf M) = Nat.card H :=
          CFSG.rankThree_card_subgroupOf_eq H M hHM
        simpa [subgroupPrimeSet, hcardH] using hpHcard)
    have hpKcard : p.val ∣ Nat.card (K.subgroupOf M) := by
      have hcardK : Nat.card (K.subgroupOf M) = Nat.card K :=
        CFSG.rankThree_card_subgroupOf_eq K M hKM
      simpa [subgroupPrimeSet, hcardK] using hpK
    have hpHidx : p.val ∣ (H.subgroupOf M).index := by
      simpa [hcomp'.index_eq_card] using hpKcard
    exact (hHHallSub.p_in_pi_of_p_dvd_index p hpHidx) hpHπ

/-- Source-facing PF `(8.8)(b)` data from the BG16-aligned case-B package.
This is a genuine source/BG bridge, not just projection from the raw data. -/
public theorem CFSG.section8_source_case_b_data_of_case_b_data_core
    {G : Type u} [Group G] [Finite G]
    {W W1 W2 Smax Tmax P Q : Subgroup G}
    (hmin : IsMinCE G)
    (hcase : Section8.theorem_8_8_case_b_data W W1 W2 Smax Tmax P Q) :
    Section8.theorem_8_8_source_case_b_data W W1 W2 Smax Tmax P Q := by
  rcases section8_source_type_fields_of_case_b_data_core hmin hcase with
    ⟨hTypeII', hSType', hTType', hCover'⟩
  rcases hcase with
    ⟨hprod, hcyc, hW1ne, hW2ne, hnorm, hSmax, hTmax, hSF, hTF,
      _hSnotTypeI, _hTnotTypeI, hSeq, hTeq, hSinf, hTinf,
      _hSW2leSecond, _hTW1leSecond, hST, _hCover, _hTypeII, _hSType, _hTType,
      _haligned⟩
  have hSeq' : Smax = ambientDerivedSubgroup Smax ⊔ W1 := by
    calc
      Smax = W1 ⊔ ambientDerivedSubgroup Smax := hSeq
      _ = ambientDerivedSubgroup Smax ⊔ W1 := sup_comm W1 (ambientDerivedSubgroup Smax)
  have hTeq' : Tmax = ambientDerivedSubgroup Tmax ⊔ W2 := by
    calc
      Tmax = W2 ⊔ ambientDerivedSubgroup Tmax := hTeq
      _ = ambientDerivedSubgroup Tmax ⊔ W2 := sup_comm W2 (ambientDerivedSubgroup Tmax)
  have hSdisj : Disjoint (ambientDerivedSubgroup Smax) W1 := by
    simpa [disjoint_iff] using hSinf
  have hTdisj : Disjoint (ambientDerivedSubgroup Tmax) W2 := by
    simpa [disjoint_iff] using hTinf
  exact ⟨hprod, hcyc, hW1ne, hW2ne, hnorm, hSmax, hTmax, hSF, hTF,
    hSeq', hTeq', hSdisj, hTdisj, hST, hTypeII', hSType', hTType', hCover'⟩

/-- Convert the BG16-aligned Type-P package used by final wiring into the
literal source-facing PF Definition `(8.4)` package, once the source complement
and second-derived containment fields are supplied explicitly. -/
public theorem CFSG.section8_typePDefinitionData_of_typePData_core
    {G : Type u} [Group G] [Finite G]
    {M MF U W1 W2 : Subgroup G}
    (hMcomp : section12ComplementIn M (ambientDerivedSubgroup M) W1)
    (hW1ne : W1 ≠ ⊥)
    (hW2leSecond : W2 ≤ section16SecondDerivedSubgroup M)
    (hP : Section8.typePData M MF U W1 W2) :
    Section8.typePDefinitionData M MF U W1 W2 := by
  rcases hP with ⟨hMF, hCommon⟩
  rcases hCommon with
    ⟨hDHall, _hMFleD, hDercomp, hUnil, hW1norm, hW1cyc, _hW1card,
      hMFnotcyc, hSecond, hFit, hFitDer, hW2leMF, hW2ne, hW2cyc,
      hCent, hNorm, _hT6⟩
  have hDnormal : ((ambientDerivedSubgroup M).subgroupOf M).Normal := by
    simpa using (section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)).2
  have hW1Hall : section16HallSubgroupOf W1 M :=
    section12ComplementIn_right_isHall_of_left_hall_for_final
      (M := M) (H := ambientDerivedSubgroup M) (K := W1)
      hMcomp hDnormal hDHall
  have hUle : U ≤ ambientDerivedSubgroup M := hDercomp.2.1
  have hW2leInf : W2 ≤ MF ⊓ section16SecondDerivedSubgroup M :=
    le_inf hW2leMF hW2leSecond
  exact ⟨hMF, hW1cyc, hW1ne, hW1Hall, hMcomp, hUle, hUnil, hW1norm,
    hDercomp, hMFnotcyc, hSecond, hFit.symm, hFitDer, hW2leInf, hW2cyc,
    hW2ne, hCent, hNorm⟩


/-- The source-specific PF `(13.1)` fields not supplied by the coarse
BG-aligned case-B setup. Equality and cardinality fields are filled directly in
`section13_hypothesis_13_1_sourceData_of_caseB_setup_fields`; this core names
the remaining source case-B, source Type-P, nonkernel-family, Dade-relative,
and character-notation content. -/
public theorem CFSG.section13_hypothesis_13_1_sourceFields_of_caseB_setup_core
    {G : Type u} [Group G] [Finite G]
    {W W1 W2 Smax Tmax P Q U V : Subgroup G}
    {Sfam : Finset (Section1.ClassFunction Smax)}
    {Tfam : Finset (Section1.ClassFunction Tmax)}
    {τS : Section1.ClassFunction Smax →ₗ[ℂ] Section1.ClassFunction G}
    {τT : Section1.ClassFunction Tmax →ₗ[ℂ] Section1.ClassFunction G}
    {p q : ℕ}
    (hmin : IsMinCE G)
    (hcase : Section8.theorem_8_8_case_b_data W W1 W2 Smax Tmax P Q)
    (_hp : p = Nat.card W2)
    (_hq : q = Nat.card W1)
    (hSTypeP : Section8.typePData Smax P U W1 W2)
    (hTTypeP : Section8.typePData Tmax Q V W2 W1)
    (_hτS : Section5.hypothesis_5_2_b_statement Sfam τS)
    (_hτT : Section5.hypothesis_5_2_b_statement Tfam τT)
    (hSnonkernel : Section13.nonkernelInducedFamily Smax (P ⊔ U) P Sfam)
    (hTnonkernel : Section13.nonkernelInducedFamily Tmax (Q ⊔ V) Q Tfam)
    (hDadeS : Section13.dadeIsometryRelativeToAZero Smax P Sfam τS)
    (hDadeT : Section13.dadeIsometryRelativeToAZero Tmax Q Tfam τT)
    (hnotation :
      Section13.hypothesis_13_1_characterNotationData Smax Tmax W W1 W2 p q) :
      Section13.hypothesis_13_1_dadeDifferenceDataFor Smax Tmax W W1 W2
        τS τT p q →
      Section13.hypothesis_13_1_zeroBaseDegreeDataFor Smax Tmax W W1 W2 p q →
      Section13.hypothesis_13_1_conjugateIndexDataFor Smax Tmax W W1 W2 p q →
      Section13.hypothesis_13_1_conjugateBetaTauDataFor Smax Tmax W W1 W2
        P Q τS τT p q →
      Section13.hypothesis_13_1_sourceChoiceData G →
      Section8.theorem_8_8_source_case_b_data W W1 W2 Smax Tmax P Q ∧
      Section8.typePDefinitionData Smax P U W1 W2 ∧
      Section8.typePDefinitionData Tmax Q V W2 W1 ∧
      Section13.nonkernelInducedFamily Smax (P ⊔ U) P Sfam ∧
      Section13.nonkernelInducedFamily Tmax (Q ⊔ V) Q Tfam ∧
      Section13.dadeIsometryRelativeToAZero Smax P Sfam τS ∧
      Section13.dadeIsometryRelativeToAZero Tmax Q Tfam τT ∧
      Section13.hypothesis_13_1_characterNotationData Smax Tmax W W1 W2 p q ∧
        Section13.hypothesis_13_1_dadeDifferenceDataFor Smax Tmax W W1 W2
          τS τT p q ∧
        Section13.hypothesis_13_1_zeroBaseDegreeDataFor Smax Tmax W W1 W2 p q ∧
        Section13.hypothesis_13_1_conjugateIndexDataFor Smax Tmax W W1 W2 p q ∧
        Section13.hypothesis_13_1_conjugateBetaTauDataFor Smax Tmax W W1 W2
          P Q τS τT p q ∧
        Section13.hypothesis_13_1_sourceChoiceData G := by
  intro hDadeDiff hZeroDegree hConjIndex hConjBetaTau hChoice
  have hsourceCase :
      Section8.theorem_8_8_source_case_b_data W W1 W2 Smax Tmax P Q :=
    section8_source_case_b_data_of_case_b_data_core hmin hcase
  rcases hcase with
    ⟨_hprod, _hcyc, hW1ne, hW2ne, _hnorm, _hSmax, _hTmax, _hSF, _hTF,
      _hSnotTypeI, _hTnotTypeI, hSeq, hTeq, hSinf, hTinf, hSW2leSecond,
      hTW1leSecond, _hST, _hCover, _hTypeII, _hSType, _hTType, _haligned⟩
  have hScomp :
      section12ComplementIn Smax (ambientDerivedSubgroup Smax) W1 := by
    refine ⟨CFSG.section15_ambientDerived_le (G := G) (M := Smax), ?_, ?_, ?_⟩
    · rw [hSeq]
      exact le_sup_left
    · calc
        Smax = W1 ⊔ ambientDerivedSubgroup Smax := hSeq
        _ = ambientDerivedSubgroup Smax ⊔ W1 :=
          sup_comm W1 (ambientDerivedSubgroup Smax)
    · simpa [disjoint_iff] using hSinf
  have hTcomp :
      section12ComplementIn Tmax (ambientDerivedSubgroup Tmax) W2 := by
    refine ⟨CFSG.section15_ambientDerived_le (G := G) (M := Tmax), ?_, ?_, ?_⟩
    · rw [hTeq]
      exact le_sup_left
    · calc
        Tmax = W2 ⊔ ambientDerivedSubgroup Tmax := hTeq
        _ = ambientDerivedSubgroup Tmax ⊔ W2 :=
          sup_comm W2 (ambientDerivedSubgroup Tmax)
    · simpa [disjoint_iff] using hTinf
  have hsourceSTypeP :
      Section8.typePDefinitionData Smax P U W1 W2 :=
    section8_typePDefinitionData_of_typePData_core
      hScomp hW1ne hSW2leSecond hSTypeP
  have hsourceTTypeP :
      Section8.typePDefinitionData Tmax Q V W2 W1 :=
    section8_typePDefinitionData_of_typePData_core
      hTcomp hW2ne hTW1leSecond hTTypeP
  exact ⟨hsourceCase, hsourceSTypeP, hsourceTTypeP, hSnonkernel,
    hTnonkernel, hDadeS, hDadeT, hnotation, hDadeDiff, hZeroDegree,
    hConjIndex, hConjBetaTau, hChoice⟩

/-- The source-facing PF `(13.1)` fields still missing after the raw case-B and
setup packages have fixed the final-data witnesses. This is the exact bridge
from the BG-aligned setup data to the source `(13.1)` package. -/
public theorem CFSG.section13_hypothesis_13_1_sourceData_of_caseB_setup_fields
    {G : Type u} [Group G] [Finite G]
    {W W1 W2 Smax Tmax P Q U V C D : Subgroup G}
    {Sfam : Finset (Section1.ClassFunction Smax)}
    {Tfam : Finset (Section1.ClassFunction Tmax)}
    {τS : Section1.ClassFunction Smax →ₗ[ℂ] Section1.ClassFunction G}
    {τT : Section1.ClassFunction Tmax →ₗ[ℂ] Section1.ClassFunction G}
    {p q u v c d : ℕ}
    (_hmin : IsMinCE G)
    (hcase : Section8.theorem_8_8_case_b_data W W1 W2 Smax Tmax P Q)
    (hp : p = Nat.card W2)
    (hq : q = Nat.card W1)
    (hC : C = subgroupCentralizerIn U P)
    (hD : D = subgroupCentralizerIn V Q)
    (hSTypeP : Section8.typePData Smax P U W1 W2)
    (hTTypeP : Section8.typePData Tmax Q V W2 W1)
    (hUcard : Nat.card U = u * c)
    (hVcard : Nat.card V = v * d)
    (hτS : Section5.hypothesis_5_2_b_statement Sfam τS)
    (hτT : Section5.hypothesis_5_2_b_statement Tfam τT)
    (hSnonkernel : Section13.nonkernelInducedFamily Smax (P ⊔ U) P Sfam)
    (hTnonkernel : Section13.nonkernelInducedFamily Tmax (Q ⊔ V) Q Tfam)
    (hDadeS : Section13.dadeIsometryRelativeToAZero Smax P Sfam τS)
    (hDadeT : Section13.dadeIsometryRelativeToAZero Tmax Q Tfam τT)
    (hnotation :
      Section13.hypothesis_13_1_characterNotationData Smax Tmax W W1 W2 p q)
    (hDadeDiff :
      Section13.hypothesis_13_1_dadeDifferenceDataFor Smax Tmax W W1 W2
        τS τT p q)
      (hZeroDegree :
        Section13.hypothesis_13_1_zeroBaseDegreeDataFor Smax Tmax W W1 W2 p q)
      (hConjIndex :
        Section13.hypothesis_13_1_conjugateIndexDataFor Smax Tmax W W1 W2 p q)
      (hConjBetaTau :
        Section13.hypothesis_13_1_conjugateBetaTauDataFor Smax Tmax W W1 W2
          P Q τS τT p q)
        (hChoice : Section13.hypothesis_13_1_sourceChoiceData G)
        (hFourSixS : Section13.typePFourSixTauSourceData Smax P U W1 W2 τS)
        (hFourSixT : Section13.typePFourSixTauSourceData Tmax Q V W2 W1 τT)
      (hc : c = Nat.card C)
      (hd : d = Nat.card D)
      (hmin : IsMinCE G) :
    Section13.hypothesis_13_1_sourceData Smax Tmax W W1 W2 P Q U V C D
      Sfam Tfam τS τT p q u v c d := by
    rcases section13_hypothesis_13_1_sourceFields_of_caseB_setup_core hmin hcase hp hq
        hSTypeP hTTypeP hτS hτT hSnonkernel hTnonkernel hDadeS
        hDadeT hnotation hDadeDiff hZeroDegree hConjIndex hConjBetaTau hChoice with
      ⟨hsourceCase, hsourceSTypeP, hsourceTTypeP, hSnonkernel, hTnonkernel,
        hDadeS, hDadeT, hnotation, hDadeDiff, hZeroDegree, hConjIndex,
        hConjBetaTau, hChoice⟩
    exact ⟨hsourceCase, hsourceSTypeP, hsourceTTypeP, hp, hq, hC, hD, hc, hd,
      hUcard, hVcard, hSnonkernel, hTnonkernel, hDadeS, hDadeT, hnotation,
      hDadeDiff, hZeroDegree, hConjIndex, hConjBetaTau, hChoice, hmin,
      hFourSixS, hFourSixT⟩

/-- Raw case `(8.8)(b)` data plus the explicit Section 13 setup choices package
the final Section 13 data used by PF Section 14. -/
public theorem CFSG.pfSection13CaseBFinalData_of_caseB_setupData
    {G : Type u} [Group G] [Finite G]
    {W W1 W2 Smax Tmax P Q : Subgroup G}
    (hmin : IsMinCE G)
    (hcase : Section8.theorem_8_8_case_b_data W W1 W2 Smax Tmax P Q)
    (hsetup : pfSection13SetupDataForCaseB W W1 W2 Smax Tmax P Q) :
    pfSection13CaseBFinalData G := by
  rcases hsetup with
    ⟨U, V, C, D, Sfam, Tfam, τS, τT, p, q, u, v, c, d,
          hp, hq, hC, hD, hSTypeP, hTTypeP, hUcard, hVcard,
          hτS, hτT, hSnonkernel, hTnonkernel, hDadeS, hDadeT, hnotation,
          hDadeDiff, hZeroDegree, hConjIndex, hConjBetaTau, hChoice,
          hFourSixS, hFourSixT, hc, hd, h14_1⟩
  have hcaseForData := hcase
  rcases hcase with
    ⟨hprod, _hcyc, _hW1ne, _hW2ne, _hnorm, _hSmax, _hTmax,
      _hSF, _hTF, _hSnotTypeI, _hTnotTypeI, _hSeq, _hTeq, _hSinf, _hTinf,
      _hSW2leSecond, _hTW1leSecond, _hST, _hCover, _hTypeII, _hSType, _hTType,
      _hAligned⟩
  have hW : W = W1 ⊔ W2 := hprod.2.2.1
  have h13 : Section13.hypothesis_13_1_data Smax Tmax W W1 W2 P Q U V C D
      Sfam Tfam τS τT p q u v c d := by
    exact ⟨hcaseForData, hSTypeP, hTTypeP, hW, hp, hq, hC, hD, hUcard, hVcard,
      hτS, hτT, hc, hd⟩
  have hsource :
      Section13.hypothesis_13_1_sourceData Smax Tmax W W1 W2 P Q U V C D
        Sfam Tfam τS τT p q u v c d :=
    section13_hypothesis_13_1_sourceData_of_caseB_setup_fields hmin hcaseForData
          hp hq hC hD hSTypeP hTTypeP hUcard hVcard hτS hτT hSnonkernel
          hTnonkernel hDadeS hDadeT hnotation hDadeDiff hZeroDegree hConjIndex
          hConjBetaTau hChoice hFourSixS hFourSixT hc hd hmin
  exact ⟨Smax, Tmax, W, W1, W2, P, Q, U, V, C, D,
    Sfam, Tfam, τS, τT, p, q, u, v, c, d, h13, hsource, h14_1⟩

/-- The compatible source-only PF `(13.1)` tail data for a raw case-B branch.

These fields must be chosen together: a coarse punctured-family and `(5.2)(b)`
map do not by themselves identify the PF13 nonkernel family, the `A₀(M)`-
relative Dade field, or the character notation. -/
public theorem CFSG.pfSection13SourceTailSetupForCaseB_core
    {G : Type u} [Group G] [Finite G]
    {W W1 W2 Smax Tmax P Q U V : Subgroup G}
    (hmin : IsMinCE G)
    (hcase : Section8.theorem_8_8_case_b_data W W1 W2 Smax Tmax P Q)
    (hSTypeP : Section8.typePData Smax P U W1 W2)
    (hTTypeP : Section8.typePData Tmax Q V W2 W1) :
    pfSection13SourceTailSetupForCaseB W W1 W2 Smax Tmax P Q U V := by
  exact Section13.hypothesis_13_1_source_tail_setup_of_case_b_typeP
    hmin hcase hSTypeP hTTypeP

/-- The structural part of the PF13 case-B setup: once the raw-aligned Type-P
data, compatible source-tail package, and cardinal orientation are supplied,
the remaining centralizer and cardinality fields are bookkeeping.

This is not just bookkeeping: the later PF `(13.2)` consumer needs the actual
Frobenius-kernel data, so the subgroups `U` and `V` cannot be chosen
canonically. -/
public theorem CFSG.pfSection13SetupDataForCaseB_of_typePData
    {G : Type u} [Group G] [Finite G]
    {_W W1 W2 Smax Tmax P Q : Subgroup G}
    (hmin : IsMinCE G)
    (hcase : Section8.theorem_8_8_case_b_data _W W1 W2 Smax Tmax P Q)
    (htypeP : pfSection13TypePDataForCaseB _W W1 W2 Smax Tmax P Q)
    (hqp : Nat.card W1 < Nat.card W2) :
    pfSection13SetupDataForCaseB _W W1 W2 Smax Tmax P Q := by
  classical
  rcases htypeP with ⟨U, V, hSTypeP, hTTypeP⟩
  rcases pfSection13SourceTailSetupForCaseB_core hmin hcase hSTypeP hTTypeP with
    ⟨Sfam, Tfam, τS, τT, hτS, hτT, hSnonkernel, hTnonkernel, hDadeS, hDadeT,
      hnotation, hDadeDiff, hZeroDegree, hConjIndex, hConjBetaTau, hChoice,
      hFourSixS, hFourSixT⟩
  let C : Subgroup G := subgroupCentralizerIn U P
  let D : Subgroup G := subgroupCentralizerIn V Q
  have hCleU : C ≤ U := by
    intro x hx
    exact hx.1
  have hDleV : D ≤ V := by
    intro x hx
    exact hx.1
  have hCdivU : Nat.card C ∣ Nat.card U :=
    Subgroup.card_dvd_of_le hCleU
  have hDdivV : Nat.card D ∣ Nat.card V :=
    Subgroup.card_dvd_of_le hDleV
  have hUcard : Nat.card U = (Nat.card U / Nat.card C) * Nat.card C := by
    exact (Nat.div_mul_cancel hCdivU).symm
  have hVcard : Nat.card V = (Nat.card V / Nat.card D) * Nat.card D := by
    exact (Nat.div_mul_cancel hDdivV).symm
  refine ⟨U, V, subgroupCentralizerIn U P, subgroupCentralizerIn V Q,
    Sfam, Tfam, τS, τT, Nat.card W2, Nat.card W1,
    Nat.card U / Nat.card C, Nat.card V / Nat.card D, Nat.card C, Nat.card D,
    rfl, rfl, rfl, rfl, hSTypeP, hTTypeP, ?_, ?_, hτS, hτT, hSnonkernel,
    hTnonkernel, hDadeS, hDadeT, hnotation,
    hDadeDiff, hZeroDegree, hConjIndex, hConjBetaTau, hChoice, hFourSixS,
    hFourSixT, rfl, rfl, ?_⟩
  · exact hUcard
  · exact hVcard
  · simpa [Section14.hypothesis_14_1_statement] using hqp

/-- In the raw PF `(8.8)(b)` case, the two cyclic direct-product factors cannot
have the same cardinality. The final PF13/PF14 route chooses the orientation
after this comparison. -/
public theorem CFSG.caseB_cardW1_ne_cardW2
    {G : Type u} [Group G] [Finite G]
    {W W1 W2 S T SF TF : Subgroup G}
    (hcase : Section8.theorem_8_8_case_b_data W W1 W2 S T SF TF) :
    Nat.card W1 ≠ Nat.card W2 := by
  rcases hcase with ⟨hprod, hcyc, _hW1ne, hW2ne, _⟩
  have hcop := CFSG.Section8.section8_natCard_coprime_of_section12InternalDirectProduct_cyclic hprod hcyc
  intro hEq
  have hW2gt : 1 < Nat.card W2 :=
    (Subgroup.one_lt_card_iff_ne_bot (H := W2)).2 hW2ne
  rw [hEq] at hcop
  exact (Nat.not_coprime_of_dvd_of_dvd hW2gt (dvd_refl _) (dvd_refl _)) hcop


/-- BG Section 16 supplies the final local-analysis alternative for a minimal
counterexample. -/
public theorem CFSG.bg16_final_alternative_of_isMinCE
    {G : Type u} [Group G] [Finite G]
    (hmin : IsMinCE G) :
    bg16AllMaximalTypeI G ∨ bg16CaseBData G := by
  let : IsMinCE G := hmin
  simpa [bg16AllMaximalTypeI, bg16CaseBData, Section8.theorem_8_8_case_b_data]
    using (theorem_16_I (G := G)).2


/-- Once source Type-P data has been reduced to `M_F = M_sigma`, the
complement and normality fields in the candidate `KUData` package with
`K = W1` are formal consequences of the recorded source complements. -/
public theorem CFSG.source_typeP_W1_KUData_structural_fields
    {G : Type u} [Group G] [Finite G]
    {M MF U W1 W2 : Subgroup G}
    (hMFeq : MF = section10Msigma M)
    (hsourceP : Section8.typePDefinitionData M MF U W1 W2) :
    section12ComplementIn M W1 (U ⊔ section10Msigma M) ∧
      section12ComplementIn M (section10Msigma M) (W1 ⊔ U) ∧
      section10NormalIn (U ⊔ section10Msigma M) M ∧
      section10NormalIn U (W1 ⊔ U) := by
  rcases hsourceP with
    ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1Hall, hMcomp, _hUleD,
      _hUnil, hW1norm, hDercomp, _hMFnotcyc, _hSecond, _hFit,
      _hFitDer, _hW2leInf, _hW2cyc, _hW2ne, _hCent, _hNorm⟩
  have hD_eq : ambientDerivedSubgroup M = MF ⊔ U := hDercomp.2.2.1
  have hD_eq_sigma : ambientDerivedSubgroup M = section10Msigma M ⊔ U := by
    simpa [hMFeq] using hD_eq
  have hD_eq_USigma : ambientDerivedSubgroup M = U ⊔ section10Msigma M := by
    calc
      ambientDerivedSubgroup M = MF ⊔ U := hD_eq
      _ = section10Msigma M ⊔ U := by rw [hMFeq]
      _ = U ⊔ section10Msigma M := sup_comm (section10Msigma M) U
  rcases hMcomp with ⟨hDM, hW1M, hM_eq, hD_W1_disj⟩
  rcases hDercomp with ⟨hMFD, hUD, _hD_eq', hMF_U_disj⟩
  have hSigmaM : section10Msigma M ≤ M := by
    intro x hx
    exact hDM (by simpa [hMFeq] using hMFD (by simpa [hMFeq] using hx))
  have hW1U_M : W1 ⊔ U ≤ M :=
    sup_le hW1M (hUD.trans hDM)
  have hW1_norm_U : W1 ≤ Subgroup.normalizer (U : Set G) := by
    intro w hw
    exact (mem_subgroupNormalizerIn.mp (hW1norm hw)).1
  have hcompW1USigma : section12ComplementIn M W1 (U ⊔ section10Msigma M) := by
    refine ⟨hW1M, ?_, ?_, ?_⟩
    · rw [← hD_eq_USigma]
      exact hDM
    · calc
        M = ambientDerivedSubgroup M ⊔ W1 := hM_eq
        _ = W1 ⊔ ambientDerivedSubgroup M := sup_comm (ambientDerivedSubgroup M) W1
        _ = W1 ⊔ (U ⊔ section10Msigma M) := by rw [← hD_eq_USigma]
    · rw [← hD_eq_USigma]
      exact hD_W1_disj.symm
  have hcompSigmaW1U : section12ComplementIn M (section10Msigma M) (W1 ⊔ U) := by
    refine ⟨hSigmaM, hW1U_M, ?_, ?_⟩
    · calc
        M = ambientDerivedSubgroup M ⊔ W1 := hM_eq
        _ = (section10Msigma M ⊔ U) ⊔ W1 := by rw [hD_eq_sigma]
        _ = section10Msigma M ⊔ (W1 ⊔ U) := by
          simp [sup_comm, sup_left_comm]
    · rw [Subgroup.disjoint_def]
      intro x hxSigma hxW1U
      have hW1U_mul :
          ((W1 ⊔ U : Subgroup G) : Set G) = (W1 : Set G) * (U : Set G) := by
        exact Subgroup.coe_mul_of_left_le_normalizer_right
          (H := W1) (N := U) hW1_norm_U
      have hxW1Uset : x ∈ ((W1 ⊔ U : Subgroup G) : Set G) := hxW1U
      rw [hW1U_mul, Set.mem_mul] at hxW1Uset
      rcases hxW1Uset with ⟨w, hwW1, u, huU, hwu⟩
      have hxD : x ∈ ambientDerivedSubgroup M := by
        simpa [hMFeq] using hMFD (by simpa [hMFeq] using hxSigma)
      have hwD : w ∈ ambientDerivedSubgroup M := by
        have hw_eq : w = x * u⁻¹ := by
          rw [← hwu]
          simp [mul_assoc]
        rw [hw_eq]
        exact (ambientDerivedSubgroup M).mul_mem hxD (hUD (U.inv_mem huU))
      have hw_bot : w ∈ (⊥ : Subgroup G) :=
        Subgroup.disjoint_def.mp hD_W1_disj hwD hwW1
      have hw_one : w = 1 := by
        simpa using hw_bot
      have hxU : x ∈ U := by
        have hx_eq : x = u := by
          simpa [hw_one] using hwu.symm
        simpa [hx_eq] using huU
      have hxMF : x ∈ MF := by
        simpa [hMFeq] using hxSigma
      exact Subgroup.disjoint_def.mp hMF_U_disj hxMF hxU
  have hUSigmaNormal : section10NormalIn (U ⊔ section10Msigma M) M := by
    have hnormD : section10NormalIn (ambientDerivedSubgroup M) M :=
      section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)
    simpa [← hD_eq_USigma] using hnormD
  have hUnormal : section10NormalIn U (W1 ⊔ U) := by
    refine ⟨le_sup_right, ?_⟩
    simpa using
      (Subgroup.normal_subgroupOf_sup_of_le_normalizer
        (H := W1) (N := U) hW1_norm_U)
  exact ⟨hcompW1USigma, hcompSigmaW1U, hUSigmaNormal, hUnormal⟩

/-- Once `W1` is known to be the Hall `kappa(M)` subgroup, the source
complement decompositions force the same source `U` to be Hall away from
`kappa(M) ∪ sigma(M)`.

The proof first views `E = W1 ⊔ U` as the sigma-complement in `M`; then `U`
is the normal complement to the Hall `kappa(M)` subgroup inside `E`. -/
public theorem CFSG.source_typeP_U_hall_from_W1_kappa_hall
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    {M MF U W1 W2 : Subgroup G}
    (hM : M ∈ section9MaximalSubgroups G)
    (hMFeq : MF = section10Msigma M)
    (hsourceP : Section8.typePDefinitionData M MF U W1 W2)
    (hW1Hallκ : section12HallSubgroupIn (section14KappaPrimes M) W1 M) :
    section12HallSubgroupIn ((section14KappaPrimes M ∪ section10SigmaPrimes M)ᶜ)
      U M := by
  classical
  let E : Subgroup G := W1 ⊔ U
  rcases source_typeP_W1_KUData_structural_fields hMFeq hsourceP with
    ⟨hcompW1USigma, hcompSigmaW1U, _hUSigmaNormal, hUnormal⟩
  have hEM : E ≤ M := by
    simpa [E] using hcompSigmaW1U.2.1
  have hUE : U ≤ E := by
    intro x hx
    exact (show x ∈ W1 ⊔ U from (le_sup_right : U ≤ W1 ⊔ U) hx)
  have hW1E : W1 ≤ E := by
    intro x hx
    exact (show x ∈ W1 ⊔ U from (le_sup_left : W1 ≤ W1 ⊔ U) hx)
  have hW1HallE : section12HallSubgroupIn (section14KappaPrimes M) W1 E :=
    Section8.sourceTypeP_hallSubgroupIn_of_le_overgroup hW1Hallκ hW1E hEM
  have hW1Udisj : Disjoint W1 U := by
    rw [Subgroup.disjoint_def]
    intro x hxW1 hxU
    exact Subgroup.disjoint_def.mp hcompW1USigma.2.2.2 hxW1
      (show x ∈ U ⊔ section10Msigma M from
        (le_sup_left : U ≤ U ⊔ section10Msigma M) hxU)
  have hcompW1U : section12ComplementIn E W1 U := by
    refine ⟨hW1E, hUE, ?_, hW1Udisj⟩
    simp [E]
  have hUnormalE : section10NormalIn U E := by
    simpa [E] using hUnormal
  have hUHallE : section12HallSubgroupIn (section14KappaPrimes M)ᶜ U E :=
    Section8.sourceTypeP_right_isHall_compl_of_left_hall
      hcompW1U hUnormalE hW1HallE
  have hEHallM : section12HallSubgroupIn (section10SigmaPrimes M)ᶜ E M := by
    refine ⟨hEM, ?_⟩
    simpa [E] using
      (section12_msigma_complement_isHall_sigma_compl (G := G) hM hcompSigmaW1U)
  have hUM : U ≤ M := hUE.trans hEM
  refine ⟨hUM, ?_⟩
  refine isHallSubgroup_of (G := M)
    (π := ((section14KappaPrimes M ∪ section10SigmaPrimes M)ᶜ))
    (H := U.subgroupOf M) ?_ ?_
  · intro p hpUsub
    have hcardUM : Nat.card (U.subgroupOf M) = Nat.card U :=
      CFSG.rankThree_card_subgroupOf_eq U M hUM
    have hpU : p.val ∣ Nat.card U := by
      simpa [hcardUM] using hpUsub
    have hcardUE : Nat.card (U.subgroupOf E) = Nat.card U :=
      CFSG.rankThree_card_subgroupOf_eq U E hUE
    have hpUE : p.val ∣ Nat.card (U.subgroupOf E) := by
      simpa [hcardUE] using hpU
    have hpκc : p ∈ (section14KappaPrimes M)ᶜ :=
      hUHallE.2.p_in_pi_of_p_dvd_card p hpUE
    have hpE : p.val ∣ Nat.card E := hpU.trans (Subgroup.card_dvd_of_le hUE)
    have hcardEM : Nat.card (E.subgroupOf M) = Nat.card E :=
      CFSG.rankThree_card_subgroupOf_eq E M hEM
    have hpEM : p.val ∣ Nat.card (E.subgroupOf M) := by
      simpa [hcardEM] using hpE
    have hpσc : p ∈ (section10SigmaPrimes M)ᶜ :=
      hEHallM.2.p_in_pi_of_p_dvd_card p hpEM
    rw [Set.mem_compl_iff, Set.mem_union]
    intro hpκσ
    exact hpκσ.elim hpκc hpσc
  · intro p hpπ hpidx
    have hpκc : p ∈ (section14KappaPrimes M)ᶜ := by
      rw [Set.mem_compl_iff]
      intro hpκ
      exact hpπ (Or.inl hpκ)
    have hpσc : p ∈ (section10SigmaPrimes M)ᶜ := by
      rw [Set.mem_compl_iff]
      intro hpσ
      exact hpπ (Or.inr hpσ)
    change p.val ∣ U.relIndex M at hpidx
    have hmul : U.relIndex E * E.relIndex M = U.relIndex M :=
      Subgroup.relIndex_mul_relIndex U E M hUE hEM
    have hprod : p.val ∣ U.relIndex E * E.relIndex M := by
      simpa [hmul] using hpidx
    rcases p.2.dvd_mul.mp hprod with hpidxUE | hpidxEM
    · exact (hUHallE.2.p_in_pi_of_p_dvd_index p
        (by simpa [Subgroup.relIndex] using hpidxUE)) hpκc
    · exact (hEHallM.2.p_in_pi_of_p_dvd_index p
        (by simpa [Subgroup.relIndex] using hpidxEM)) hpσc


/-- The all-Type-I branch in the BG Section 16 alternative cannot occur for a
minimal counterexample. This is the precise remaining branch-exclusion input;
the case-B data then follows from the proved BG16 alternative. -/
public theorem CFSG.not_bg16AllMaximalTypeI_of_isMinCE
    {G : Type u} [Group G] [Finite G] :
    IsMinCE G → bg16AllMaximalTypeI G → False := by
  intro hmin hAll
  let : IsMinCE G := hmin
  exact Section12.theorem_12_17_all_typeI_contradiction hmin (by
    intro M hM
    rcases hAll M hM with ⟨MF, hMF, hTypeI⟩
    exact ⟨MF, hMF, hTypeI,
      Section8.theorem_8_8_typeI_to_source (G := G) hM hMF hTypeI⟩)


/-- The bridge converts the BG Section 16 alternative into PF Section 14 final
data. -/
public theorem CFSG.pfSection14FinalData_of_bg16_alternative
    {G : Type u} [Group G] [Finite G]
    (hbridge : pfSection14FinalDataBridge G)
    (hmin : IsMinCE G)
    (halt : bg16AllMaximalTypeI G ∨ bg16CaseBData G) :
    pfSection14FinalData G := by
  rcases hbridge hmin with ⟨hAllTypeI, hCaseB⟩
  rcases halt with hAllTypeI' | hCaseB'
  · exact False.elim (hAllTypeI hAllTypeI')
  · exact hCaseB hCaseB'

/-- A minimal counterexample supplies PF Section 14 final data once the explicit
local-analysis bridge is available. -/
public theorem CFSG.pfSection14FinalData_of_isMinCE_of_bridge
    {G : Type u} [Group G] [Finite G]
    (hbridge : pfSection14FinalDataBridge G)
    (hmin : IsMinCE G) :
    pfSection14FinalData G :=
  pfSection14FinalData_of_bg16_alternative hbridge hmin
    (bg16_final_alternative_of_isMinCE hmin)


/-- The PF Section 14 final data rules out a minimal counterexample. -/
public theorem CFSG.not_isMinCE_of_pfSection14FinalData
    {G : Type u} [Group G] [Finite G]
    (hdata : pfSection14FinalData G) :
    ¬ IsMinCE G := by
  intro _hmin
  rcases hdata with
    ⟨Smax, Tmax, W, W1, W2, P, Q, U, V, C, D,
      Sfam, Tfam, τS, τT, p, q, u, v, c, d, _h13, hsource, h14, h14_1⟩
  have hqp : q < p := by
    simpa [Section14.hypothesis_14_1_statement] using h14_1
  have hctx :
      Section14.hypothesis_14_context_data Smax Tmax W W1 W2 P Q U V C D
        Sfam Tfam τS τT p q u v c d := ⟨hsource, hqp⟩
  exact Section14.theorem_14_conclusion Smax Tmax W W1 W2 P Q U V C D
    Sfam Tfam τS τT p q u v c d hctx (h14 hctx)

/-- The standard reduction from a counterexample to the odd order theorem to a
minimal counterexample. -/
public theorem CFSG.minimalCounterexampleReduction_theorem :
    minimalCounterexampleReduction.{u} := by
  classical
  intro hnotTheorem
  let Bad : ℕ → Prop := fun n =>
    ∃ (G : Type u), ∃ (_ : Group G), ∃ (_ : Finite G),
      Nat.card G = n ∧ Odd (Nat.card G) ∧ ¬ Group.IsSolvable G
  have hBadExists : ∃ n, Bad n := by
    dsimp [oddOrderTheorem] at hnotTheorem
    push Not at hnotTheorem
    rcases hnotTheorem with ⟨G, hG, hfin, hodd, hnotSolv⟩
    exact ⟨Nat.card G, G, hG, hfin, rfl, hodd, hnotSolv⟩
  let n := Nat.find hBadExists
  rcases Nat.find_spec hBadExists with ⟨G, hG, hfin, hcardG, hoddG, hnotSolvG⟩
  let : Group G := hG
  let : Finite G := hfin
  have hminimal : ∀ {H : Type u} [Group H] [Finite H],
      Nat.card H < Nat.card G → Odd (Nat.card H) → Group.IsSolvable H := by
    intro H hHgroup hHfin hlt hoddH
    by_contra hnotH
    have hBadH : Bad (Nat.card H) := ⟨H, hHgroup, hHfin, rfl, hoddH, hnotH⟩
    have hn_le_H : n ≤ Nat.card H := Nat.find_min' hBadExists hBadH
    have hlt' : Nat.card H < n := by
      simpa [n, hcardG] using hlt
    exact (Nat.not_lt_of_ge hn_le_H) hlt'
  have hproper_solvable : ∀ (H : Subgroup G), H < ⊤ → Group.IsSolvable H := by
    intro H hHlt
    have hcard_lt : Nat.card H < Nat.card G := by
      simpa using natCard_lt_of_subgroup_lt hHlt
    exact hminimal hcard_lt
      (Odd.of_dvd_nat hoddG (Subgroup.card_subgroup_dvd_card H))
  have hnontrivial : Nontrivial G := by
    by_contra hnt
    have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
    exact hnotSolvG (inferInstance : Group.IsSolvable G)
  have hsimple : IsSimpleGroup G := by
    let : Nontrivial G := hnontrivial
    refine ⟨?_⟩
    intro N hNnormal
    by_cases hNbot : N = ⊥
    · exact Or.inl hNbot
    · by_cases hNtop : N = ⊤
      · exact Or.inr hNtop
      · exfalso
        let : N.Normal := hNnormal
        have hNsolv : Group.IsSolvable N := by
          have hNlt : N < ⊤ := lt_top_iff_ne_top.2 hNtop
          exact hproper_solvable N hNlt
        have hQsolv : Group.IsSolvable (G ⧸ N) := by
          have hQlt : Nat.card (G ⧸ N) < Nat.card G :=
            CFSG.normal_quotient_card_strict N hNbot
          have hQodd : Odd (Nat.card (G ⧸ N)) :=
            Odd.of_dvd_nat hoddG (Subgroup.card_quotient_dvd_card (s := N))
          exact hminimal hQlt hQodd
        exact hnotSolvG (Group.isSolvable_of_subgroup_quotient N)
  exact ⟨G, hG, hfin, IsMinCE.mk hoddG hsimple hnotSolvG hproper_solvable⟩


/-- The raw case `(8.8)(b)` cyclic factors admit a strict orientation. The
ordered PF13/PF14 route chooses the smaller one as `W1`. -/
public theorem CFSG.caseB_cardW1_lt_or_cardW2_lt_of_bg16CaseB
    {G : Type u} [Group G] [Finite G] :
    IsMinCE G →
      ∀ {W W1 W2 Smax Tmax P Q : Subgroup G},
        Section8.theorem_8_8_case_b_data W W1 W2 Smax Tmax P Q →
          Nat.card W1 < Nat.card W2 ∨ Nat.card W2 < Nat.card W1 := by
  intro _hmin W W1 W2 Smax Tmax P Q hcase
  have hne : Nat.card W1 ≠ Nat.card W2 := caseB_cardW1_ne_cardW2 hcase
  omega

/-- The raw case `(8.8)(b)` data determine the Type-P common-complement
witnesses aligned with the ordered final factors. This is the exact
source-shape bridge behind the final PF13 setup choices. -/
public theorem CFSG.pfSection13TypePDataForCaseB_of_bg16CaseB_of_card_lt
    {G : Type u} [Group G] [Finite G] :
    IsMinCE G →
      ∀ {W W1 W2 Smax Tmax P Q : Subgroup G},
        Section8.theorem_8_8_case_b_data W W1 W2 Smax Tmax P Q →
          Nat.card W1 < Nat.card W2 →
          pfSection13TypePDataForCaseB W W1 W2 Smax Tmax P Q := by
  intro _hmin W W1 W2 Smax Tmax P Q hcase _hlt
  rcases hcase with
    ⟨_hprod, _hcyc, _hW1ne, _hW2ne, _hnorm, _hSmax, _hTmax,
      hSF, hTF, _hSnotTypeI, _hTnotTypeI, _hSeq, _hTeq, _hSinf, _hTinf,
      _hSW2leSecond, _hTW1leSecond, _hST, _hCover, _hTypeII, _hSType, _hTType,
      hAligned⟩
  rcases hAligned with ⟨U, V, hSCommon, hTCommon⟩
  exact ⟨U, V, ⟨hSF, hSCommon⟩, ⟨hTF, hTCommon⟩⟩

/-- The final-theorem-facing Section 13 setup choices attached to a case
`(8.8)(b)` branch after choosing the cardinal orientation. -/
public theorem CFSG.pfSection13SetupDataForCaseB_of_bg16CaseB_of_card_lt
    {G : Type u} [Group G] [Finite G] :
    IsMinCE G →
      ∀ {W W1 W2 Smax Tmax P Q : Subgroup G},
        Section8.theorem_8_8_case_b_data W W1 W2 Smax Tmax P Q →
          Nat.card W1 < Nat.card W2 →
          pfSection13SetupDataForCaseB W W1 W2 Smax Tmax P Q := by
  intro hmin W W1 W2 Smax Tmax P Q hcase hlt
  exact pfSection13SetupDataForCaseB_of_typePData
    hmin
    hcase
    (pfSection13TypePDataForCaseB_of_bg16CaseB_of_card_lt hmin hcase hlt)
    hlt

/-- BG Section 16 case `(8.8)(b)` supplies the PF Section 13 setup data
needed for the final Section 14 application. -/
public theorem CFSG.pfSection13CaseBFinalData_of_bg16CaseB
    {G : Type u} [Group G] [Finite G] :
    IsMinCE G → bg16CaseBData G → pfSection13CaseBFinalData G := by
  intro hmin hcaseB
  rcases hcaseB with ⟨W, W1, W2, Smax, Tmax, P, Q, hcase⟩
  rcases caseB_cardW1_lt_or_cardW2_lt_of_bg16CaseB hmin hcase with hlt | hgt
  · exact pfSection13CaseBFinalData_of_caseB_setupData hmin hcase
      (pfSection13SetupDataForCaseB_of_bg16CaseB_of_card_lt hmin hcase hlt)
  · have hcase' :
        Section8.theorem_8_8_case_b_data W W2 W1 Tmax Smax Q P :=
      Section13.hypothesis_13_1_case_b_data_swap hcase
    exact pfSection13CaseBFinalData_of_caseB_setupData hmin hcase'
      (pfSection13SetupDataForCaseB_of_bg16CaseB_of_card_lt hmin hcase' hgt)

/-- PF Section 14 theorem `(14.2)` applies to the final Section 13 data. -/
public theorem CFSG.pfSection14StatementBridge_theorem_of_isMinCE
    {G : Type u} [Group G] [Finite G]
    (hmin : IsMinCE G) :
    pfSection14StatementBridge G := by
  let : IsMinCE G := hmin
  intro Smax Tmax W W1 W2 P Q U V C D Sfam Tfam τS τT p q u v c d
    _h13 _h14_1 hctx
  exact Section14.theorem_14_2_from_minCE (G := G)
    Smax Tmax W W1 W2 P Q U V C D Sfam Tfam τS τT p q u v c d hctx


/-- In the non-Type-I branch of BG Section 16, the PF Section 13/14 setup and
the Appendix C condition `(B)` bridge are available. -/
public theorem CFSG.pfSection14FinalData_of_bg16CaseB
    {G : Type u} [Group G] [Finite G] :
    IsMinCE G → bg16CaseBData G → pfSection14FinalData G := by
  intro hmin hcaseB
  exact pfSection14FinalData_of_pfSection13CaseBFinalData
    (pfSection13CaseBFinalData_of_bg16CaseB hmin hcaseB)
    (pfSection14StatementBridge_theorem_of_isMinCE hmin)

/-- The remaining local-analysis-to-PF bridge, assembled from the two explicit
branch bridges. -/
public theorem CFSG.pfSection14FinalDataBridge_theorem
    {G : Type u} [Group G] [Finite G] :
    pfSection14FinalDataBridge G := by
  intro hmin
  exact ⟨not_bg16AllMaximalTypeI_of_isMinCE hmin,
    pfSection14FinalData_of_bg16CaseB hmin⟩


/-- The odd order theorem follows once every minimal counterexample supplies the
PF Section 14 final data. -/
public theorem CFSG.odd_order_theorem_of_minimalCounterexampleReduction
    (hreduction : minimalCounterexampleReduction.{u})
    (hpf14 : ∀ {G : Type u} [Group G] [Finite G],
      IsMinCE G → pfSection14FinalData G) :
    oddOrderTheorem.{u} := by
  by_contra hnot
  rcases hreduction hnot with ⟨G, hG, hfin, hmin⟩
  let : Group G := hG
  let : Finite G := hfin
  exact not_isMinCE_of_pfSection14FinalData (hpf14 hmin) hmin

/-- The odd order theorem follows from the explicit final local-analysis bridge. -/
public theorem CFSG.odd_order_theorem_of_pfSection14FinalDataBridge
    (hbridge : ∀ {G : Type u} [Group G] [Finite G],
      pfSection14FinalDataBridge G) :
    oddOrderTheorem.{u} :=
  odd_order_theorem_of_minimalCounterexampleReduction
    minimalCounterexampleReduction_theorem
    (fun {G} [Group G] [Finite G] hmin =>
      pfSection14FinalData_of_isMinCE_of_bridge (hbridge (G := G)) hmin)

/-- The Feit-Thompson odd order theorem. -/
public theorem CFSG.odd_order_theorem : ∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G :=
  odd_order_theorem_of_pfSection14FinalDataBridge
    (fun {G} [Group G] [Finite G] =>
      pfSection14FinalDataBridge_theorem (G := G))

end

namespace CFSG.BenderSuzuki
universe u
open CFSG
open scoped Pointwise

/-- If a subgroup `A` of order two normalizes an odd-order subgroup `R`, then
`R` is the product of its action commutator with its `A`-centralizer.

Solvability of `R` is supplied by the Feit--Thompson odd-order theorem; the
fixed-point/commutator decomposition is the standard coprime-action theorem.
-/
public theorem odd_subgroup_eq_commutator_mul_centralizer
    {X : Type u} [Group X] [Finite X]
    (R A : Subgroup X)
    (hA_norm_R : A ≤ Subgroup.normalizer (R : Set X))
    (hAcard : Nat.card A = 2) (hRodd : Odd (Nat.card R)) :
    (R : Set X) =
      (⁅R, A⁆ : Subgroup X) *
        ((R ⊓ Subgroup.centralizer (A : Set X) : Subgroup X) : Set X) := by
  let : Subgroup.Normalizes A R := ⟨hA_norm_R⟩
  let Cfix : Subgroup R := fixedPointSubgroup A R
  let Ccomm : Subgroup R := commutatorAction (A := A) (G := R)
  have hcop : Nat.Coprime (Nat.card A) (Nat.card R) := by
    rw [hAcard]
    exact hRodd.coprime_two_left
  have hsup : Cfix ⊔ Ccomm = ⊤ :=
    fixedPointSubgroup_sup_commutatorAction_eq_top_of_solvable_coprime
      (odd_order_theorem R hRodd) hcop
  have hcommMap : Ccomm.map R.subtype = ⁅R, A⁆ :=
    commutatorAction_subgroup_conj_map_eq_commutator R A hA_norm_R
  have hfixEq :
      Cfix =
        ((R ⊓ Subgroup.centralizer (A : Set X)).subgroupOf R) := by
    simpa [subgroupCentralizerIn] using
      fixedPointSubgroup_subgroup_conj_eq_subgroupCentralizerIn
        R A hA_norm_R
  have : Ccomm.Normal :=
    (commutatorAction_normal_and_invariant (A := A) (G := R)).1
  apply Set.Subset.antisymm
  · intro x hxR
    let xR : R := ⟨x, hxR⟩
    have hxTop : xR ∈ Ccomm ⊔ Cfix := by
      rw [sup_comm, hsup]
      exact Subgroup.mem_top xR
    rcases (Subgroup.mem_sup_of_normal_left.mp hxTop) with
      ⟨k, hk, c, hc, hkc⟩
    rw [Set.mem_mul]
    refine ⟨(k : X), ?_, (c : X), ?_, ?_⟩
    · rw [← hcommMap]
      exact ⟨k, hk, rfl⟩
    · rw [hfixEq] at hc
      exact hc
    · exact congrArg Subtype.val hkc
  · intro x hx
    rw [Set.mem_mul] at hx
    rcases hx with ⟨k, hk, c, hc, rfl⟩
    have hkR : k ∈ R := by
      rw [← hcommMap] at hk
      exact Subgroup.map_subtype_le Ccomm hk
    exact R.mul_mem hkR hc.1

end CFSG.BenderSuzuki
