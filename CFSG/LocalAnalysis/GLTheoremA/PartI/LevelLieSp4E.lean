module

public import CFSG.LocalAnalysis.GLTheoremA.PartI.LevelLieSp4EFrame
public import CFSG.LocalAnalysis.GLTheoremA.PartI.LevelLie
public import CFSG.LocalAnalysis.SeitzReduction.SymplecticPilotCentralizerB1
import CFSG.LocalAnalysis.GLTheoremA.S6.AltSetup
import CFSG.LocalAnalysis.GLTheoremA.S4.Lemma49i
public import CFSG.LocalAnalysis.GLTheoremA.S4.FullCover.MultLie
import CFSG.Mathlib.Algebra.Group.Equiv.Defs
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Open.StatedAPI CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
  CFSG.Assembly.LowTwoRank CFSG.Adapters.RankTwoModelTransports LevelLieSp4E
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)
open scoped commutatorElement

@[expose] def KDLieRowSp4EightField : Prop :=
  ∀ (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.B 2 q).Valid), q.card = 8 →
    ∀ α : MulAut (TauCeti.CFSGIndex.lie ⟨.B 2 q, hv⟩).Group, α ^ 3 = 1 →
      α ∉ (MulAut.conj : (TauCeti.CFSGIndex.lie ⟨.B 2 q, hv⟩).Group →* _).range →
      ∀ I : Subgroup (TauCeti.CFSGIndex.lie ⟨.B 2 q, hv⟩).Group,
        GLAPComponent 3 (fixSubgroup α) I → kLevel 3 (PSimple 3 I) ≤ 2

@[expose] def KDLieRowSp4EightFreeBlock : Prop :=
  ∀ A : ↥(StatedSp 2 (GaloisField 2 3)), A ^ 3 = 1 → Pm (mat A) = 0 →
    ∀ I : Subgroup ↥(StatedSp 2 (GaloisField 2 3)),
      GLAPComponent 3 (Subgroup.centralizer ({A} : Set ↥(StatedSp 2 (GaloisField 2 3)))) I →
        kLevel 3 (PSimple 3 I) ≤ 2

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.LevelLieSp4E

open CFSG.Open CFSG.Open.StatedAPI CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
  CFSG.Assembly.LowTwoRank CFSG.Adapters.RankTwoModelTransports
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)
open scoped commutatorElement

theorem not_comm_H : ¬ IsMulCommutative ↥(StatedSp 2 (GaloisField 2 3)) := by
  intro h
  apply not_comm_D0 (K := GaloisField 2 3)
  exact ⟨⟨fun a b => Subtype.ext (h.is_comm.comm (a : ↥(StatedSp 2 (GaloisField 2 3))) b)⟩⟩


theorem bridge_B2 (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.B 2 q).Valid)
    (hq : q.card = 8) :
    Nonempty ((TauCeti.CFSGIndex.lie ⟨TauCeti.LieTypeIndex.B 2 q, hv⟩).Group ≃*
      ↥(StatedSp 2 (GaloisField 2 3))) := by
  obtain ⟨h1, h2⟩ := primePower_eq_of_card_pow Nat.prime_two (s := 3) (by norm_num)
    (hq.trans (by norm_num))
  rcases CFSG.Models.lieModel_B 2 q hv (MulEquiv.refl _) with hm | hm
  · rw [h1, h2] at hm
    obtain ⟨-, K, _, _, hK, ⟨e'⟩⟩ := hm.statedClassicalModel (by decide)
    have : Fintype K := Fintype.ofFinite K
    have : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    have : CharP K 2 := k328r7f_charP K (by rw [← Nat.card_eq_fintype_card, hK]; norm_num)
    have hcard : Fintype.card K = Fintype.card (GaloisField 2 3) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK,
        GaloisField.card 2 3 (by norm_num)]
    let φ : K ≃+* GaloisField 2 3 := FiniteField.ringEquivOfCardEq hcard
    let eP : StatedProj (StatedSp 2 K) ≃* ↥(StatedSp 2 (GaloisField 2 3)) :=
      (QuotientGroup.quotientMulEquivOfEq (statedScalars_subgroupOf_statedSp_eq_bot (n := 2) (K := K))).trans
        (QuotientGroup.quotientBot.trans
          ((MulEquiv.subgroupMap (glCongr (ι := Fin 2 ⊕ Fin 2) φ) (StatedSp 2 K)).trans
            (MulEquiv.subgroupCongr (glCongr_statedSp φ 2))))
    exact ⟨e'.trans eP⟩
  · exact absurd (show 3 ≤ 2 from hm.admissible.2.2.1) (by norm_num)


theorem eq_one_of_Pm_eq_one {K : Type} [Field K] [CharP K 2] {A : ↥(StatedSp 2 K)}
    (hP : Pm (mat A) = 1) : A = 1 := by
  have h1 : mat A * mat A + mat A = 0 := by
    have h := hP
    unfold Pm at h
    have := congrArg (fun M : Matrix Ix Ix K => M - 1) h
    simpa using this
  have h2 : mat A * (mat A + 1) = 0 := by
    rw [mul_add, mul_one]
    exact h1
  have hinv : (((A⁻¹ : ↥(StatedSp 2 K)) : GL Ix K) : Matrix Ix Ix K) * mat A = 1 := by
    simp [mat]
  have h3 : mat A + 1 = 0 := by
    calc mat A + 1 = (((A⁻¹ : ↥(StatedSp 2 K)) : GL Ix K) : Matrix Ix Ix K) * (mat A * (mat A + 1)) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = 0 := by rw [h2, mul_zero]
  have h4 : mat A = 1 := by
    have h5 : mat A = -1 := eq_neg_of_add_eq_zero_left h3
    rw [h5, CharTwo.neg_eq]
  apply Subtype.ext
  apply Units.ext
  exact h4

theorem Pm_ne_one_of_ne_one {K : Type} [Field K] [CharP K 2] {A : ↥(StatedSp 2 K)} (hA1 : A ≠ 1) :
    Pm (mat A) ≠ 1 :=
  fun hP => hA1 (eq_one_of_Pm_eq_one hP)

theorem isSimple_H : IsSimpleGroup ↥(StatedSp 2 (GaloisField 2 3)) := by
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  have h4 : 4 ≤ Nat.card (GaloisField 2 3) := by
    rw [GaloisField.card 2 3 (by norm_num)]
    norm_num
  exact CFSG.SeitzReduction.SymplecticPilot.isSimpleGroup_statedSp h4 (by norm_num)

theorem downLe_of_parts {S : Type} [Group S] (e : S ≃* ↥(StatedSp 2 (GaloisField 2 3)))
    (hB : KDLieRowSp4EightFreeBlock) (hS : catalogIs S (k2 3))
    (hout : ∀ α : MulAut S, α ^ 3 = 1 → α ∉ (MulAut.conj : S →* MulAut S).range →
      ∀ I : Subgroup S, GLAPComponent 3 (fixSubgroup α) I → kLevel 3 (PSimple 3 I) ≤ 2) :
    DownLe 3 2 S := by
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  have hK : Nat.card (GaloisField 2 3) = 8 := by
    rw [GaloisField.card 2 3 (by norm_num)]
    norm_num
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card]
    exact hK
  have : Finite S := Finite.of_equiv _ e.symm.toEquiv
  have : IsSimpleGroup ↥(StatedSp 2 (GaloisField 2 3)) := isSimple_H
  have : IsSimpleGroup S := e.isSimpleGroup
  have hnc : ¬ IsMulCommutative S := not_comm_of_mulEquiv e not_comm_H
  have hZ : Subgroup.center S = ⊥ := center_eq_bot_of_simple_nonabelian' hnc
  have h3S : 3 ∣ Nat.card S := by
    rw [Nat.card_congr e.toEquiv]
    have h := Subgroup.card_subgroup_dvd_card (D0 (GaloisField 2 3))
    rw [card_D0 hK] at h
    exact (by norm_num : 3 ∣ 504).trans h
  intro α hα I hI
  by_cases hin : α ∈ (MulAut.conj : S →* MulAut S).range
  · obtain ⟨s, rfl⟩ := hin
    rw [u42_fix_conj] at hI
    have hs3 : s ^ 3 = 1 := by
      apply eq_one_of_conj_eq_one' hZ
      rw [map_pow]
      exact hα
    by_cases hs1 : s = 1
    · subst hs1
      have htop : Subgroup.centralizer ({(1 : S)} : Set S) = ⊤ := by
        apply (Subgroup.eq_top_iff' _).2
        intro x
        rw [Subgroup.mem_centralizer_singleton_iff]
        simp
      rw [htop] at hI
      have hIt : I = ⊤ := by
        rcases CFSG.Open.IsSubnormal.eq_bot_or_top hI.2.1 with h | h
        · exact absurd h (glaPComponent_ne_bot' hI)
        · exact h
      have : IsSimpleGroup (⊤ : Subgroup S) := Subgroup.topEquiv.isSimpleGroup
      have h3top : 3 ∣ Nat.card (⊤ : Subgroup S) := by
        rw [Subgroup.card_top]
        exact h3S
      have hnctop : ¬ IsMulCommutative (⊤ : Subgroup S) :=
        not_comm_of_mulEquiv Subgroup.topEquiv hnc
      obtain ⟨eP⟩ := LevelLieU4E.pSimple_equiv_of_simple (⊤ : Subgroup S) hnctop h3top
      rw [hIt, kLevel_congr 3 eP, kLevel_congr 3 Subgroup.topEquiv]
      exact i1412L_kLevel_le_two hS
    · have hI' := glaPComponent_map_mulEquiv Nat.prime_three e hI
      rw [lmap_centralizer] at hI'
      have hs'3 : (e s) ^ 3 = 1 := by
        rw [← map_pow, hs3, map_one]
      have hs'1 : e s ≠ 1 := fun h => hs1 (e.injective (h.trans (map_one e).symm))
      have hk : kLevel 3 (PSimple 3 (I.map e.toMonoidHom)) ≤ 2 := by
        by_cases h0 : Pm (mat (e s)) = 0
        · exact hB (e s) hs'3 h0 _ hI'
        · exact typeA_kLevel hK hs'3 h0 (Pm_ne_one_of_ne_one hs'1) hI'
      obtain ⟨eI⟩ := LevelLieU.pSimple_map_equiv 3 e I
      rw [← kLevel_congr 3 eI]
      exact hk
  · exact hout α hα hin I hI

theorem kdLieRowSp4Eight_of_residuals (hF : KDLieRowSp4EightField)
    (hB : KDLieRowSp4EightFreeBlock) : KDLieRowSp4Eight := by
  intro q hv hq
  obtain ⟨e⟩ := bridge_B2 q hv hq
  have hS : catalogIs (TauCeti.CFSGIndex.lie ⟨TauCeti.LieTypeIndex.B 2 q, hv⟩).Group (k2 3) :=
    ⟨TauCeti.CFSGIndex.lie ⟨TauCeti.LieTypeIndex.B 2 q, hv⟩, ⟨rfl, hq⟩, ⟨MulEquiv.refl _⟩⟩
  exact downLe_of_parts e hB hS (hF q hv hq)

end CFSG.LocalAnalysis.GLTheoremA.LevelLieSp4E
