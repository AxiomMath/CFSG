module

public import CFSG.LocalAnalysis.UniquenessCase.UC22S22c
import CFSG.LocalAnalysis.UniquenessCase.UC22P22e
import CFSG.LocalAnalysis.UniquenessCase.UC22P22se
import CFSG.LocalAnalysis.UniquenessCase.UC22Main1
import CFSG.LieType.BorelTits.Basic
import CFSG.ClassicalInvolution.LBalance.Glauberman.SylowTools
import CFSG.Certificates.Kernel.LocalCompTits.Span
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239PairsSporJ4Quot
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Lemma115Reduce
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Vol2NativeListed
import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Vol2NativeThree
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Lin2.Equivariance
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.SL2ModulesBorel
import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_19Defs
import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_2
import CFSG.LocalAnalysis.UniquenessCase.UC22P22x
import CFSG.Milestones.ASVolI.B6
import CFSG.Quasithin.Background.A3Structure318Red
import CFSG.Quasithin.Background.A3Structure38Part3
import CFSG.Quasithin.Background.B1More13Defs
import CFSG.Quasithin.Background.B5CompA
import CFSG.Quasithin.Background.B5CompB
import CFSG.Quasithin.Background.B5FinOut
import CFSG.Quasithin.Background.B69E22Pre
import CFSG.Quasithin.Background.B69Final
import CFSG.Quasithin.Background.B69Iso
import CFSG.Quasithin.Background.B69Lift
import CFSG.Quasithin.Background.B69Mod
import CFSG.Quasithin.Background.B69Simple
import CFSG.Quasithin.Background.B6Example
import CFSG.Quasithin.Background.C2Inputs
import CFSG.Quasithin.Background.E2Statements
import CFSG.Quasithin.Background.E2Three
import CFSG.Quasithin.Background.F9G2
import CFSG.Quasithin.Background.F9Geometry
import CFSG.Quasithin.Background.FFC4Tr2
import CFSG.Quasithin.Background.InternalSecAutOn
import CFSG.Quasithin.Background.InternalSecB4
import CFSG.Quasithin.EmptyFaithful.GoldschmidtJ4LocCheck
import CFSG.Quasithin.EmptyFaithfulMultiple.InputD15Proof
import Certificates.Kernel.J4Count.FixCE
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22.F12 (jOf)
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

theorem uc22mc_pCoreOf_le_T (D : Data G) {L : Subgroup G} (hLM : L ≤ D.M)
    (hN : D.M ≤ normalizer (L : Set G)) : pCoreOf 2 L ≤ D.T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2
    ((CFSG.LieType.BorelTits.pCoreOf_le 2 L).trans hLM)
    (hN.trans (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 L))
    (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 L)).trans ?_
  exact uc22p22c_pCoreOf_le_T D

theorem uc22mc_conj_mem_jOf (D : Data G) {L : Subgroup G} (hLM : L ≤ D.M)
    (hN : D.M ≤ normalizer (L : Set G)) (hJL : ⁅jOf D.T, L⁆ ≤ pCoreOf 2 L) {y : G}
    (hy : y ∈ L) : ∀ x ∈ jOf D.T, y * x * y⁻¹ ∈ jOf D.T := by
  refine uc22p22e_conj_jOf (fun x hx => ?_)
  have h1 : ⁅x, y⁆ ∈ pCoreOf 2 L := hJL (Subgroup.commutator_mem_commutator hx hy)
  have h2 : ⁅y, x⁆ ∈ D.T := by
    rw [← commutatorElement_inv]
    exact D.T.inv_mem (uc22mc_pCoreOf_le_T D hLM hN h1)
  have h3 : y * x * y⁻¹ = ⁅y, x⁆ * x := by simp only [commutatorElement_def]; group
  rw [h3]
  exact D.T.mul_mem h2 (uc22p22e_jOf_le_self D.T hx)

theorem uc22mc_mem_normalizer_proofE (D : Data G) {y : G}
    (h1 : ∀ x ∈ jOf D.T, y * x * y⁻¹ ∈ jOf D.T) (h2 : ∀ x ∈ jOf D.T, y⁻¹ * x * y ∈ jOf D.T) :
    y ∈ normalizer (proofE D : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro z
  constructor
  · exact fun hz => uc22p22e_conj_omegaZJ h1 h2 z hz
  · intro hz
    have := uc22p22e_conj_omegaZJ (y := y⁻¹) (by simpa using h2) (by simpa using h1) _ hz
    show z ∈ omegaZJ22 D.T
    simpa [mul_assoc] using this

theorem uc22mc_le_normalizer_proofE (D : Data G) {L : Subgroup G} (hLM : L ≤ D.M)
    (hN : D.M ≤ normalizer (L : Set G)) (hJL : ⁅jOf D.T, L⁆ ≤ pCoreOf 2 L) :
    L ≤ normalizer (proofE D : Set G) := fun y hy =>
  uc22mc_mem_normalizer_proofE D (uc22mc_conj_mem_jOf D hLM hN hJL hy)
    (fun x hx => by simpa using uc22mc_conj_mem_jOf D hLM hN hJL (L.inv_mem hy) x hx)

theorem uc22mc_inf_centralizer_le_pCoreOf (D : Data G) {L : Subgroup G} (hLM : L ≤ D.M)
    (hN : D.M ≤ normalizer (L : Set G)) (hsimple : IsSimpleGroup (Bar2 L))
    (hU1 : D.U ⊓ centralizer (L : Set G) = ⊥) (hLE : L ≤ normalizer (proofE D : Set G)) :
    L ⊓ centralizer (proofE D : Set G) ≤ pCoreOf 2 L := by
  have := hsimple
  have hNn : ((L ⊓ centralizer (proofE D : Set G)).subgroupOf L).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    refine ⟨?_, EvenSporadicStandard.ThStd.normalizer_conj_mem_centralizer (hLE g.2) hn.2⟩
    exact L.mul_mem (L.mul_mem g.2 n.2) (L.inv_mem g.2)
  have hmapn := hNn.map (QuotientGroup.mk' (CFSG.pCore 2 ↥L)) (QuotientGroup.mk'_surjective _)
  rcases hmapn.eq_bot_or_eq_top with hbot | htop
  · intro x hx
    have h1 : QuotientGroup.mk' (CFSG.pCore 2 ↥L) ⟨x, hx.1⟩ ∈
        ((L ⊓ centralizer (proofE D : Set G)).subgroupOf L).map
          (QuotientGroup.mk' (CFSG.pCore 2 ↥L)) :=
      Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr hx)
    rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    exact Subgroup.mem_map_of_mem L.subtype h1
  · exfalso
    apply uc22main1_Z_ne_bot D
    rw [eq_bot_iff, ← hU1]
    intro z hz
    refine Subgroup.mem_inf.mpr ⟨Data.Z_le_U D hz, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro l hl
    have hl1 : QuotientGroup.mk' (CFSG.pCore 2 ↥L) ⟨l, hl⟩ ∈
        ((L ⊓ centralizer (proofE D : Set G)).subgroupOf L).map
          (QuotientGroup.mk' (CFSG.pCore 2 ↥L)) := by
      rw [htop]; exact Subgroup.mem_top _
    obtain ⟨n, hnN, hnl⟩ := Subgroup.mem_map.mp hl1
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hnl
    have hnZ : z * (n : G) = (n : G) * z :=
      Subgroup.mem_centralizer_iff.mp (Subgroup.mem_subgroupOf.mp hnN).2 z
        (uc22p22se_Z_le_proofE D hz)
    obtain ⟨o, hoT, hlo⟩ : ∃ o ∈ D.T, l = (n : G) * o :=
      ⟨_, uc22mc_pCoreOf_le_T D hLM hN (Subgroup.mem_map_of_mem L.subtype hnl), by simp⟩
    have hoZ : z * o = o * z :=
      Subgroup.mem_centralizer_iff.mp (uc22main1_T_le_centralizer D hoT) z hz
    rw [hlo]
    calc (n : G) * o * z = n * (z * o) := by rw [mul_assoc, hoZ]
      _ = z * (n * o) := by rw [← mul_assoc, ← hnZ, mul_assoc]

theorem uc22mc_le_normalizer_proofS_of_comm_le (D : Data G) {L : Subgroup G} (hLM : L ≤ D.M)
    (hN : D.M ≤ normalizer (L : Set G)) (hsimple : IsSimpleGroup (Bar2 L))
    (hU1 : D.U ⊓ centralizer (L : Set G) = ⊥) (hJL : ⁅jOf D.T, L⁆ ≤ pCoreOf 2 L) :
    L ⊔ D.T ≤ normalizer (proofS D : Set G) := by
  have hLE := uc22mc_le_normalizer_proofE D hLM hN hJL
  have hX := uc22mc_inf_centralizer_le_pCoreOf D hLM hN hsimple hU1 hLE
  have hTE : D.T ≤ normalizer (proofE D : Set G) := fun y hy =>
    uc22mc_mem_normalizer_proofE D (uc22p22e_normalizes_jOf_T D y hy)
      (fun x hx => by simpa using uc22p22e_normalizes_jOf_T D y⁻¹ (D.T.inv_mem hy) x hx)
  refine sup_le (fun l hl => ?_) (fun t ht => ?_)
  · rw [Subgroup.mem_normalizer_iff]
    have key : ∀ y ∈ L, ∀ s ∈ proofS D, y * s * y⁻¹ ∈ proofS D := by
      intro y hy s hs
      have hsT : s ∈ D.T := hs.1
      have hsC : s ∈ centralizer (proofE D : Set G) := hs.2
      have hc1 : y * s * y⁻¹ ∈ centralizer (proofE D : Set G) :=
        EvenSporadicStandard.ThStd.normalizer_conj_mem_centralizer (hLE hy) hsC
      have hsN : s ∈ normalizer (L : Set G) := hN (D.sylowM.le hsT)
      have hcomm : ⁅y, s⁆ ∈ L ⊓ centralizer (proofE D : Set G) := by
        refine ⟨?_, ?_⟩
        · have h1 : s * y⁻¹ * s⁻¹ ∈ L := (Subgroup.mem_normalizer_iff.mp hsN _).mp (L.inv_mem hy)
          have : ⁅y, s⁆ = y * (s * y⁻¹ * s⁻¹) := by simp only [commutatorElement_def]; group
          rw [this]
          exact L.mul_mem hy h1
        · have : ⁅y, s⁆ = (y * s * y⁻¹) * s⁻¹ := by simp only [commutatorElement_def]
          rw [this]
          exact Subgroup.mul_mem _ hc1 (Subgroup.inv_mem _ hsC)
      have hcT : ⁅y, s⁆ ∈ D.T := uc22mc_pCoreOf_le_T D hLM hN (hX hcomm)
      have h3 : y * s * y⁻¹ = ⁅y, s⁆ * s := by simp only [commutatorElement_def]; group
      refine ⟨?_, hc1⟩
      rw [h3]
      exact D.T.mul_mem hcT hsT
    intro s
    refine ⟨fun hs => key l hl s hs, fun hs => ?_⟩
    have := key l⁻¹ (L.inv_mem hl) _ hs
    simpa [mul_assoc] using this
  · rw [Subgroup.mem_normalizer_iff]
    have key : ∀ y ∈ D.T, ∀ s ∈ proofS D, y * s * y⁻¹ ∈ proofS D := fun y hy s hs =>
      ⟨D.T.mul_mem (D.T.mul_mem hy hs.1) (D.T.inv_mem hy),
        EvenSporadicStandard.ThStd.normalizer_conj_mem_centralizer (hTE hy) hs.2⟩
    intro s
    refine ⟨fun hs => key t ht s hs, fun hs => ?_⟩
    have := key t⁻¹ (D.T.inv_mem ht) _ hs
    simpa [mul_assoc] using this

theorem uc22mc_le_normalizer_proofS_of_core (D : Data G) {X R : Subgroup G} (hTX : D.T ≤ X)
    (hXM : X ≤ D.M) (hJR : jOf D.T ≤ R) (hRT : R ≤ D.T) (hXR : X ≤ normalizer (R : Set G))
    (hY : IsPGroup 2 ↥(X ⊓ centralizer (proofE D : Set G))) :
    X ≤ normalizer (proofS D : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hconj : ∀ y ∈ X, ∀ x ∈ jOf D.T, y * x * y⁻¹ ∈ jOf D.T := fun y hy => by
    refine uc22p22e_conj_jOf (fun x hx => hRT ?_)
    exact (Subgroup.mem_normalizer_iff.mp (hXR hy) x).mp (hJR hx)
  have hXE : X ≤ normalizer (proofE D : Set G) := fun y hy =>
    uc22mc_mem_normalizer_proofE D (hconj y hy)
      (fun x hx => by simpa using hconj y⁻¹ (X.inv_mem hy) x hx)
  set Y : Subgroup G := X ⊓ centralizer (proofE D : Set G) with hYdef
  have hXY : X ≤ normalizer (Y : Set G) := by
    intro y hy
    rw [Subgroup.mem_normalizer_iff]
    have key : ∀ g ∈ X, ∀ c ∈ Y, g * c * g⁻¹ ∈ Y := fun g hg c hc =>
      ⟨X.mul_mem (X.mul_mem hg hc.1) (X.inv_mem hg), EvenSporadicStandard.ThStd.normalizer_conj_mem_centralizer (hXE hg) hc.2⟩
    intro c
    refine ⟨fun hc => key y hy c hc, fun hc => ?_⟩
    have := key y⁻¹ (X.inv_mem hy) _ hc
    simpa [mul_assoc] using this
  have hTXs : CFSG.ABGLocalTools.IsSylowOf 2 D.T X := D.sylowM.of_le hTX hXM
  have hYT : Y ≤ D.T :=
    CFSG.ClassicalInvolution.GlaubermanAut.isSylowOf_le_of_le_normalizer hTXs hY inf_le_left hXY
  have hYS : Y = proofS D := by
    apply le_antisymm
    · exact fun c hc => ⟨hYT hc, hc.2⟩
    · exact fun c hc => ⟨hTX hc.1, hc.2⟩
  rw [← hYS]
  exact hXY

end CFSG.LocalAnalysis.UniquenessCase.UC22
