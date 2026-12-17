module

public import CFSG.Foundations.Basic
public import CFSG.Open.LocalVocabulary
import CFSG.LieType.BorelTits.Basic
import Lean.Elab.Tactic.Omega.MinNatAbs

namespace CFSG.Quasithin.H23P4
open CFSG.Open
open CFSG.LieType.BorelTits
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem pCoreOf_le_centralizer_of_quasisimple [Finite G] {L : Subgroup G}
    (hq : CFSG.IsQuasisimple ↥L) : pCoreOf 2 L ≤ Subgroup.centralizer (L : Set G) := by
  have hcen : CFSG.pCore 2 ↥L ≤ Subgroup.center ↥L := by
    rcases CFSG.LocalCores.quasisimple_normal_subgroups hq (CFSG.pCore_normal) with h | h
    · exfalso
      have hP : IsPGroup 2 ↥L := by
        have := CFSG.pCore_isPGroup (p := 2) (G := ↥L)
        rw [h] at this
        exact this.of_surjective (Subgroup.topEquiv : (⊤ : Subgroup ↥L) ≃* ↥L).toMonoidHom
          (Subgroup.topEquiv).surjective
      have hn : Group.IsNilpotent ↥L := hP.isNilpotent
      have hsol : Group.IsSolvable ↥L := inferInstance
      have hnt : Nontrivial ↥L := by
        obtain ⟨-, hs, -⟩ := hq
        have := hs.toNontrivial
        exact Function.Surjective.nontrivial (QuotientGroup.mk'_surjective (Subgroup.center ↥L))
      exact (Group.IsSolvable.commutator_lt_top_of_nontrivial ↥L).ne hq.1.commutator_eq_top
    · exact h
  intro g hg
  have hgL : g ∈ L := pCoreOf_le 2 L hg
  rw [Subgroup.mem_centralizer_iff]
  intro l hl
  have h1 : (⟨g, hgL⟩ : ↥L) ∈ (pCoreOf 2 L).subgroupOf L := hg
  rw [KGC31.Hex.pCoreOf_subgroupOf'] at h1
  have := Subgroup.mem_center_iff.1 (hcen h1) ⟨l, hl⟩
  exact congrArg Subtype.val this

end CFSG.Quasithin.H23P4

namespace CFSG.Quasithin.H13.KGRu
open CFSG.Open
open CFSG.LieType.BorelTits
variable {Y : Type} {Q : Type} [Group Y] [Group Q] (φ : Y →* Q)

public theorem pCoreOf_map_eq [Finite Y] [Finite Q] (hker2 : IsPGroup 2 φ.ker) (B : Subgroup Y) :
    pCoreOf 2 (B.map φ) = (pCoreOf 2 B).map φ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm
  · set P := B ⊓ (pCoreOf 2 (B.map φ)).comap φ with hP
    have hPB : P ≤ pCoreOf 2 B := by
      refine le_pCoreOf_of_le_normalizer 2 inf_le_left (fun b hb => ?_) fun p => ?_
      · exact mem_normalizer_inf_of (Subgroup.le_normalizer hb)
          (Subgroup.le_normalizer_comap φ (le_normalizer_pCoreOf 2 (B.map φ) ⟨b, hb, rfl⟩))
      · obtain ⟨k, hk⟩ := (pCoreOf_isPGroup 2 (B.map φ)) ⟨φ p, (Subgroup.mem_inf.mp p.2).2⟩
        have h1 : (p : Y) ^ 2 ^ k ∈ φ.ker := by
          rw [MonoidHom.mem_ker, map_pow]
          simpa using congrArg Subtype.val hk
        obtain ⟨j, hj⟩ := hker2 ⟨_, h1⟩
        have hj' : ((p : Y) ^ 2 ^ k) ^ 2 ^ j = 1 := by simpa using congrArg Subtype.val hj
        refine ⟨k + j, Subtype.ext ?_⟩
        rw [SubgroupClass.coe_pow, OneMemClass.coe_one, pow_add, pow_mul, hj']
    intro x hx
    obtain ⟨b, hb, rfl⟩ := (pCoreOf_le 2 (B.map φ)) hx
    exact ⟨b, hPB (Subgroup.mem_inf.mpr ⟨hb, hx⟩), rfl⟩
  · refine le_pCoreOf_of_le_normalizer 2 (Subgroup.map_mono (pCoreOf_le 2 B)) ?_
      ((pCoreOf_isPGroup 2 B).map φ)
    rintro _ ⟨b, hb, rfl⟩
    exact Subgroup.le_normalizer_map φ ⟨b, le_normalizer_pCoreOf 2 B hb, rfl⟩

end CFSG.Quasithin.H13.KGRu

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem p65_exists_commutative {M B F : Subgroup G} [Group.IsSolvable F]
    (hF1 : F ≠ ⊥) (hBF : B ≤ normalizer (F : Set G)) (hFnot : ¬ normalizer (F : Set G) ≤ M) :
    ∃ K : Subgroup G, K ≤ F ∧ K ≠ ⊥ ∧ B ≤ normalizer (K : Set G) ∧
      ¬ normalizer (K : Set G) ≤ M ∧ IsMulCommutative K := by
  obtain ⟨K, ⟨hKF, hK1, hBK, hKnot⟩, hmin⟩ :=
    (measure (fun K : Subgroup G => Nat.card K)).wf.has_min
      {K : Subgroup G | K ≤ F ∧ K ≠ ⊥ ∧ B ≤ normalizer (K : Set G) ∧
        ¬ normalizer (K : Set G) ≤ M} ⟨F, le_rfl, hF1, hBF, hFnot⟩
  refine ⟨K, hKF, hK1, hBK, hKnot, ?_⟩
  have : Group.IsSolvable ↥K :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hKF)
  have : Nontrivial ↥K := (Subgroup.nontrivial_iff_ne_bot K).2 hK1
  refine (commutator_eq_bot_iff ↥K).1 ?_
  by_contra hne
  have hlt : _root_.commutator ↥K < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial ↥K
  have hN : normalizer (K : Set G) ≤
      normalizer (((_root_.commutator ↥K).map K.subtype : Subgroup G) : Set G) :=
    Holt.General.NoRelevant.normalizer_le_normalizer_map (_root_.commutator ↥K)
  have hne' : (_root_.commutator ↥K).map K.subtype ≠ ⊥ := by
    rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective]
  refine hmin _ ⟨(Subgroup.map_subtype_le _).trans hKF, hne', hBK.trans hN,
    fun hle => hKnot (hN.trans hle)⟩ ?_
  show Nat.card ((_root_.commutator ↥K).map K.subtype) < Nat.card K
  rw [Subgroup.card_subtype]
  calc Nat.card (_root_.commutator ↥K) < Nat.card (⊤ : Subgroup ↥K) :=
        Subgroup.card_lt_of_lt hlt
    _ = Nat.card K := Subgroup.card_top

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
