module

public import CFSG.GH74.QTGen4.DSGen4.Leaf.A5ClassifySylow
import CFSG.Shared.Open.LocalVocabulary

public section

namespace CFSG.GH74.QTGen4.DSGen4

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin
open scoped commutatorElement

section Pre

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem omega_a5Pre_self {L : Subgroup G} (hq : IsL2Quot 2 (oTwoQuot ↥L)) (hc : CharTwo L)
    (he : IsElemAbelian 2 (pCoreOf 2 L)) (h16 : Nat.card (pCoreOf 2 L) = 16) :
    A5Pre L L (pCoreOf 2 L) ⊥ := by
  have hQnorm : L ≤ Subgroup.normalizer (pCoreOf 2 L : Set G) :=
    (Subgroup.le_normalizer).trans (RankThree.PartTwo.Sec19.SimsTheoremC.normalizer_le_normalizer_pCoreOf L)
  have hcomm : ∀ a ∈ pCoreOf 2 L, ∀ b ∈ pCoreOf 2 L, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (he.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  have hcomm1 : ∀ a ∈ pCoreOf 2 L, ∀ b ∈ pCoreOf 2 L, ⁅a, b⁆ = 1 := fun a ha b hb =>
    commutatorElement_eq_one_iff_mul_comm.mpr (hcomm a ha b hb)
  refine ⟨le_rfl, Subgroup.le_normalizer, hQnorm, ?_, ⟨bot_le, ?_, ?_⟩, ?_, ?_, hq, ?_⟩
  · intro g _
    rw [Subgroup.mem_normalizer_iff]
    intro x
    simp only [Subgroup.mem_bot]
    constructor
    · rintro rfl; simp
    · intro hx
      have : x = g⁻¹ * (g * x * g⁻¹) * g := by group
      rw [this, hx]; group
  · exact Subgroup.commutator_le.mpr fun a ha b hb => by
      rw [Subgroup.mem_bot]; exact hcomm1 a ha b hb
  · exact fun e he' => by rw [Subgroup.mem_bot]; exact he.2 e he'
  · rw [Subgroup.relIndex_bot_left]; exact h16
  · exact fun q hq' e he' => by rw [Subgroup.mem_bot]; exact hcomm1 q hq' e he'
  · by_contra hcon
    push Not at hcon
    have hLQ : L ≤ pCoreOf 2 L := by
      intro l hl
      apply hc
      refine ⟨hl, Subgroup.mem_centralizer_iff.mpr fun e he' => ?_⟩
      have h1 := hcon l hl e he'
      rw [Subgroup.mem_bot] at h1
      exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
    obtain ⟨e⟩ := CFSG.Quasithin.S1421QA17.nonempty_mulEquiv_alt5_of_isL2Quot_two hq
    have h60 : Nat.card (oTwoQuot ↥L) = 60 := by
      rw [Nat.card_congr e.toEquiv]; exact CFSG.QuasithinUnique.A5.Delta5.a5_card
    have htop : CFSG.Open.pCore 2 ↥L = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact (Quasithin.szN4_mem_pCore_iff x).mpr (hLQ x.2)
    have h1 : Nat.card (oTwoQuot ↥L) = 1 := by
      show Nat.card (↥L ⧸ CFSG.Open.pCore 2 ↥L) = 1
      rw [htop]
      exact Subgroup.index_top
    omega

end Pre

theorem omega_exists_alpha {G : Type} [Group G] {K : Type} [Field K] [CharP K 2] {L : Subgroup G}
    (e : oTwoQuot ↥L ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) :
    ∃ α : ↥L →* Matrix.SpecialLinearGroup (Fin 2) K,
      Function.Surjective α ∧ α.ker = CFSG.pCore 2 ↥L := by
  let ι : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K ≃* Matrix.SpecialLinearGroup (Fin 2) K :=
    (QuotientGroup.quotientMulEquivOfEq (center_SL2_eq_bot' (F := K))).trans QuotientGroup.quotientBot
  let α : ↥L →* Matrix.SpecialLinearGroup (Fin 2) K :=
    ι.toMonoidHom.comp (e.toMonoidHom.comp (QuotientGroup.mk' (CFSG.pCore 2 ↥L)))
  refine ⟨α, ?_, ?_⟩
  · intro s
    obtain ⟨x, rfl⟩ := ι.surjective s
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨l, rfl⟩
  · ext x
    simp only [MonoidHom.mem_ker, α, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [map_eq_one_iff ι ι.injective, map_eq_one_iff e e.injective, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]

end CFSG.GH74.QTGen4.DSGen4
