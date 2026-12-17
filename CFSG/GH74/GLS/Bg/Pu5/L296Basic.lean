module

public import CFSG.GH74.GLS.Bg.Pu5.BalBBasic
public import CFSG.GH74.GLS.Bg.Pu5.LPTPBasic
public import CFSG.GH74.GLS.Bg.Pu5.Statements
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.LocalAnalysis.SectionRank.AmbientRank
import CFSG.Shared.LocalAnalysis.SectionRank.SQT_2
import CFSG.Shared.Open.LocalVocabulary

public section

namespace CFSG.GH74.GLS.Bg.Pu5

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Assembly.LowTwoRank CFSG.GH74.GLS.Stage1.Thm2.Recip
  CFSG.ABGLocalTools CFSG.GH74.GLS.Bg.Iii2 CFSG.GH74.GLS.Stage1.Thm3.Sec4
  CFSG.GH74.GLS.Stage1.Thm3.Sec6
open scoped commutatorElement

variable {G : Type} [Group G]


theorem ncard_four_eq {a b : G} (hb : b * b = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hne : a ≠ b) : ({1, a, b, a * b} : Set G).ncard = 4 := by
  classical
  have h1 : (1 : G) ≠ a := ha1.symm
  have h2 : (1 : G) ≠ b := hb1.symm
  have h3 : (1 : G) ≠ a * b := by
    intro h
    apply hne
    have : a = b⁻¹ := eq_inv_of_mul_eq_one_left h.symm
    rw [this]
    exact (inv_eq_of_mul_eq_one_right hb)
  have h4 : a ≠ a * b := by
    intro h
    apply hb1
    have := mul_left_cancel (a := a) (b := 1) (c := b) (by rw [mul_one]; exact h)
    exact this.symm
  have h5 : b ≠ a * b := by
    intro h
    apply ha1
    exact mul_right_cancel (a := a) (b := b) (c := 1) (by rw [one_mul]; exact h.symm)
  rw [Set.ncard_insert_of_notMem (by simp [h1, h2, h3]),
    Set.ncard_insert_of_notMem (by simp [hne, h4]),
    Set.ncard_insert_of_notMem (by simp [h5]), Set.ncard_singleton]

theorem isFour_closure_pair {a b : G} (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hne : a ≠ b) : IsFour (Subgroup.closure ({a, b} : Set G)) := by
  have hel := LocalAnalysis.WeakClosure81.Sp44.w183finSp44_isElemAbelian_closure_pair ha hb hab
  refine ⟨(CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian 2 _).2 hel, ?_⟩
  have hset : (Subgroup.closure ({a, b} : Set G) : Set G) = {1, a, b, a * b} := by
    ext x
    constructor
    · intro hx
      have := mem_closure_pair_of_comm ha hb hab hx
      simpa using this
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  show Nat.card ((Subgroup.closure ({a, b} : Set G) : Set G)) = 4
  rw [Nat.card_coe_set_eq, hset]
  exact ncard_four_eq hb ha1 hb1 hne


section Fin

variable [Finite G]

theorem mem_zStar_rigidProduct_of_involution (h44 : II4_44) (hG : IsKProperSimple G) {a : G}
    {K : Subgroup G} (hK : IsRigidRankOneComp a K) {y : G} (hyK : y ∈ K) (hy2 : orderOf y = 2) :
    y ∈ zStar (rigidProduct a) := by
  have hyX : y ∈ rigidProduct a := le_rigidProduct hK hyK
  have hcS : ∀ M, IsRigidRankOneComp a M → y ∈ cSec M := fun M hM => by
    by_cases h : K = M
    · rw [← h]
      exact rr_inv_mem_cSec h44 hG hK hyK hy2
    · exact le_cSec_of_ne (IVK.Lifted.rigid_isPCompIn hK) (IVK.Lifted.rigid_isPCompIn hM) h hyK
  refine ⟨hyX, le_normalizer hyX, TwoThin.mem_normalizer_pPrimeCoreOf (le_normalizer hyX),
    fun k hk => ?_⟩
  refine commutator_mem_of_le_sSup (C := rigidProduct a) (N := pPrimeCoreOf 2 (rigidProduct a))
    (y := y) (fun g hg => TwoThin.mem_normalizer_pPrimeCoreOf (le_normalizer hg))
    (S := {M | IsRigidRankOneComp a M}) (fun M hM => le_rigidProduct hM) (fun M hM m hm => ?_) k hk
  have h1 : ⁅m, y⁆ ∈ pPrimeCoreOf 2 M := (hcS M hM).2.2 m hm
  exact Th2.Bal.pPrimeCoreOf_le_of_pCompIn
    (C3.Layer1.Iv251.isPCompIn_of_le (IVK.Lifted.rigid_isPCompIn hM) (le_rigidProduct hM) (rigidProduct_le_cent a)) h1

theorem exists_involution_not_mem_zpowers {H : Subgroup G} {z : G} (hz : orderOf z = 2)
    (h : 2 ≤ CFSG.pRank 2 ↥H) : ∃ i ∈ H, orderOf i = 2 ∧ i ∉ Subgroup.zpowers z := by
  rw [SectionRank.pRank_coe_eq_openPRank] at h
  obtain ⟨E, hEH, hE, hcard⟩ := CFSG.SectionRank.exists_pRank (p := 2) one_lt_two H
  have h4 : 4 ≤ Nat.card E := by
    rw [hcard]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ CFSG.Open.pRank 2 H := Nat.pow_le_pow_right (by norm_num) h
  by_contra hcon
  push Not at hcon
  have hle : E ≤ Subgroup.zpowers z := by
    intro i hi
    by_contra hiz
    have hi1 : i ≠ 1 := fun h1 => hiz (by rw [h1]; exact one_mem _)
    have hi2 : orderOf i = 2 := orderOf_eq_prime (hE.2 i hi) hi1
    exact hiz (hcon i (hEH hi) hi2)
  have := Subgroup.card_le_of_le hle
  rw [Nat.card_zpowers, hz] at this
  omega

end Fin

end CFSG.GH74.GLS.Bg.Pu5
