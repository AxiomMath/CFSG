module

public import CFSG.RankThree.SubgroupLists.MitchellDickson
public import CFSG.RankThree.SubgroupLists.MitchellDegenerate
public import Certificates.Certificate43
public import CFSG.LocalAnalysis.ComponentClassification.AschbacherFactsL2Maximal
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2Contragredient
import CFSG.Mathlib.LinearAlgebra.Matrix.Defs
import CFSG.Mathlib.Data.Matrix.Mul

public section

namespace CFSG.RankThree.SubgroupLists

open Matrix CFSG.BenderSuzuki.MatrixGroups CFSG.ComponentClassification.AschbacherKnownGroup.FactsL2

section TwoByTwo

variable {F : Type} [Field F]

theorem commute_of_commute_of_ne_scalar {R A B : Matrix (Fin 2) (Fin 2) F}
    (hR : ∀ c : F, R ≠ c • 1) (hA : A * R = R * A) (hB : B * R = R * B) : A * B = B * A := by
  obtain ⟨a, b, rfl⟩ := exists_eq_smul_add_smul hR hA
  obtain ⟨c, d, rfl⟩ := exists_eq_smul_add_smul hR hB
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  module

end TwoByTwo

section Dickson

variable {F : Type} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]

theorem nonempty_mulEquiv_alternating_five (hF : Nat.card F = p ^ f)
    (X : Subgroup (PSL2MatrixGroup F)) (hX : ¬ p ∣ Nat.card X) {x y : X} (hx : orderOf x = 5)
    (hy : 2 < orderOf y) (hxy : x * y ≠ y * x) : Nonempty (X ≃* alternatingGroup (Fin 5)) := by
  rcases CFSG.Glauberman.Dickson.huppert_II_8_24_dickson_case_no_p_part hF X hX with
    ⟨_, _, _, hcyc⟩ | ⟨_, _, _, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
  · exfalso
    apply hxy
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    rw [← ha, ← hb, ← _root_.zpow_add, ← _root_.zpow_add, add_comm]
  · exact absurd (commute_of_equiv_dihedral e (by rw [hx]; norm_num) hy) hxy
  · exfalso
    rcases orderOf_dvd_of_equiv_alternating_four e x with h | h <;> rw [hx] at h <;> norm_num at h
  · exfalso
    rcases orderOf_dvd_of_equiv_perm_four e x with h | h <;> rw [hx] at h <;> norm_num at h
  · exact ⟨e⟩

theorem nonempty_mulEquiv_perm_four (hF : Nat.card F = p ^ f)
    (X : Subgroup (PSL2MatrixGroup F)) (hX : ¬ p ∣ Nat.card X) {x y : X} (hx : orderOf x = 4)
    (hy : orderOf y = 4) (hxy : x * y ≠ y * x) : Nonempty (X ≃* Equiv.Perm (Fin 4)) := by
  rcases CFSG.Glauberman.Dickson.huppert_II_8_24_dickson_case_no_p_part hF X hX with
    ⟨_, _, _, hcyc⟩ | ⟨_, _, _, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
  · exfalso
    apply hxy
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    rw [← ha, ← hb, ← _root_.zpow_add, ← _root_.zpow_add, add_comm]
  · exact absurd (commute_of_equiv_dihedral e (by rw [hx]; norm_num) (by rw [hy]; norm_num)) hxy
  · exfalso
    rcases orderOf_dvd_of_equiv_alternating_four e x with h | h <;> rw [hx] at h <;> norm_num at h
  · exact ⟨e⟩
  · exfalso
    rcases orderOf_dvd_of_equiv_alternating_five e x with h | h | h <;> rw [hx] at h <;>
      norm_num at h

theorem eq_of_le_of_mulEquiv_alternating_five (hF : Nat.card F = p ^ f)
    {X Y : Subgroup (PSL2MatrixGroup F)} (hXY : X ≤ Y) (hY : ¬ p ∣ Nat.card Y)
    (eX : X ≃* alternatingGroup (Fin 5)) : X = Y := by
  have hX60 : Nat.card X = 60 := by
    rw [Nat.card_congr eX.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    decide
  have key : ∃ x y : X, orderOf x = 5 ∧ orderOf y = 3 ∧ x * y ≠ y * x := by
    have h1 : finRotate 5 ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    have h2 : Equiv.swap (0 : Fin 5) 1 * Equiv.swap 0 2 ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    refine ⟨eX.symm ⟨finRotate 5, h1⟩, eX.symm ⟨Equiv.swap 0 1 * Equiv.swap 0 2, h2⟩, ?_, ?_,
      ?_⟩
    · rw [MulEquiv.orderOf_eq, Subgroup.orderOf_mk]
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      rw [orderOf_eq_prime_iff]
      exact ⟨by decide, by decide⟩
    · rw [MulEquiv.orderOf_eq, Subgroup.orderOf_mk]
      have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [orderOf_eq_prime_iff]
      exact ⟨by decide, by decide⟩
    · rw [← map_mul, ← map_mul, Ne, eX.symm.injective.eq_iff]
      intro h
      have := congrArg Subtype.val h
      simp only [Subgroup.coe_mul] at this
      revert this
      decide
  obtain ⟨x, y, hx, hy, hxy⟩ := key
  set ι := Subgroup.inclusion hXY
  have hι : Function.Injective ι := Subgroup.inclusion_injective hXY
  have hx' : orderOf (ι x) = 5 := by rw [orderOf_injective ι hι, hx]
  have hy' : 2 < orderOf (ι y) := by rw [orderOf_injective ι hι, hy]; norm_num
  have hxy' : ι x * ι y ≠ ι y * ι x := by
    rw [← map_mul, ← map_mul]
    exact hι.ne hxy
  obtain ⟨eY⟩ := nonempty_mulEquiv_alternating_five hF Y hY hx' hy' hxy'
  have hY60 : Nat.card Y = 60 := by
    rw [Nat.card_congr eY.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    decide
  exact Subgroup.eq_of_le_of_card_ge hXY (by rw [hX60, hY60])

end Dickson

end CFSG.RankThree.SubgroupLists
