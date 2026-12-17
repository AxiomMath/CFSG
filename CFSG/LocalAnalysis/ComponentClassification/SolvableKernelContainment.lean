module

public import Mathlib
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

public section

namespace CFSG.ComponentClassification.SolvableKernelContainment

theorem perfect_solvable_subsingleton {G : Type*} [Group G]
    [Group.IsPerfect G] [Group.IsSolvable G] : Subsingleton G := by
  rcases subsingleton_or_nontrivial G with hsubsingleton | hnontrivial
  · exact hsubsingleton
  · let : Nontrivial G := hnontrivial
    exact (Group.IsPerfect.not_isSolvable G inferInstance).elim

theorem perfect_containment {G H : Type*} [Group G] [Group H]
    (quotient : G →* H) [Group.IsSolvable quotient.ker]
    (perfectSubgroup containingSubgroup : Subgroup G)
    [Group.IsPerfect perfectSubgroup] [containingSubgroup.Normal]
    (himages : perfectSubgroup.map quotient ≤ containingSubgroup.map quotient) :
    perfectSubgroup ≤ containingSubgroup := by
  let projection := QuotientGroup.mk' containingSubgroup
  have hpreimage := Subgroup.map_le_iff_le_comap.mp himages
  rw [Subgroup.comap_map_eq] at hpreimage
  have hprojection : perfectSubgroup.map projection ≤ quotient.ker.map projection := by
    have hmap := Subgroup.map_mono (f := projection) hpreimage
    rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff containingSubgroup).mpr
      (show containingSubgroup ≤ projection.ker by rw [QuotientGroup.ker_mk']), bot_sup_eq] at hmap
    exact hmap
  let kernelImage := quotient.ker.map projection
  let kernelRestriction : quotient.ker →* kernelImage :=
    (projection.domRestrict quotient.ker).codRestrict kernelImage
      fun element => Subgroup.mem_map_of_mem projection element.property
  have hsurjective : Function.Surjective kernelRestriction := by
    intro element
    obtain ⟨lift, hmem, hvalue⟩ := Subgroup.mem_map.mp element.property
    exact ⟨⟨lift, hmem⟩, Subtype.ext hvalue⟩
  let : Group.IsSolvable kernelImage := Group.isSolvable_of_surjective hsurjective
  let : Group.IsSolvable (perfectSubgroup.map projection) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hprojection)
  let : Group.IsPerfect (perfectSubgroup.map projection) := Group.IsPerfect.map projection
  have hsubsingleton : Subsingleton (perfectSubgroup.map projection) := perfect_solvable_subsingleton
  have hbot : perfectSubgroup.map projection = ⊥ := by
    apply le_antisymm _ bot_le
    intro element hmem
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val
      (hsubsingleton.elim (⟨element, hmem⟩ : perfectSubgroup.map projection) 1))
  have hkernel := (Subgroup.map_eq_bot_iff _).mp hbot
  rwa [QuotientGroup.ker_mk'] at hkernel

end CFSG.ComponentClassification.SolvableKernelContainment

end

namespace CFSG

public theorem two_ne_zero_gf3 : (2 : GaloisField 3 1) ≠ 0 := by
  have : ringChar (GaloisField 3 1) = 3 := ringChar.eq (GaloisField 3 1) 3
  exact Ring.two_ne_zero (by rw [this]; norm_num)

end CFSG

namespace CFSG

public theorem two_mul_eq_neg (x : ZMod 3) : 2 * x = -x := by
  revert x
  decide

end CFSG

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3.WF
open QuaternionGroup

public theorem _root_.CFSG.q8_invol_eq : ∀ q : QuaternionGroup 2, q * q = 1 → q ≠ 1 → q = a 2 := by decide +kernel

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3.WF

namespace CFSG

public theorem q8_comm_eq (g h : QuaternionGroup 2) (hgh : g * h ≠ h * g) :
    g * h * g⁻¹ * h⁻¹ = QuaternionGroup.a 2 := by
  revert g h
  decide

end CFSG

namespace CFSG.RepresentationTheory.SL2SplitTorus
open scoped MatrixGroups
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] in
public theorem _root_.CFSG.StandardType.LayerFacts.eq_one_of_sq_eq_one_charTwo {x : Fˣ} (h : x ^ 2 = 1) : x = 1 := by
  have h2 : (x : F) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  have h3 : ((x : F) + 1) ^ 2 = 0 := by
    rw [CharTwo.add_sq, h2, one_pow, CharTwo.add_self_eq_zero]
  have h4 : (x : F) + 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h3
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h4
  exact Units.val_eq_one.mp h4

end CFSG.RepresentationTheory.SL2SplitTorus

namespace CFSG.Quasithin.MS93.S46

public theorem _root_.CFSG.RankThree.GF2n.Stroth80.Sp6NoEmb.two_le_card {F : Type} [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

end CFSG.Quasithin.MS93.S46

namespace CFSG.GH74.GLS.Stage2.Final.ModelBlock
variable {F : Type} [Field F]

public theorem exists_sq_add_sq [Finite F] (h2 : (2 : F) ≠ 0) (c : F) : ∃ l m : F, l ^ 2 + m ^ 2 = c := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hodd : Fintype.card F % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (Fintype.card F) with h | h
    · exfalso
      have hchar : ringChar F = 2 := FiniteField.even_card_iff_char_two.2 h
      apply h2
      have := ringChar.Nat.cast_ringChar (R := F)
      rw [hchar] at this
      simpa using this
    · exact h
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic (R := F)
    (f := (Polynomial.X ^ 2 : Polynomial F)) (g := Polynomial.X ^ 2 - Polynomial.C c)
    (Polynomial.degree_X_pow 2) (Polynomial.degree_X_pow_sub_C (by decide) _) hodd
  refine ⟨a, b, ?_⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C] at hab
  linear_combination hab

end CFSG.GH74.GLS.Stage2.Final.ModelBlock
