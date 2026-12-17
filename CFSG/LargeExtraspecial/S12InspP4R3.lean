module

public import CFSG.LargeExtraspecial.S12InspP4Ord
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.LargeExtraspecial

open Subgroup CFSG.Open CFSG.Fischer.Classification

namespace S12Insp4P

theorem not_seven_dvd_card_GL_five_three : ¬ 7 ∣ Nat.card (GL (Fin 5) (ZMod 3)) := by
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_five]
  decide

end S12Insp4P

namespace Setting

variable {G : Type} [Group G] [Finite G] {S : Setting G}

theorem false_of_reflGroup_five {g : G}
    (hP : ∀ P : Subgroup S.Mbar, IsPGroup 2 P → Nat.card P ≤ 2 ^ 7)
    (hsec : ∀ N : Subgroup S.Mbar, N.Normal → 20160 ∣ Nat.card N ∨ 20160 ∣ N.index)
    {f : LinearMap.BilinForm (ZMod 3) (Fin 5 → ZMod 3)} (hsymm : ∀ x y, f x y = f y x)
    (hnd : ∀ x, (∀ y, f x y = 0) → x = 0)
    (hmod : fischerCentralQuotientModel (Subtype.val ⁻¹' S.Ebar12 g : Set (S.Xbar12 g))
      (Subgroup.closure (fischerTransvections (fun x y => f x y) fun v => f v v = 1))
      (fischerTransvections (fun x y => f x y) fun v => f v v = 1)) : False := by
  have hf : IsF3Form f := ⟨hsymm, hnd⟩
  obtain ⟨ψ, -⟩ := (fischerCentralQuotientModel_iff _).1 hmod
  have hcX : Nat.card (S.Xbar12 g) = Nat.card (R3 f) := Nat.card_congr ψ.toEquiv
  obtain ⟨v, hv⟩ := F3.exists_norm_eq hf (by norm_num) (one_ne_zero (α := ZMod 3))
  obtain ⟨w, hw, hwv⟩ := F3.exists_norm_eq_perp hf (by norm_num) hv (one_ne_zero (α := ZMod 3))
  have hvw : f v w = 0 := by rw [hsymm]; exact hwv
  have hne : reflBar f v ≠ reflBar f w := by
    rw [Ne, reflBar_eq_reflBar_iff hf (by norm_num) hv hw]
    rintro (rfl | rfl)
    · rw [hv] at hwv
      exact one_ne_zero hwv
    · rw [LinearMap.BilinForm.neg_left, hv] at hwv
      exact absurd hwv (by decide)
  have h4 : 4 ∣ Nat.card (R3 f) :=
    four_dvd_card_of_commute (reflBar_mul_self v) (reflBar_mul_self w)
      (reflBar_ne_one hf (by norm_num) hv) (reflBar_ne_one hf (by norm_num) hw) hne
      ((reflBar_commute_iff hf (by norm_num) hv hw).2 (Or.inl hvw))
  have h7 : ¬ 7 ∣ Nat.card (R3 f) := fun h =>
    S12Insp4P.not_seven_dvd_card_GL_five_three
      ((h.trans (card_quotient_dvd_card _)).trans (card_subgroup_dvd_card _))
  refine false_of_section (g := g) hP hsec (hcX ▸ h4) fun h => h7 ?_
  rw [← hcX]
  exact (by norm_num : 7 ∣ 20160).trans h

end Setting

end CFSG.LargeExtraspecial
