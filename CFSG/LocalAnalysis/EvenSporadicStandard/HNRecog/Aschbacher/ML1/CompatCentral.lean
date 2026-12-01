module

public import CFSG.RankThree.Literature.FSmithForm
public import CFSG.Assembly.LowTwoRankDefs

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.EvenSporadicStandard.HNRecog.ML1

open Subgroup CFSG.RankThree.Literature.FSmith

theorem compat_central {C C' : Type} [Group C] [Group C'] {Q : Subgroup C} {Q' : Subgroup C'}
    [hQn : Q.Normal] [hQn' : Q'.Normal]
    [Module (ZMod 2) (Additive (Group.Abelianization Q))] [Module (ZMod 2) (Additive (Group.Abelianization Q'))]
    (hE' : IsExtraspecialPGroup 2 Q')
    (a : Additive (Group.Abelianization Q) ≃ₗ[ZMod 2] Additive (Group.Abelianization Q')) (φ₀ : ↥Q ≃* ↥Q')
    (hφ : ∀ x : ↥Q, a (Additive.ofMul (Group.Abelianization.of x)) =
      Additive.ofMul (Group.Abelianization.of (φ₀ x)))
    (l : C) (l' : C')
    (hint : ∀ v, a (conjLinEquiv hQn l v) = conjLinEquiv hQn' l' (a v)) (x : ↥Q) :
    φ₀ (conjAut hQn l x) * (conjAut hQn' l' (φ₀ x))⁻¹ ∈ Subgroup.center ↥Q' := by
  have hclass : Additive.ofMul (Group.Abelianization.of (φ₀ (conjAut hQn l x))) =
      Additive.ofMul (Group.Abelianization.of (conjAut hQn' l' (φ₀ x))) := by
    calc Additive.ofMul (Group.Abelianization.of (φ₀ (conjAut hQn l x)))
        = a (Additive.ofMul (Group.Abelianization.of (conjAut hQn l x))) :=
            (hφ (conjAut hQn l x)).symm
      _ = a (conjLinEquiv hQn l (Additive.ofMul (Group.Abelianization.of x))) :=
            congrArg a (conjLinEquiv_apply hQn l x).symm
      _ = conjLinEquiv hQn' l' (a (Additive.ofMul (Group.Abelianization.of x))) :=
            hint _
      _ = conjLinEquiv hQn' l' (Additive.ofMul (Group.Abelianization.of (φ₀ x))) := by
            rw [hφ x]
      _ = Additive.ofMul (Group.Abelianization.of (conjAut hQn' l' (φ₀ x))) :=
            conjLinEquiv_apply hQn' l' (φ₀ x)
  have h0 : Additive.ofMul (Group.Abelianization.of
      (φ₀ (conjAut hQn l x) * (conjAut hQn' l' (φ₀ x))⁻¹)) = 0 := by
    rw [ofMul_of_mul, map_inv, ofMul_inv, hclass, add_neg_cancel]
  exact (ofMul_of_eq_zero_iff hE' _).mp h0

end CFSG.EvenSporadicStandard.HNRecog.ML1
