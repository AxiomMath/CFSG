module

public import CFSG.ClassicalInvolution.Orders.OrthogonalIndex
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.TypesDecomp
import CFSG.Mathlib.Algebra.Field.ZMod

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open TauCeti QuadraticMap CFSG.ClassicalInvolution CFSG.ClassicalGroups.Orthogonal

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  {Q : QuadraticForm (ZMod 3) V}

lemma aux_subgroup_eq_top_of_mem
    {H : Subgroup ((ZMod 3)ˣ × Multiplicative (SquareClassGroup (ZMod 3)))}
    (h1 : ((-1 : (ZMod 3)ˣ), (1 : Multiplicative (SquareClassGroup (ZMod 3)))) ∈ H)
    (h2 : ((-1 : (ZMod 3)ˣ), Multiplicative.ofAdd (squareClass (-1 : (ZMod 3)ˣ))) ∈ H) :
    H = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  rcases units_three a with rfl | rfl
  · rcases sqClass_zmod3_eq_zero_or_sqNegOne (Multiplicative.toAdd b) with hb | hb
    · rw [← ofAdd_toAdd b, hb]
      exact H.one_mem
    · rw [← ofAdd_toAdd b, hb]
      have h11 : ((-1 : (ZMod 3)ˣ)) * (-1) = 1 := by decide
      simpa [h11, one_mul] using H.mul_mem h1 h2
  · rcases sqClass_zmod3_eq_zero_or_sqNegOne (Multiplicative.toAdd b) with hb | hb
    · rw [← ofAdd_toAdd b, hb]
      exact h1
    · rw [← ofAdd_toAdd b, hb]
      exact h2

@[expose] noncomputable def omegaGroup (hQ : Q.Nondegenerate) : Subgroup (OGroup Q) :=
  (detSpinorNorm hQ).ker

instance omegaGroup_normal (hQ : Q.Nondegenerate) : (omegaGroup hQ).Normal :=
  MonoidHom.normal_ker _

theorem mem_omegaGroup_iff (hQ : Q.Nondegenerate) {g : OGroup Q} :
    g ∈ omegaGroup hQ ↔ detSpinorNorm hQ g = 1 :=
  MonoidHom.mem_ker

theorem range_detSpinorNorm_eq_top (hQ : Q.Nondegenerate)
    (h2 : 2 ≤ Module.finrank (ZMod 3) V) : (detSpinorNorm hQ).range = ⊤ := by
  obtain ⟨v1, hv1⟩ := exists_eq_unit_of_two_le_finrank hQ h2 (1 : (ZMod 3)ˣ)
  obtain ⟨v2, hv2⟩ := exists_eq_unit_of_two_le_finrank hQ h2 (-1 : (ZMod 3)ˣ)
  have hv1' : Q v1 = 1 := by rw [hv1]; rfl
  have hv2' : Q v2 = -1 := by rw [hv2]; rfl
  have hQv1 : Q v1 ≠ 0 := by rw [hv1']; exact one_ne_zero
  have hQv2 : Q v2 ≠ 0 := by rw [hv2']; exact neg_ne_zero.mpr one_ne_zero
  let _ : Invertible (Q v1) := invertibleOfNonzero hQv1
  let _ : Invertible (Q v2) := invertibleOfNonzero hQv2
  have hunit1 : unitOfInvertible (Q v1) = (1 : (ZMod 3)ˣ) :=
    Units.ext (by rw [val_unitOfInvertible, hv1']; rfl)
  have hunit2 : unitOfInvertible (Q v2) = (-1 : (ZMod 3)ˣ) :=
    Units.ext (by rw [val_unitOfInvertible, hv2']; rfl)
  have hx1 : detSpinorNorm hQ (reflectionOrthogonal Q v1) =
      ((-1 : (ZMod 3)ˣ), (1 : Multiplicative (SquareClassGroup (ZMod 3)))) := by
    rw [detSpinorNorm_reflectionOrthogonal, hunit1, map_one]
    rfl
  have hx2 : detSpinorNorm hQ (reflectionOrthogonal Q v2) =
      ((-1 : (ZMod 3)ˣ), Multiplicative.ofAdd (squareClass (-1 : (ZMod 3)ˣ))) := by
    rw [detSpinorNorm_reflectionOrthogonal, hunit2, squareClassHom_apply, TauCeti.squareClass_def]
    rfl
  refine aux_subgroup_eq_top_of_mem ?_ ?_
  · exact MonoidHom.mem_range.mpr ⟨reflectionOrthogonal Q v1, hx1⟩
  · exact MonoidHom.mem_range.mpr ⟨reflectionOrthogonal Q v2, hx2⟩

theorem index_omegaGroup (hQ : Q.Nondegenerate) (h2 : 2 ≤ Module.finrank (ZMod 3) V) :
    (omegaGroup hQ).index = 4 := by
  rw [omegaGroup, Subgroup.index_ker, range_detSpinorNorm_eq_top hQ h2]
  have htop : Nat.card (⊤ : Subgroup
      ((ZMod 3)ˣ × Multiplicative (SquareClassGroup (ZMod 3)))) =
      Nat.card ((ZMod 3)ˣ × Multiplicative (SquareClassGroup (ZMod 3))) :=
    Nat.card_congr (Subgroup.topEquiv).toEquiv
  rw [htop, Nat.card_prod]
  have h1 : Nat.card ((ZMod 3)ˣ) = 2 := by
    rw [Nat.card_eq_two_iff' 1]
    exact ⟨(-1 : (ZMod 3)ˣ), by decide, fun y hy => (units_three y).resolve_left hy⟩
  have h2' : Nat.card (SquareClassGroup (ZMod 3)) = 2 := by
    rw [Nat.card_eq_two_iff' 0]
    exact ⟨squareClass (-1 : (ZMod 3)ˣ), sqNegOne_ne_zero,
      fun y hy => (sqClass_zmod3_eq_zero_or_sqNegOne y).resolve_left hy⟩
  have h3 : Nat.card (Multiplicative (SquareClassGroup (ZMod 3))) = 2 := by
    rw [Nat.card_eq_two_iff' 1]
    refine ⟨Multiplicative.ofAdd (squareClass (-1 : (ZMod 3)ˣ)), ?_, fun y hy => ?_⟩
    · intro h
      exact sqNegOne_ne_zero (by simpa using congrArg Multiplicative.toAdd h)
    · rcases sqClass_zmod3_eq_zero_or_sqNegOne (Multiplicative.toAdd y) with h | h
      · exact absurd (by rw [← ofAdd_toAdd y, h]; rfl : y = 1) hy
      · rw [← ofAdd_toAdd y, h]
  rw [h1, h3]

end CFSG.OddStandard.SmallF3.Omega

end

namespace CFSG.OddStandard.SmallF3.Omega

public theorem mul_self_eq_one_prod
    (a : (ZMod 3)ˣ × Multiplicative (TauCeti.SquareClassGroup (ZMod 3))) : a * a = 1 := by
  obtain ⟨u, b⟩ := a
  refine Prod.ext ?_ ?_
  · show u * u = 1
    rcases units_three u with h | h <;> rw [h] <;> decide
  · show b * b = 1
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_one]
    have h : (2 : ℕ) • Multiplicative.toAdd b = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2) 2 (Multiplicative.toAdd b),
        CharP.cast_eq_zero (ZMod 2) 2, zero_smul]
    simpa [two_nsmul] using h

end CFSG.OddStandard.SmallF3.Omega
