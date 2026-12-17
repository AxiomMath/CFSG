module

public import CFSG.LieType.Chevalley.BorelStructure
public import CFSG.LieType.Chevalley.WeylRoots

public noncomputable section

namespace CFSG.LieType.Chevalley

open CFSG.Blueprint.Chevalley

@[expose] def parabolicWeylGroup
    (τ : Tag) (J : Set (Fin τ.rank)) : Subgroup (WeylGroup τ) :=
  Subgroup.closure (simple τ '' J)

@[expose] def parabolicSubgroup
    (τ : Tag) (K : Type*) [Field K] (J : Set (Fin τ.rank)) :
    Subgroup (Module.End K (RootModule τ K))ˣ :=
  borelGroup τ K ⊔ Subgroup.closure ((fun j => weylElt τ K j 1) '' J)

theorem parabolicSubgroup_le_adjointGroup
    (τ : Tag) (K : Type*) [Field K]
    (J : Set (Fin τ.rank)) : parabolicSubgroup τ K J ≤ adjointGroup τ K := by
  have hB : borelGroup τ K ≤ adjointGroup τ K :=
    ((triangular_borel_structure τ K).2.2.2.2.2.2.2.2.2.2.2 K).1
  refine sup_le hB ((Subgroup.closure_le _).2 ?_)
  rintro _ ⟨j, -, rfl⟩
  exact weylElt_mem_adjointGroup j 1

end CFSG.LieType.Chevalley

end

namespace CFSG.LieType.Chevalley.C2E6Std
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped Pointwise

public theorem smul_eq_of_mem_parabolicWeylGroup
    {J : Set (Fin Tag.E6.rank)} {w : WeylGroup Tag.E6}
    (hw : w ∈ parabolicWeylGroup Tag.E6 J) {v : Fin Tag.E6.rank → ℤ}
    (hv : ∀ j ∈ J, ∑ k, Tag.E6.cartan j k * v k = 0) : w • v = v := by
  have hle : parabolicWeylGroup Tag.E6 J ≤ MulAction.stabilizer (WeylGroup Tag.E6) v := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, simple_smul, reflect, hv j hj, zero_smul,
      sub_zero]
  exact hle hw

end CFSG.LieType.Chevalley.C2E6Std
