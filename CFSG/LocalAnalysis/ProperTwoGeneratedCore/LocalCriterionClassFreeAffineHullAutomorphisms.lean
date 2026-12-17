module

public import Mathlib.GroupTheory.Solvable

public noncomputable section

namespace CFSG.ProperTwoGeneratedCore.LocalCriterionClassFreeAffineHull

universe u v

@[expose] def innerAutomorphismSubgroup (L : Type u) [Group L] : Subgroup (MulAut L) :=
  (MulAut.conj : L →* MulAut L).range

instance innerAutomorphismSubgroup_normal (L : Type u) [Group L] :
    (innerAutomorphismSubgroup L).Normal := by
  constructor
  intro f hf a
  obtain ⟨l, rfl⟩ := hf
  refine ⟨a l, ?_⟩
  ext x
  change a l * x * (a l)⁻¹ = a (l * a.symm x * l⁻¹)
  simp

@[expose] def outerAutomorphismGroup (L : Type u) [Group L] :=
  MulAut L ⧸ innerAutomorphismSubgroup L

instance outerAutomorphismGroup_group (L : Type u) [Group L] :
    Group (outerAutomorphismGroup L) :=
  inferInstanceAs (Group (MulAut L ⧸ innerAutomorphismSubgroup L))

@[expose] def outerAutomorphismMap (L : Type u) [Group L] :
    MulAut L →* outerAutomorphismGroup L :=
  QuotientGroup.mk' (innerAutomorphismSubgroup L)

theorem outerAutomorphismMap_ker (L : Type u) [Group L] :
    (outerAutomorphismMap L).ker = innerAutomorphismSubgroup L := by
  exact QuotientGroup.ker_mk' (innerAutomorphismSubgroup L)

theorem automorphism_subgroup_isSolvable
    (L : Type u) [Group L] (A : Subgroup (MulAut L))
    [Group.IsSolvable (outerAutomorphismGroup L)]
    [Group.IsSolvable ((innerAutomorphismSubgroup L).subgroupOf A)] :
    Group.IsSolvable A := by
  apply Group.isSolvable_of_ker_le_range
    ((innerAutomorphismSubgroup L).subgroupOf A).subtype
    ((outerAutomorphismMap L).comp A.subtype)
  intro a ha
  refine ⟨⟨a, ?_⟩, rfl⟩
  change (a : MulAut L) ∈ innerAutomorphismSubgroup L
  have ha' : (a : MulAut L) ∈ (outerAutomorphismMap L).ker := ha
  rwa [outerAutomorphismMap_ker] at ha'

end CFSG.ProperTwoGeneratedCore.LocalCriterionClassFreeAffineHull

end

namespace CFSG

public theorem isCoatom_of_map_equiv' {X Y : Type} [Group X] [Group Y] (ψ : X ≃* Y)
    {H : Subgroup X} (h : IsCoatom (H.map ψ.toMonoidHom)) : IsCoatom H := by
  refine ⟨?_, fun K hK => ?_⟩
  · intro htop
    apply h.1
    rw [htop, Subgroup.map_top_of_surjective _ ψ.surjective]
  · have hψ : Function.Injective ψ.toMonoidHom := ψ.injective
    have hlt : H.map ψ.toMonoidHom < K.map ψ.toMonoidHom := by
      refine lt_of_le_of_ne (Subgroup.map_mono hK.le) ?_
      intro heq
      exact hK.ne (Subgroup.map_injective hψ heq)
    have htop := h.2 _ hlt
    apply Subgroup.map_injective hψ
    rw [htop, Subgroup.map_top_of_surjective _ ψ.surjective]

end CFSG

namespace CFSG
variable {G : Type} [Group G] [Finite G] {K : Subgroup G}

omit [Finite G] in
public theorem sh_derived_le : ⁅K, K⁆ ≤ K := Subgroup.commutator_le.2 fun _g₁ h₁ _g₂ h₂ =>
  mul_mem (mul_mem (mul_mem h₁ h₂) (inv_mem h₁)) (inv_mem h₂)

end CFSG
