module

public import CFSG.HardMathSupport.Solomon.Coordinator.LayerCentralFix
public import CFSG.LieType.Chevalley.E6CanonicalFieldGraphFixed

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp.ExcCopy
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Solomon.Coordinator
variable {K : Type} [Field K] [Finite K]

public theorem exists_fixed_structure (τ : Tag) (σ : K ≃+* K) :
    ∃ ι : adjointGroup τ (fixSubfield σ) →* adjointGroup τ K, Function.Injective ι ∧
      ι.range ≤ fixSubgroup (entrywiseAdjointAut τ σ) ∧
      ∃ _ : (ι.range.subgroupOf (fixSubgroup (entrywiseAdjointAut τ σ))).Normal,
        Group.IsSolvable (↥(fixSubgroup (entrywiseAdjointAut τ σ)) ⧸
          ι.range.subgroupOf (fixSubgroup (entrywiseAdjointAut τ σ))) := by
  classical
  have : Finite (ModGL τ K) := finite_modGL
  obtain ⟨-, hinj, -, hJΓ, -, hJnormal, hcomm⟩ :=
    Chevalley_coordinate_field_fixed_normal_subgroup τ K σ
  have hΓnorm : entrywiseFixedGroup τ σ ≤
      Subgroup.normalizer (fixedFieldImage τ σ : Set (ModGL τ K)) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hJΓ).1 hJnormal
  have hfix : ∀ x : adjointGroup τ K,
      x ∈ fixSubgroup (entrywiseAdjointAut τ σ) ↔
        (x : ModGL τ K) ∈ entrywiseFixedGroup τ σ := fun x => by
    rw [mem_fixSubgroup, mem_entrywiseFixedGroup]
    constructor
    · intro h
      exact ⟨x.2, (coe_entrywiseAdjointAut τ σ x).symm.trans (congrArg Subtype.val h)⟩
    · rintro ⟨-, h⟩
      exact Subtype.ext ((coe_entrywiseAdjointAut τ σ x).trans h)
  let ι : adjointGroup τ (fixSubfield σ) →* adjointGroup τ K :=
    ((baseChangeGL (τ := τ) (fixSubfield σ).subtype).comp
      (adjointGroup τ (fixSubfield σ)).subtype).codRestrict (adjointGroup τ K)
      fun u => baseChangeGL_mem_adjointGroup _ u.2
  have hι : ∀ u, (ι u : ModGL τ K) =
      baseChangeGL (fixSubfield σ).subtype (u : ModGL τ (fixSubfield σ)) := fun _ => rfl
  have hrange : ∀ x : adjointGroup τ K,
      x ∈ ι.range ↔ (x : ModGL τ K) ∈ fixedFieldImage τ σ := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, (hι u).symm⟩
    · rintro ⟨u, hu, hux⟩
      exact ⟨⟨u, hu⟩, Subtype.ext (by rw [hι]; exact hux)⟩
  have hJle : ι.range ≤ fixSubgroup (entrywiseAdjointAut τ σ) := fun x hx =>
    (hfix x).2 (hJΓ ((hrange x).1 hx))
  have hJn : (ι.range.subgroupOf (fixSubgroup (entrywiseAdjointAut τ σ))).Normal := by
    refine (Subgroup.normal_subgroupOf_iff_le_normalizer hJle).2 fun g hg => ?_
    rw [Subgroup.mem_normalizer_iff]
    intro h
    rw [hrange, hrange]
    exact Subgroup.mem_normalizer_iff.1 (hΓnorm ((hfix g).1 hg)) (h : ModGL τ K)
  have hsol : Group.IsSolvable
      (↥(fixSubgroup (entrywiseAdjointAut τ σ)) ⧸
        ι.range.subgroupOf (fixSubgroup (entrywiseAdjointAut τ σ))) := by
    refine Group.isSolvable_of_comm fun a b => ?_
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H y => ?_
    have hx : ((x : adjointGroup τ K) : ModGL τ K) ∈ entrywiseFixedGroup τ σ :=
      (hfix x.1).1 x.2
    have hy : ((y : adjointGroup τ K) : ModGL τ K) ∈ entrywiseFixedGroup τ σ :=
      (hfix y.1).1 y.2
    have hq := hcomm (QuotientGroup.mk ⟨_, hx⟩) (QuotientGroup.mk ⟨_, hy⟩)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
      Subgroup.mem_subgroupOf] at hq
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf,
      hrange]
    exact hq
  exact ⟨ι, fun a b hab => Subtype.ext (hinj (by rw [← hι a, ← hι b, hab])), hJle, hJn, hsol⟩

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp.ExcCopy
