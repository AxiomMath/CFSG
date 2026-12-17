module

public import CFSG.Blueprint.ChevalleyWeyl

public noncomputable section

namespace CFSG.LieType.Chevalley

open CFSG.Blueprint.Chevalley

variable {τ : Tag} {R : Type*} [CommRing R]

theorem rootVec_single_eq (i : Fin τ.rank) :
    rootVec τ R (Pi.single i 1) = Finsupp.single (Sum.inr ⟨Pi.single i 1, isRoot_single τ i⟩) 1 :=
  dite_eq_left (isRoot_single τ i)

theorem rootVec_neg_single_eq (i : Fin τ.rank) :
    rootVec τ R (-Pi.single i 1) =
      Finsupp.single (Sum.inr ⟨-Pi.single i 1, isRoot_neg_single τ i⟩) 1 :=
  dite_eq_left (isRoot_neg_single τ i)

theorem xOp_mul_yOp_sub_apply_rootVec_single (i : Fin τ.rank) (c d : R) :
    (xOp τ R i c * yOp τ R i d - yOp τ R i d * xOp τ R i c) (rootVec τ R (Pi.single i 1)) =
      (2 * c * d + c ^ 2 * d ^ 2) • rootVec τ R (Pi.single i 1) + (c * d ^ 2) • hVec τ R i := by
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    HardMathSupport.Cooperstein.Coordinator.Survivors.xOp_rootVec_single_eq, yOp_apply_rootVec_single, map_add, map_add, map_smul, map_smul,
    HardMathSupport.Cooperstein.Coordinator.Survivors.xOp_rootVec_single_eq, Blueprint.Chevalley.xOp_hVec_self, HardMathSupport.Cooperstein.Coordinator.Survivors.xOp_rootVec_neg_single_eq]
  simp only [smul_add, smul_smul, add_smul]
  module

theorem smul_rootVec_single_add_smul_hVec_apply (i : Fin τ.rank) (a b : R) :
    (a • rootVec τ R (Pi.single i 1) + b • hVec τ R i) (Sum.inl i) = b := by
  simp [rootVec_single_eq, hVec]

theorem opposite_simple_root_noncommutativity
    (τ : Tag) (K : Type*) [Field K] :
    (∀ (i : Fin τ.rank) (c d : K),
      (xOp τ K i c * yOp τ K i d - yOp τ K i d * xOp τ K i c) (rootVec τ K (Pi.single i 1)) =
        (2 * c * d + c ^ 2 * d ^ 2) • rootVec τ K (Pi.single i 1) + (c * d ^ 2) • hVec τ K i) ∧
    (∀ (i : Fin τ.rank) (c d : K), c ≠ 0 → d ≠ 0 →
      (2 * c * d + c ^ 2 * d ^ 2) • rootVec τ K (Pi.single i 1) + (c * d ^ 2) • hVec τ K i ≠ 0) ∧
    (∃ g h : adjointGroup τ K, g * h ≠ h * g) ∧
    Nontrivial (adjointGroup τ K ⧸ Subgroup.center (adjointGroup τ K)) := by
  have hne : ∀ (i : Fin τ.rank) (c d : K), c ≠ 0 → d ≠ 0 →
      (2 * c * d + c ^ 2 * d ^ 2) • rootVec τ K (Pi.single i 1) + (c * d ^ 2) • hVec τ K i ≠ 0 :=
    fun i c d hc hd h => by
      have := congrArg (fun v : RootModule τ K => v (Sum.inl i)) h
      simp only [smul_rootVec_single_add_smul_hVec_apply, FunLike.coe_zero, Pi.zero_apply] at this
      exact mul_ne_zero hc (pow_ne_zero 2 hd) this
  have hnc : ∃ g h : adjointGroup τ K, g * h ≠ h * g := by
    let i : Fin τ.rank := ⟨0, by cases τ <;> decide⟩
    refine ⟨⟨xUnit τ K i 1, xUnit_mem_adjointGroup i 1⟩,
      ⟨yUnit τ K i 1, yUnit_mem_adjointGroup i 1⟩, fun h => ?_⟩
    have h' : xOp τ K i 1 * yOp τ K i 1 = yOp τ K i 1 * xOp τ K i 1 :=
      congrArg (fun g : adjointGroup τ K => ((g : ModGL τ K) : Module.End K (RootModule τ K))) h
    refine hne i 1 1 one_ne_zero one_ne_zero ?_
    rw [← xOp_mul_yOp_sub_apply_rootVec_single, h']
    simp
  refine ⟨xOp_mul_yOp_sub_apply_rootVec_single, hne, hnc, ?_⟩
  obtain ⟨g, h, hgh⟩ := hnc
  refine ⟨⟨(g : adjointGroup τ K ⧸ Subgroup.center (adjointGroup τ K)), 1, fun h1 => hgh ?_⟩⟩
  have hg : g ∈ Subgroup.center (adjointGroup τ K) := (QuotientGroup.eq_one_iff g).1 h1
  exact (Subgroup.mem_center_iff.1 hg h).symm

end CFSG.LieType.Chevalley
