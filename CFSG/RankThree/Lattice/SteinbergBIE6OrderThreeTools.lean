module

public import CFSG.RankThree.E6.LargePrimeStabilizers

public noncomputable section

namespace CFSG.RankThree.Lattice

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.RankThree.E6 RootSpace

theorem exists_smul_rootKernel_eq_parabolicRoots {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (z : Fin Tag.E6.rank → ZMod p) :
    ∃ u : WeylGroup Tag.E6, ∃ J : Set (Fin Tag.E6.rank),
      (u • ·) '' rootKernel z = parabolicRoots Tag.E6 J ∧ (z ≠ 0 → J ≠ Set.univ) := by
  classical
  have : Fintype (dualWeylStabilizer z) := Fintype.ofFinite _
  set r := avgColumn (dualWeylStabilizer z) (intLift z)
  have hkey : ∀ α, IsRoot Tag.E6 α → (charVal r α = 0 ↔ α ∈ rootKernel z) := fun α hα =>
    charVal_avgColumn_eq_zero_iff le_rfl (fun _ h => rootReflection_mem_dualWeylStabilizer h)
      (card_subgroup_ne_zero hp5 _) hα
  obtain ⟨w₁, Y, hY, hy'⟩ := exists_weylAct_mem_dominantCone (dualVector r)
  set u := w₁⁻¹ with hu
  have huy : weylAct Tag.E6 u (dualVector r) = Y := by
    rw [hy', ← weylAct_mul_apply, hu, inv_mul_cancel, map_one, LinearIsometryEquiv.coe_one, id]
  set J : Set (Fin Tag.E6.rank) := {i | inner ℝ (ofLattice (Pi.single i 1)) Y = 0} with hJdef
  have hinner : ∀ α : Fin Tag.E6.rank → ℤ,
      inner ℝ (ofLattice (u • α)) Y = ((charVal r α : ℤ) : ℝ) := fun α => by
    rw [← huy, ← weylAct_ofLattice, LinearIsometryEquiv.inner_map_map,
      inner_ofLattice_dualVector]
  have hΦ : (u • ·) '' rootKernel z = parabolicRoots Tag.E6 J := by
    ext β
    constructor
    · rintro ⟨α, hα, rfl⟩
      refine ⟨IsRoot.smul hα.1 u, fun i hi => ?_⟩
      have h0 : inner ℝ (ofLattice (u • α)) Y = 0 := by
        rw [hinner, (hkey α hα.1).2 hα, Int.cast_zero]
      exact (inner_root_eq_zero_iff hY (IsRoot.smul hα.1 u)).1 h0 i hi
    · rintro ⟨hβ, hsupp⟩
      have h0 : inner ℝ (ofLattice β) Y = 0 :=
        (inner_root_eq_zero_iff hY hβ).2 fun i hi => hsupp i hi
      refine ⟨u⁻¹ • β, ?_, smul_inv_smul u β⟩
      have hα : IsRoot Tag.E6 (u⁻¹ • β) := IsRoot.smul hβ u⁻¹
      refine (hkey _ hα).1 ?_
      have := hinner (u⁻¹ • β)
      rw [smul_inv_smul, h0] at this
      exact_mod_cast this.symm
  refine ⟨u, J, hΦ, fun hz hJ => hz ?_⟩
  have hall : ∀ γ, IsRoot Tag.E6 γ → γ ∈ rootKernel z := by
    intro γ hγ
    have hmem : u • γ ∈ parabolicRoots Tag.E6 J :=
      ⟨IsRoot.smul hγ u, fun i hi => absurd (hJ ▸ Set.mem_univ i) hi⟩
    rw [← hΦ] at hmem
    obtain ⟨α, hα, he⟩ := hmem
    rw [smul_left_cancel_iff] at he
    exact he ▸ hα
  funext i
  rw [Pi.zero_apply, ← charVal_single z i]
  exact (hall _ (isRoot_single Tag.E6 i)).2

end CFSG.RankThree.Lattice
