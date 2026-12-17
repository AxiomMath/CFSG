module

public import CFSG.Open.SignalizerFunctorDefs
import CFSG.Mathlib.GroupTheory.Sylow

public section

open CFSG.Open

namespace CFSG.SignalizerFunctorTheorem.NearModels

theorem signalizerFixedSubgroup_mulEquiv_of_orderOf_eq {X : Type*} [Group X] [Finite X] {p : ℕ}
    [Fact p.Prime] (hbound : ∀ P : Subgroup (MulAut X), IsPGroup p P → Nat.card P ∣ p)
    {f φ : MulAut X} (hf : orderOf f = p) (hφ : orderOf φ = p) :
    Nonempty (signalizerFixedSubgroup f ≃* signalizerFixedSubgroup φ) := by
  obtain ⟨Sf, hSf⟩ := exists_sylow_eq_zpowers hbound hf
  obtain ⟨Sφ, hSφ⟩ := exists_sylow_eq_zpowers hbound hφ
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (MulAut X) Sφ Sf
  have hconj : ∀ y : MulAut X, y ∈ Subgroup.zpowers f ↔ g⁻¹ * y * g ∈ Subgroup.zpowers φ := by
    intro y
    rw [← hSf, ← hSφ, ← hg, Sylow.coe_subgroup_smul,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp [MulAut.smul_def]
  have key : ∀ x : X, f x = x ↔ φ (g.symm x) = g.symm x := by
    intro x
    constructor
    · intro hx
      have hmem : g * φ * g⁻¹ ∈ Subgroup.zpowers f := by
        rw [hconj, show g⁻¹ * (g * φ * g⁻¹) * g = φ by group]
        exact Subgroup.mem_zpowers φ
      have h : g (φ (g.symm x)) = x := LocalAnalysis.GLTheoremA.FP.fix_of_mem_zpowers hmem hx
      simpa using congrArg g.symm h
    · intro hx
      have hmem : g⁻¹ * f * g ∈ Subgroup.zpowers φ := (hconj f).mp (Subgroup.mem_zpowers f)
      have h : g.symm (f (g (g.symm x))) = g.symm x := LocalAnalysis.GLTheoremA.FP.fix_of_mem_zpowers hmem hx
      simpa using h
  have hmap : (signalizerFixedSubgroup f).map g.symm.toMonoidHom = signalizerFixedSubgroup φ := by
    ext y
    rw [Subgroup.mem_map_equiv]
    change f (g y) = g y ↔ φ y = y
    simpa using key (g y)
  exact ⟨(g.symm.subgroupMap (signalizerFixedSubgroup f)).trans (MulEquiv.subgroupCongr hmap)⟩

end CFSG.SignalizerFunctorTheorem.NearModels
