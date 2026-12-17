module

public import CFSG.LieType.Chevalley.SignKernelStabilizer

public section

namespace CFSG.StandardType.SCFourCover

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.Adjoint

variable {τ : Tag} {M : Type*}
  [CommGroup M] {χ : Multiplicative (Fin τ.rank → ℤ) →* M}

theorem smul_mem_componentRoots_of_mem_kernelWeylGroup {i : KernelComponent χ}
    {γ : Fin τ.rank → ℤ} (hγ : γ ∈ componentRoots χ i) {w : WeylGroup τ}
    (hw : w ∈ kernelWeylGroup χ) : w • γ ∈ componentRoots χ i := by
  revert γ
  induction hw using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨v, j, hα, rfl⟩ := hx
    intro γ hγ
    rw [conj_simple_eq_rootReflection]
    exact rootReflection_smul_mem_componentRoots_classStab hα hγ
  | inv_mem x hx =>
    obtain ⟨v, j, hα, rfl⟩ := hx
    intro γ hγ
    rw [conj_simple_eq_rootReflection, rootReflection_inv hα.1]
    exact rootReflection_smul_mem_componentRoots_classStab hα hγ
  | one => exact fun hγ => by rwa [one_smul]
  | mul x y _ _ hx hy => exact fun hγ => by rw [mul_smul]; exact hx (hy hγ)

end CFSG.StandardType.SCFourCover
