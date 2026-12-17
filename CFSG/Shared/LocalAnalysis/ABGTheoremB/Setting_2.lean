module

public import CFSG.LocalAnalysis.ABGTheoremB.Basic
import CFSG.LocalAnalysis.ABGTheoremB.Setting
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas

namespace CFSG.ABGTheoremB
open CFSG.ABGLocalTools
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem solvRadIn_le_solvRadIn [Finite G] {A H : Subgroup G} (hAH : A ≤ H)
    (hHA : H ≤ Subgroup.normalizer (A : Set G)) : solvRadIn A ≤ solvRadIn H := by
  set S := solvRadIn A with hS
  have hSA : S ≤ A := solvRadIn_le A
  have : (CFSG.solvableRadical A).Normal := solvableRadical_normal
  have hAS : A ≤ Subgroup.normalizer (S : Set G) := le_normalizer_map_subtype' A _
  have hSsolv : Group.IsSolvable S := isSolvable_solvRadIn A
  have hconj : ∀ g ∈ H, ∀ s ∈ S, g * s * g⁻¹ ∈ S := by
    intro g hg
    set W := S.map (MulAut.conj g).toMonoidHom with hW
    have hWA : W ≤ A := by
      rintro _ ⟨s, hs, rfl⟩
      exact (Subgroup.mem_normalizer_iff.mp (hHA hg) s).mp (hSA hs)
    have hAW : A ≤ Subgroup.normalizer (W : Set G) := by
      apply CFSG.subgroup_le_normalizer_of_conj_mem
      rintro ⟨a, ha⟩ _ ⟨s, hs, rfl⟩
      have ha' : g⁻¹ * a * g ∈ A := by
        have := (Subgroup.mem_normalizer_iff.mp (hHA (H.inv_mem hg)) a).mp ha
        simpa using this
      have hs' := (Subgroup.mem_normalizer_iff.mp (hAS ha') s).mp hs
      refine ⟨_, hs', ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    have hWsolv : Group.IsSolvable W :=
      Group.isSolvable_of_surjective
        (f := (S.equivMapOfInjective _ (MulAut.conj g).injective).toMonoidHom)
        (S.equivMapOfInjective _ (MulAut.conj g).injective).surjective
    have hle := le_solvRadIn_of_isSolvable hWA hAW hWsolv
    intro s hs
    exact hle ⟨s, hs, rfl⟩
  exact le_solvRadIn_of_isSolvable (hSA.trans hAH) (fun g hg => mem_normalizer_of_forall (hconj g hg))
    hSsolv

end CFSG.ABGTheoremB
