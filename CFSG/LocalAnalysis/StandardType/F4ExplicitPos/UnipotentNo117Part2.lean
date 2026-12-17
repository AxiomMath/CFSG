module

public import CFSG.LocalAnalysis.StandardType.F4ExplicitPos.UnipotentNo117Part1

@[expose] public section

public noncomputable section

namespace CFSG.StandardType.F4ExplicitPos.UnipotentNo117
open CFSG.Blueprint.Chevalley CFSG.LieType CFSG.LieType.Chevalley
  CFSG.LieType.Steinberg.Adjoint
variable {τ : Tag}
variable {R : Type} [CommRing R] {φ : (Fin τ.rank → ℤ) →+ ℤ}

theorem positive_root_product_injectivity_w
    (R : Type) [CommRing R] {m : ℕ}
    (α : Fin m → Fin τ.rank → ℤ) (hα : Function.Injective α)
    (hpos : ∀ i, IsRoot τ (α i) ∧ 0 < height (α i)) :
    (∀ c : Fin m → R, (List.ofFn fun i => pinnedX τ R (α i) (c i)).prod ∈ posUnipotent τ R) ∧
      Function.Injective fun c : Fin m → R =>
        (List.ofFn fun i => pinnedX τ R (α i) (c i)).prod := by
  have hL : ∀ γ ∈ List.ofFn α, IsRoot τ γ ∧ 0 < height γ := by
    intro γ hγ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hγ
    exact hpos i
  have hprod : ∀ c : Fin m → R, (List.ofFn fun i => pinnedX τ R (α i) (c i)) =
      (List.ofFn α).map fun γ => pinnedX τ R γ (Function.extend α c 0 γ) := by
    intro c
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, hα.extend_apply]
  refine ⟨fun c => ?_, fun c c' h => ?_⟩
  · rw [hprod]
    exact pinnedX_list_prod_mem_posUnipotent _ hL _
  · simp only [hprod] at h
    funext i
    have := Chevalley.pinnedX_list_prod_injective (List.ofFn α) (List.nodup_ofFn.2 hα) hL _ _ h (α i)
      (List.mem_ofFn.2 ⟨i, rfl⟩)
    rwa [hα.extend_apply, hα.extend_apply] at this

end CFSG.StandardType.F4ExplicitPos.UnipotentNo117

end

end
