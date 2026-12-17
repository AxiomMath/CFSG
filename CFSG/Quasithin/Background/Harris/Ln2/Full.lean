module

public import CFSG.Quasithin.Background.Harris.Ln2.Basic

public section

namespace CFSG.Quasithin.G11.Harris.Ln2

open Matrix

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem mem_of_actsAs_full {G W : Type} [Group G] [AddCommGroup W] [Module (ZMod 2) W]
    {L : Subgroup (GLV V)} {θ : ↥L ≃* G} {τ : Representation (ZMod 2) G W} {β : V ≃ₗ[ZMod 2] W}
    (h : ActsAs L θ τ β) (hτ : ∀ φ : W ≃ₗ[ZMod 2] W, ∃ g, ∀ w, τ g w = φ w) (γ : GLV V) :
    γ ∈ L := by
  obtain ⟨g, hg⟩ := hτ (β.symm.trans (γ.trans β))
  have : ((θ.symm g : ↥L) : GLV V) = γ := by
    ext v
    apply β.injective
    rw [h, MulEquiv.apply_symm_apply, hg]
    simp
  rw [← this]
  exact (θ.symm g).2

end CFSG.Quasithin.G11.Harris.Ln2
