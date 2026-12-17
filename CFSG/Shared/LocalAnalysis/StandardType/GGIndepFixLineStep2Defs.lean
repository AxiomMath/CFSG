module

public import CFSG.LocalAnalysis.StandardType.GGIndepFixLineStep2Defs
import CFSG.LocalAnalysis.StandardType.GGDepARefl

namespace CFSG.StandardType

public lemma l6f3_restrict_refl {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] (T : Submodule (ZMod p) V) (g : ↥(ggLinStab T))
    {c : V} (hcT : c ∈ T) {β : Module.Dual (ZMod p) V} (hβc : β c = 2)
    (hform : ∀ v, (g : V ≃ₗ[ZMod p] V) v = v - β v • c) :
    GGLinRefl (ggLinRestrictHom T g) := by
  have hform_t : ∀ w : ↥T, ggLinRestrictHom T g w =
      w - (β.comp T.subtype) w • (⟨c, hcT⟩ : ↥T) := by
    intro w
    apply Subtype.ext
    show ((ggLinRestrictHom T g w : ↥T) : V) =
      (w : V) - (β.comp T.subtype w) • c
    rw [l6f2_restrict_apply, hform]
    simp [LinearMap.comp_apply, Submodule.subtype_apply]
  have hβ'c' : (β.comp T.subtype) (⟨c, hcT⟩ : ↥T) = 2 := by
    simp [LinearMap.comp_apply, Submodule.subtype_apply, hβc]
  exact (ggDepA_linRefl_iff hp2 (ggLinRestrictHom T g)).mpr
    ⟨⟨c, hcT⟩, β.comp T.subtype, hβ'c', hform_t⟩

end CFSG.StandardType
