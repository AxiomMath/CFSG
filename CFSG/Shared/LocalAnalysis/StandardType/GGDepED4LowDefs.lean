module

public import CFSG.LocalAnalysis.StandardType.GGDepED4LowDefs
public import CFSG.LocalAnalysis.StandardType.GGTWKillXfer

namespace CFSG.StandardType

public lemma l05nKFconj_rF {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    (θ : V ≃ₗ[ZMod 3] GGDepAE 3 6) (rF : Fin 6 → V ≃ₗ[ZMod 3] V)
    (hrF : ∀ i v, θ (rF i v) = ggDepARefl (ggDepELh i) (ggDepELα i) (θ v)) (i : Fin 6) :
    l05nKXconj (p := 3) (N := 7) θ (rF i) = ggDepELrefl i := by
  apply LinearMap.ext; intro w
  rw [← θ.apply_symm_apply w, l05nKXconj_apply (p := 3) (N := 7) θ (rF i) (θ.symm w),
    hrF, θ.apply_symm_apply]
  rfl

end CFSG.StandardType
