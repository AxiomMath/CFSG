module

public import CFSG.LocalAnalysis.StandardType.GGK1ADefs

public section

namespace CFSG.StandardType

lemma ggK1A_glEnd_eq_toLin {N : ℕ} {K : Type} [Field K] (g : GL (Fin N) K) :
    ggK1A_glEnd g = (Matrix.GeneralLinearGroup.toLin g : Module.End K (Fin N → K)) := by
  rw [ggK1A_glEnd]
  change Matrix.toLin' (g : Matrix (Fin N) (Fin N) K) = _
  rw [Matrix.GeneralLinearGroup.coe_toLin]
  rfl

lemma ggK1A_glEnd_injective {N : ℕ} {K : Type} [Field K] :
    Function.Injective (ggK1A_glEnd (N := N) (K := K)) :=
  fun _ _ h => Units.ext (Matrix.toLin'.injective h)

end CFSG.StandardType

end
