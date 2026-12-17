module

public import CFSG.LocalAnalysis.StandardType.GGQ2OrthBlocksDefs
import CFSG.Mathlib.Data.Fin.Basic

namespace CFSG.StandardType.GGQ2Frame.OrthBlocks
variable {t : ℕ} {δ : Fin 2}

public lemma otb_mem_liftSupport_castAdd {S : Finset (Fin t)} {a : Fin t} :
    Fin.castAdd δ.val a ∈ liftSupport t δ S ↔ a ∈ S := by
  simp only [liftSupport, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨b, hb, hba⟩ | ⟨b, hba⟩)
    · exact (Fin.castAdd_inj.mp hba.symm ▸ hb)
    · exact absurd hba.symm (castAdd_ne_natAdd' a b)
  · intro ha
    exact Or.inl ⟨a, ha, rfl⟩

end CFSG.StandardType.GGQ2Frame.OrthBlocks
