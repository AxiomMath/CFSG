module

public import CFSG.Quasithin.EmptyFaithful.Gold14610F618StructIso
public import CFSG.LocalAnalysis.ComponentClassification.M12CoverAut
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.Quasithin

open CFSG.ComponentClassification.OuterAutomorphisms

namespace Gold14610

namespace Struct

variable {D : Type} [Group D]

theorem idx2Data_of_isAutM12
    (h : F6.IsAutM12 D) : Idx2Data D := by
  obtain ⟨e⟩ := h
  have hsimple : IsSimpleGroup CFSG.Blueprint.NativeSporadic.M12 :=
    CFSG.Sporadic.Mathieu.fam_m12_simplicity.2.2
  have hinj : Function.Injective (MulAut.conj :
      CFSG.Blueprint.NativeSporadic.M12 →* MulAut CFSG.Blueprint.NativeSporadic.M12) :=
    conj_inj_of_center_bot CFSG.Sporadic.Schreier.m12_center_eq_bot'
  have eI : CFSG.Blueprint.NativeSporadic.M12 ≃* ↥(inner CFSG.Blueprint.NativeSporadic.M12) :=
    MonoidHom.ofInjective hinj
  have hidx : (inner CFSG.Blueprint.NativeSporadic.M12).index = 2 :=
    CFSG.ComponentClassification.M12Cover.card_outer
  refine Idx2Data.of_mulEquiv e (idx2Data_of_index_two hidx ?_ (Or.inl eI.symm.isSimpleGroup))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨eI.symm⟩))))))

end Struct

end Gold14610

end CFSG.Quasithin
