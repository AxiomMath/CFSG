module

public import CFSG.LocalAnalysis.ComponentClassification.PSL3FourEnumSpec
public import CFSG.Monster.B.Co2.PermArr

namespace CFSG.Sporadic.SuzRecog.C1Model
open CFSG.Monster.B.Co2
open CFSG.PSL3Four.Native
open CFSG.ComponentClassification.PSL3Four
set_option linter.unusedSectionVars false

public theorem tabRep_comp' {n : ℕ} {t s : Tab} {g h : Equiv.Perm (Fin n)} (ht : Rep n t g)
    (hs : Rep n s h) : TabRep (comp n t s) (g * h) :=
  ⟨Array.size_ofFn, fun i => by
    rw [TabRep.comp_getElem!, hs i, ht (h i), Equiv.Perm.mul_apply]⟩

end CFSG.Sporadic.SuzRecog.C1Model
