module

public import CFSG.LocalAnalysis.ComponentClassification.PSL3FourEnumSpec
public import CFSG.Sporadic.Schreier.TitsCert

namespace CFSG.StandardType.TitsGenerators
open CFSG.PSL3Four.Native
open CFSG.ComponentClassification.PSL3Four
open CFSG.Sporadic.Schreier.Tits (titsD titsDGen titsDArr)

public theorem tab_titsDGen {j : ℕ} (hj : j < 2) :
    TabRep (titsDArr j) (titsDGen j) :=
  ⟨AGLEmbeddingD2.tits_five_dArr_size j, fun i => CFSG.Sporadic.Schreier.Tits.titsDArr_rep hj i⟩

end CFSG.StandardType.TitsGenerators
