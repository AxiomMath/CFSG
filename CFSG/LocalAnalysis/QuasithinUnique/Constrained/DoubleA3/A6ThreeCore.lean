module

public import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.A6FactsCore

public section

namespace CFSG.QuasithinUnique.DoubleA3

open CFSG.QuasithinUnique.A6Facts

theorem aut_three_check : Core.autL.all (fun c =>
    Core.cpow c 3 != Core.cid || Core.pslLit.contains c) = true := by
  decide +kernel

end CFSG.QuasithinUnique.DoubleA3
