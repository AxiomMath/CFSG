module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.P1ThreeSporOrders
public import CFSG.LocalAnalysis.ComponentClassification.GSThmB7QPUSporSRNum

namespace CFSG.ComponentClassification.CatFC
open CFSG
open CFSG.ComponentClassification.GSThmB.QPUSpor (sporOrder sporFactors)

public theorem sporOrder_eq_sporOrd (s : TauCeti.SporadicName) :
    sporOrder s = AGLEmbedding.sporOrd s := by
  cases s <;> norm_num [sporOrder, sporFactors, AGLEmbedding.sporOrd]

end CFSG.ComponentClassification.CatFC
