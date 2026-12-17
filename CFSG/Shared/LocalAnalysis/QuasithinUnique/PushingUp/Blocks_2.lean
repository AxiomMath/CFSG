module

public import CFSG.LocalAnalysis.QuasithinUnique.PushingUp.Blocks

namespace CFSG.AGLEmbeddingD2.McLaughlin.FiveThreeAlt
open CFSG.QuasithinUnique

public theorem mem_evenWeight_iff (e : Fin 7 → ZMod 2) : e ∈ evenWeight 7 ↔ ∑ k, e k = 0 := by
  rw [evenWeight, AddMonoidHom.mem_ker]
  rfl

end CFSG.AGLEmbeddingD2.McLaughlin.FiveThreeAlt
