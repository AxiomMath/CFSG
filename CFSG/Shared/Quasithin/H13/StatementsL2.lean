module

public import CFSG.Quasithin.Background.B4ModelsIso
public import CFSG.Quasithin.H13.StatementsL2
import CFSG.Quasithin.Background.G64Realize

namespace CFSG.Quasithin.H13.A6

public theorem altCoreModel_faithful {n : ℕ} (hn : 3 ≤ n) : (altCoreModel n).Faithful := by
  intro (σ : ↥(alternatingGroup (Fin n))) hσ
  exact Subtype.ext (G64.symCore_faithful hn (σ : Equiv.Perm (Fin n)) hσ)

end CFSG.Quasithin.H13.A6
