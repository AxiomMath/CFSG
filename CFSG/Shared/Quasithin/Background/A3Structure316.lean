module

public import CFSG.Quasithin.Background.A3Structure316
public import CFSG.Quasithin.EmptyFaithful.A38c5FmDefs

namespace CFSG.Quasithin.A38c5.Fm

public theorem rank_residual_le {B : Finset (Fin 8)} :
    oPrimeResidualOf 3 (alternatingGroup (Fin 8) ⊓ PStab B) ≤ PStab B := by
  unfold oPrimeResidualOf
  rw [Subgroup.closure_le]
  intro y hy
  exact hy.1.2

end CFSG.Quasithin.A38c5.Fm
