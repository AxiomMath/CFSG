module

public import Mathlib.GroupTheory.PGroup
import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_2FinTools

namespace CFSG.QuasithinUnique.A5
open CFSG.QuasithinUnique
open CFSG.QuasithinUnique.Unc25G2
variable {K : Type} [Group K] [Finite K]

public theorem exists_conj_le {P F : Subgroup K} (hP : IsPGroup 2 P) (hPi : ¬ 2 ∣ P.index)
    (hF : IsPGroup 2 F) : ∃ g : K, F.map (MulAut.conj g).toMonoidHom ≤ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q, hFQ⟩ := hF.exists_le_sylow
  obtain ⟨c, hc⟩ := exists_conj_map_eq Q.isPGroup Q.not_dvd_index hP hPi
  exact ⟨c, hc ▸ Subgroup.map_mono hFQ⟩

end CFSG.QuasithinUnique.A5
