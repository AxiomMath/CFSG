module

public import CFSG.ClassicalGroups.UnitaryFlag.HyperbolicData
public import CFSG.LocalAnalysis.QuasithinUnique.Defs
import CFSG.ClassicalGroups.UnitaryFlag.OrderSylow

namespace CFSG.Quasithin.Vol2.Ch11.SecD.BK10.U3
open Matrix
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K] {h : UnitaryFieldData p f K}

public theorem isSylowTwoOf_hyp (h : UnitaryFieldData 2 f K) :
    QuasithinUnique.IsSylowTwoOf (hypProjUnitriangular h 1 1) ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite K := h.finite
  obtain ⟨-, -, -, -, ⟨Q, hQ⟩, -, -⟩ := unitary_order_and_Sylow h (r := 1) (ε := 1) le_rfl le_rfl
  rw [← hQ]
  refine ⟨le_top, Q.isPGroup, ?_⟩
  change ¬ 2 ∣ (Q : Subgroup (hypPSU h 1 1)).relIndex ⊤
  rw [Subgroup.relIndex_top_right]
  exact Q.not_dvd_index

end CFSG.Quasithin.Vol2.Ch11.SecD.BK10.U3
