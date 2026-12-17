module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive.Invol.SuEichler

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive
open Matrix
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial
variable {p : ℕ} {f : ℕ} {K : Type} [Field K] {r : ℕ} {ε : ℕ}

public theorem eichlerSU_congr (h : UnitaryFieldData p f K)
    {v v' w w' : HypIndex r ε → K} {γ γ' : K}
    (hv : v = v') (hw : w = w') (hγ : γ = γ')
    (p1 : hypForm h r ε v v = 0) (p2 : hypForm h r ε v w = 0)
    (p3 : γ + h.bar γ + hypForm h r ε w w = 0)
    (q1 : hypForm h r ε v' v' = 0) (q2 : hypForm h r ε v' w' = 0)
    (q3 : γ' + h.bar γ' + hypForm h r ε w' w' = 0) :
    eichlerSU h p1 p2 p3 = eichlerSU h q1 q2 q3 := by
  subst hv hw hγ
  exact Subtype.ext (Units.ext rfl)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive
