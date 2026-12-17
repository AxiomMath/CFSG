module

public import CFSG.Sporadic.Schreier.TitsCert
public import Mathlib.GroupTheory.Solvable
import CFSG.GH74.GLS.Stage2.Signalizer.Odd87L29GWXa
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.RankThree.PartOne.KE.TitsFiveCentralizer

namespace CFSG.HardMathSupport.Dickson.SuzukiReeB
open CFSG.Sporadic.Schreier.Tits
set_option linter.unusedSectionVars false

public theorem isSolvable_centralizer_of_orderOf_five {x : titsD} (hx : orderOf x = 5) :
    Group.IsSolvable ↥(Subgroup.centralizer ({x} : Set titsD)) := by
  obtain ⟨R⟩ := (Sylow.nonempty : Nonempty (Sylow 2 ↥(Subgroup.centralizer ({x} : Set titsD))))
  have hR := (CFSG.RankThree.PartOne.KE.tits_five_centralizer_two_part_and_plane_centralizer_odd).2.1
    x hx R
  exact CFSG.GH74.GLS.Stage2.Signalizer.Odd87.L29GW.isSolvable_of_cyclic_sylow_two R
    (isCyclic_of_natCard_le_two hR)

end CFSG.HardMathSupport.Dickson.SuzukiReeB
