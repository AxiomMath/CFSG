module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagData
public import CFSG.LocalAnalysis.QuasithinUnique.Defs
import CFSG.LocalAnalysis.ComponentInitial.LinearFlagOrder

namespace CFSG.Quasithin.E9P2.FinInst
open CFSG.QuasithinUnique
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix

public theorem isSylowTwoOf_unitriangular {n : ℕ} (hn : 1 ≤ n) :
    IsSylowTwoOf (unitriangular n (ZMod 2)) ⊤ := by
  obtain ⟨P, hP⟩ := exists_sylow_unitriangular (K := ZMod 2) 2 hn
  rw [← hP]
  exact HardMathSupport.Curtis.NaturalModuleCensus.isSylowTwoOf_top_of_sylow' P

end CFSG.Quasithin.E9P2.FinInst

namespace CFSG.Quasithin.SBc7
open CFSG.QuasithinUnique
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

public theorem isSylowTwoOf_unitriangular_three {F : Type} [Field F] [Finite F] [CharP F 2] :
    IsSylowTwoOf (unitriangular 3 F) ⊤ := by
  obtain ⟨P, hP⟩ := exists_sylow_unitriangular (K := F) 2 (n := 3) (by norm_num)
  rw [← hP]
  refine ⟨le_top, P.isPGroup, ?_⟩
  show ¬ 2 ∣ (P : Subgroup (Matrix.SpecialLinearGroup (Fin 3) F)).relIndex ⊤
  rw [Subgroup.relIndex_top_right]
  exact P.not_dvd_index

end CFSG.Quasithin.SBc7
