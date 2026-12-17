module

public import CFSG.Open.LocalVocabulary
import CFSG.Assembly.Defs
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

namespace CFSG.HardMathSupport.Cooperstein.Proving.K1
open Subgroup
open CFSG.Open (pCoreOf)
variable {G : Type} [Group G]

public theorem pCoreOf_two_pow {X : Subgroup G} {q : G} (hq : q ∈ pCoreOf 2 X) :
    ∃ k : ℕ, q ^ 2 ^ k = 1 := by
  rw [Quasithin.C2A3Orbits.pCoreOf_eq_map_pCore] at hq
  obtain ⟨y, hy, hyq⟩ := Subgroup.mem_map.1 hq
  obtain ⟨k, hk⟩ := (CFSG.pCore_isPGroup (p := 2) (G := ↥X)) ⟨y, hy⟩
  refine ⟨k, ?_⟩
  have hk' : y ^ 2 ^ k = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  rw [← hyq, ← map_pow, hk', map_one]

end CFSG.HardMathSupport.Cooperstein.Proving.K1
