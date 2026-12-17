module

public import CFSG.GH74.GLS.Bg.TwoGroups.Models
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.OddStandard.ThmC
open CFSG
open CFSG.GH74.GLS.Bg.TwoGroups

public theorem T_nonabelian : ∃ u v : SylSL3_4, u * v ≠ v * u := by
  refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, fun h => ?_⟩
  have := congrArg UT3.c h
  simp [UT3.mul_def] at this

end CFSG.OddStandard.ThmC
