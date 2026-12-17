module

public import CFSG.Timmesfeld.Outcome
public import CFSG.LieType.Simplicity.Classical
public import CFSG.LieType.Simplicity.ExceptionalConverse
public import CFSG.Sporadic.J2
import CFSG.Shared.LieType.Simplicity.ExceptionalConverse

public section

namespace CFSG.Timmesfeld

open CFSG.Blueprint CFSG.Assembly.LowTwoRank

theorem isSimpleGroup_of_outcome {G : Type} [Group G] (h : Outcome G) : IsSimpleGroup G := by
  rcases h with ⟨_, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ | ⟨_, _, -, -, h | h⟩ | ⟨_, -, h⟩ |
      ⟨_, -, _, -, h⟩ | h | h | h
  iterate 7 exact Evidence.isSimpleGroup_of_lieModel h
  · obtain ⟨e⟩ := h
    have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
    exact e.isSimpleGroup
  · obtain ⟨e⟩ := h
    have : IsSimpleGroup (NativeSporadic.Carrier .J2) := Sporadic.J2.isSimpleGroup_J2
    exact e.isSimpleGroup

end CFSG.Timmesfeld

end

namespace CFSG.ClassicalInvolution.Q3.TL4.S289
open CFSG
open CFSG.Open
open CFSG.Blueprint
open scoped commutatorElement
variable {Q : Type} [Group Q]

end CFSG.ClassicalInvolution.Q3.TL4.S289
