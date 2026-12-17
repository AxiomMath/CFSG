module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.LocalAnalysis.QuasithinUnique.Defs

namespace CFSG.QuasithinUnique.Vol2Native.L239
open CFSG.QuasithinUnique
open CFSG.ABGLocalTools

public theorem isSylowOf_top_of_sylowTwo {X : Type*} [Group X] [Finite X] {T H : Subgroup X}
    (hT : IsSylowTwoOf T H) : IsSylowOf 2 (T.subgroupOf H) (⊤ : Subgroup ↥H) := by
  have := Fact.mk Nat.prime_two
  rw [isSylowOf_iff]
  refine ⟨le_top, hT.2.1.comap_subtype, ?_⟩
  rw [Subgroup.relIndex_top_right]
  exact hT.2.2

end CFSG.QuasithinUnique.Vol2Native.L239
