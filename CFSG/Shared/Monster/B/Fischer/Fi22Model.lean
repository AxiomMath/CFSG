module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.LocalAnalysis.ComponentInitial.AlternatingOuterBound
import CFSG.Monster.B.Fischer.Fi22Model

namespace CFSG.ComponentClassification.CatalogueOuterTwoPart
open CFSG.Blueprint
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)

public theorem card_outer_fi22 : Nat.card (Outer NativeSporadic.Fi22) = 2 := by
  obtain ⟨⟨e, -⟩, -⟩ := @CFSG.LocalAnalysis.ComponentInitial.outer_isomorphism
    NativeSporadic.Fi22 Monster.B.Fischer.fi22P Units.instGroup _ Monster.B.Fischer.fi22PermEquiv
  obtain ⟨f⟩ := Monster.B.Fischer.CTUC_Fi22_full_automorphism_permutation_model.2.2.2.2.2.2.2
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (MulAut Monster.B.Fischer.fi22P ⧸
    (MulAut.conj : Monster.B.Fischer.fi22P →* MulAut Monster.B.Fischer.fi22P).range) = 2
  rw [Nat.card_congr f.toEquiv]
  simp

end CFSG.ComponentClassification.CatalogueOuterTwoPart
