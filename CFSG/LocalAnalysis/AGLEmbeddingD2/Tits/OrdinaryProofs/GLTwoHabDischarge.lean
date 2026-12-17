module

public import Mathlib.FieldTheory.Finite.Basic
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Tits.OrdinaryProofs.OvergroupLeaves
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs.GLTwoHabDischarge

theorem isMulCommutative_of_two_dvd_card_GL2 {F : Type} [Field F] [Finite F]
    (h : 2 ∣ Nat.card F) :
    ∀ S : Subgroup (GL (Fin 2) F), IsPGroup 2 S → IsMulCommutative S := by
  have : CharP F 2 := charP_two_of_two_dvd_card F h
  intro S hS
  exact CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs.OvergroupLeaves.isMulCommutative_of_isPGroup_two_GL2 hS

end CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs.GLTwoHabDischarge

end
