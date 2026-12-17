module

public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.QuasithinUnique.Defs
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.GroupTheory.Index

public section

namespace CFSG.Quasithin.H13.NF314pt

open CFSG.QuasithinUnique

variable {G : Type} [Group G] [Finite G]

theorem isSylowTwoOf_sup_of_normalizer {A B S : Subgroup G} (hB2 : IsPGroup 2 B)
    (hBA : B ≤ Subgroup.normalizer (A : Set G)) (hS : IsSylowTwoOf S A) (hSB : S ≤ B) :
    IsSylowTwoOf B (A ⊔ B) := by
  refine ⟨le_sup_right, hB2, ?_⟩
  show ¬ 2 ∣ B.relIndex (A ⊔ B)
  rw [burnsideF429_relIndex_sup hBA]
  intro h
  apply hS.2.2
  exact h.trans (Subgroup.relIndex_dvd_of_le_left A (le_inf hS.1 hSB))

end CFSG.Quasithin.H13.NF314pt
