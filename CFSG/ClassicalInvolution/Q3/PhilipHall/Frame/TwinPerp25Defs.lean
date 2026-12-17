module

public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.ClassicalInvolution.Asc77.WP2Defs
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CFSG.ClassicalInvolution.Q8P.Asc77.P25R

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Disconnected CFSG.ClassicalInvolution.Asc77

section Vocab

variable {G : Type} [Group G]

abbrev cA (S : Sylow 2 G) (R R' : Subgroup G) : Subgroup G :=
  (S : Subgroup G) ⊓ Subgroup.centralizer ((R ⊔ R' : Subgroup G) : Set G)

@[expose] def BadElt (z a : G) : Prop :=
  z ∉ zStarOf (Subgroup.centralizer ({a} : Set G))

@[expose] def BadSub (z : G) (D : Subgroup G) : Prop :=
  z ∉ zStarOf (Subgroup.centralizer (D : Set G))

theorem badSub_zpowers_iff (z a : G) : BadSub z (Subgroup.zpowers a) ↔ BadElt z a := by
  unfold BadSub BadElt
  rw [centralizer_zpowers']

end Vocab

end CFSG.ClassicalInvolution.Q8P.Asc77.P25R
