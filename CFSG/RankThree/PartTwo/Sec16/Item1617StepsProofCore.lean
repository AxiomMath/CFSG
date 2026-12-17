module

import CFSG.GroupTheory.ElementaryAbelianTransport
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.RankThree.PartTwo.Sec13.Item13Models
public import CFSG.RankThree.PartTwo.Sec14.Notation
public import CFSG.RankThree.PartTwo.Sec15.Item153ClaimsTools
public import CFSG.RankThree.PartTwo.Sec16.Item167ProofCrit
public import CFSG.RankThree.PartTwo.Sec4.Notation

public section

namespace CFSG.RankThree.PartTwo.Sec16.Proof1617

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo
  CFSG.RankThree.PartTwo.Sec13 CFSG.RankThree.PartTwo.Sec14 CFSG.RankThree.PartTwo.Sec15
  CFSG.RankThree.PartTwo.Sec16 CFSG.GH74.GLS
open scoped Pointwise

noncomputable abbrev conjL {G : Type*} [Group G] (L : Subgroup G) {h : G}
    (hh : h ∈ Subgroup.normalizer (L : Set G)) : MulAut L :=
  L.normalizerMonoidHom ⟨h, hh⟩

theorem conjL_apply_coe {G : Type*} [Group G] (L : Subgroup G) {h : G}
    (hh : h ∈ Subgroup.normalizer (L : Set G)) (l : L) :
    ((conjL L hh l : L) : G) = h * l * h⁻¹ :=
  StandardType.GGRootNorm.coe_normalizerMonoidHom hh l

end CFSG.RankThree.PartTwo.Sec16.Proof1617
