module

public import CFSG.Assembly.Defs
public import CFSG.LocalAnalysis.GLTheoremB.Defs

public section

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB

variable {G : Type} [Group G]

@[expose] def oTwoPrimeTwo (X : Subgroup G) : Subgroup G :=
  ((CFSG.pCore 2 (↥X ⧸ GLAPPrimeCore 2 ↥X)).comap
    (QuotientGroup.mk' (GLAPPrimeCore 2 ↥X))).map X.subtype

@[expose] def layerPreimage (X : Subgroup G) : Subgroup G :=
  GLAPLayer 2 X ⊔ oTwoPrimeTwo X

@[expose] def centerOf (P : Subgroup G) : Subgroup G :=
  (Subgroup.center ↥P).map P.subtype

@[expose] def IsUGroup [Finite G] (p : ℕ) (P U : Subgroup G) : Prop :=
  U ≤ P ∧ P ≤ Subgroup.normalizer (U : Set G) ∧ IsPPlane p U ∧
    (1 < pRank p (centerOf P) → U ≤ centerOf P)

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

end

namespace CFSG.RankThree.PartTwo.Sec18.Item187Proof
open CFSG
open CFSG.HardMathSupport.Solomon.UniquenessMaximal
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_centerOf_iff {J : Subgroup G} {x : G} :
    x ∈ centerOf J ↔ x ∈ J ∧ ∀ y ∈ J, x * y = y * x := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c.2, fun y hy => ?_⟩
    have h := Subgroup.mem_center_iff.mp hc ⟨y, hy⟩
    exact (congrArg Subtype.val h).symm
  · rintro ⟨hx, hc⟩
    refine ⟨⟨x, hx⟩, Subgroup.mem_center_iff.mpr fun g => ?_, rfl⟩
    exact Subtype.ext (hc g.1 g.2).symm

end CFSG.RankThree.PartTwo.Sec18.Item187Proof
