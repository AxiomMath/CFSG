module

public import CFSG.RankThree.PartTwo.KFacts.K73Recognition
public import CFSG.RankThree.PartTwo.Sec10.Item108
import CFSG.Mathlib.GroupTheory.GroupAction.ConjAct

public section

namespace CFSG.RankThree.PartTwo.Sec10

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo

@[expose] def Item102 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup G) (c : G) (L : Subgroup G) (a : G)
    (R : Subgroup G), Sec10Std G A c L a R →
      Subgroup.closure {y | y ∈ R ∧ y ^ 3 = 1} = Subgroup.zpowers a ⊔ sec10D c R L ∧
      (∃ e ∈ R ⊓ L, KFacts.WreathData e a ∧
        Subgroup.closure {e, a} = Subgroup.zpowers a ⊔ (R ⊓ L)) ∧
      c ∉ Subgroup.zpowers a ⊔ (R ⊓ L) ∧
      ((R ⊓ Sec4.thetaQuotCentralizer L = Subgroup.zpowers c ∧
          R = Subgroup.zpowers a ⊔ sec10D c R L) ∨
        ((∀ σ : MulAut R, ((Subgroup.zpowers c).subgroupOf R).map σ.toMonoidHom =
            (Subgroup.zpowers c).subgroupOf R) ∧
          CFSG.ABGLocalTools.IsSylowOf 3 R ⊤))

section Hyp

variable {G : Type} [Group G] [Finite G]

end Hyp

end CFSG.RankThree.PartTwo.Sec10
