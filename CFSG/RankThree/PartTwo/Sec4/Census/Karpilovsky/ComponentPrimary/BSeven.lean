module

public import CFSG.RankThree.PartOne.MultRes.Glue
public import Certificates.Certificate291120
import CFSG.Shared.Monster.Existence.DLevelRank

public section

namespace CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.ComponentPrimary

open CFSG.SectionRank CFSG.SectionRank.Native CFSG.Blueprint CFSG.RankThree.PartOne.Mult
  CFSG.RankThree.PartOne.MultRes
open scoped commutatorElement

theorem sporadicKernelTrivial_b_seven :
    SporadicKernelTrivial .B 7 := by
  obtain ⟨x, y, h, hx, hy, hxy, hQ, hhx, hhy⟩ := Certificates.certificate291120
  have hcard : Nat.card (NativeSporadic.Carrier .B) = 4154781481226426191177580544000000 :=
    ComponentClassification.CatLeaf.card_nativeB'
  have : Finite (NativeSporadic.Carrier .B) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  exact sporadicKernelTrivial_of_carrier (kernelTrivial_of_square (by norm_num) hx hy hxy
    hQ (by rw [hcard]; decide) hhx hhy (by decide +revert))

end CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.ComponentPrimary
