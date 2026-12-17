module

public import CFSG.RankThree.Co2.JUniqueM
public import Certificates.Certificate8106
public import Certificates.Certificate8108
public import Certificates.Certificate3014
public import Certificates.Certificate3019
public import Certificates.Certificate3026
public import Certificates.Certificate3028
public import Certificates.Certificate16022
public import Certificates.Certificate3054
public import Certificates.Certificate3115
import Certificates.Kernel.Co2J.Facts
public meta import CFSG.RankThree.Co2.Syl

public noncomputable section

open scoped Pointwise

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.RankThree.Co2

open CFSG.Monster CFSG.Monster.B.Co2 CFSG.Monster.B.Short CFSG.Monster.B.TwoA
  CFSG.Monster.B.TwoA.Census CFSG.Monster.B.TwoA.Co2Inv


theorem card_J : Nat.card (subW jWords) = 1024 := JM.card_J CertificateChecks.KernelSpor.Co2J.jFacts

instance : Finite (subW jWords) := Nat.finite_of_card_ne_zero (by rw [card_J]; norm_num)

theorem elemTwo_J : ElemTwo (subW jWords) := JM.elemTwo_J CertificateChecks.KernelSpor.Co2J.jFacts

theorem eq_J_of_elemTwo {A : Subgroup Cr}
    (hAT : A ≤ subW sylWords) (hA : ElemTwo A) (hcard : Nat.card A = 1024) : A = subW jWords :=
  JM.eq_J_of_elemTwo CertificateChecks.KernelSpor.Co2J.jFacts hAT hA hcard

theorem exists_conj_J_of_elemTwo {A : Subgroup Cr}
    (hA : ElemTwo A) (hcard : Nat.card A = 1024) :
    ∃ g : Cr, A = (subW jWords).map (MulAut.conj g).toMonoidHom :=
  JM.exists_conj_J_of_elemTwo CertificateChecks.KernelSpor.Co2J.jFacts hA hcard

end CFSG.RankThree.Co2
