
module

public import CFSG.Monster.B.Fischer.InducedChecksBase

public import CFSG.Monster.B.Fischer.InducedEncoding
public meta import CFSG.Monster.B.Fischer.InducedEncoding
public import CFSG.Monster.B.Fischer.InducedChecksInputs
public import Certificates.Certificate3034
import Certificates.Kernel.MonsterB.Ind3034.Final

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Monster.B.Fischer

open CFSG.Monster.Code CFSG.Monster.B.Classical.Mog22 CFSG.Monster.B.TwoA CFSG.Sporadic.Mathieu

theorem check_Z : ∀ g < 2, ∀ i < 77,
    dFind (wordCat (kappaWord g i)) < dCert.pts.size ∧
    (dCert.pts[dFind (wordCat (kappaWord g i))]!).extract 0 22 = wordCat (kappaWord g i) ∧
    zFib g i < 77 ∧ ∀ q < 32, (indM22Gen g)[1046 + 32 * i + q]! =
      1046 + 32 * zFib g i + (dCert.pts[dFind (wordCat (kappaWord g i))]!)[22 + q]! := by
  intro g hg i hi
  have h := KC.Ind3034.check_Z
  simp only [List.all_eq_true, List.mem_range] at h
  have h1 := h g hg i hi
  simp only [zCheckOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

end CFSG.Monster.B.Fischer
