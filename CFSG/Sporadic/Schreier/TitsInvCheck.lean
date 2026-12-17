module

public import CFSG.Sporadic.Schreier.TitsAbelCheck
public meta import CFSG.Sporadic.Schreier.TitsData
public meta import CFSG.Sporadic.Schreier.TitsArrays
public meta import CFSG.Sporadic.Schreier.TitsBasic
public meta import CFSG.Sporadic.Schreier.TitsLocalCheck
public meta import CFSG.Sporadic.Schreier.TitsEnum
public meta import CFSG.Sporadic.Schreier.TitsAbelCheck
public meta import Certificates.Data.CFSGNative.Schreier.Check
public meta import Certificates.Data.CFSGNative.MonsterB.Co2Chain
public meta import Certificates.Data.CFSGNative.MonsterB.Co2Data
public import CFSG.Sporadic.Schreier.TitsInvCheckInputs
public import Certificates.Certificate2266

public section

namespace CFSG.Sporadic.Schreier.Tits

open CFSG.Certificates.Native CFSG.Monster.B.Co2.Native

theorem titsFix_check :
    (∀ p < 1755, titsTArr[p]! = p → p ∈ titsFixWords.map Prod.fst) ∧
    titsFixWords.all (fun pw => lettersOK 13 pw.2 &&
      (wordArr 1755 titsDerivedArrs pw.2)[0]! == pw.1 &&
      isInvA 1755 (wordArr 1755 titsDerivedArrs pw.2)
        (invCand 1755 (wordArr 1755 titsDerivedArrs pw.2))) = true ∧
    all5 1755 titsHLevels (fun a => isInvA 1755 a (invCand 1755 a) &&
      titsExcl.all fun y => !eqA 1755 (conjArr a titsTArr) y) = true ∧
    all5 1755 titsHLevels (fun a => !commA a titsTArr || anyEq titsCHt a) = true ∧
    titsCHt.length = 512 ∧
    titsCHt.all (fun c => isInvA 1755 c (invCand 1755 c) && commA c titsTArr && inH c) = true ∧
    titsCHt.Pairwise (fun a b => eqA 1755 a b = false) :=
  Certificates.certificate2266.2.2.1

end CFSG.Sporadic.Schreier.Tits
