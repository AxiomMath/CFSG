module

public import Certificates.Data.CFSGNative.J3.Data
public import Certificates.Data.CFSGNative.SmallOddCore.Check
public meta import Certificates.Data.CFSGNative.J3.Data
public meta import Certificates.Data.CFSGNative.SmallOddCore.Check

public section

namespace CFSG.ClassicalInvolution.J3Data

open CFSG.Sporadic.J3.Native CFSG.Monster.B.Co2.Native CFSG.Sporadic.SmallOddCore.Native

@[expose] def abArr : Array (Array Nat) := #[natArr (Data.tA j3Data), natArr (Data.tB j3Data)]

@[expose] def abInv : Array (Array Nat) := abArr.map (invCand 20520)

@[expose] def kWordsAB : List (List Int) :=
  [
    [-2, -2, -1, -2, -2, -1, -2, -2, -1, -2, -2, -1, -2, -1, -2, -1, -2, -2, -1,
      -2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -2, -1, 2, 1, 2, 1, 2, 1, 2,
      2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1,
      2],
    [-2, -2, -1, -2, -2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -2, -1, -2, -1, -2,
      -1, -2, -1, -2, -2, -1, -2, -1, -2, -2, -1, -2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1,
      2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2]]

@[expose] def kStrong : Array (Array Nat) := (kWordsAB.map (wordA 20520 abArr abInv)).toArray

@[expose] def kInv : Array (Array Nat) := kStrong.map (invCand 20520)

@[expose] def kDeriv : Array (List Int) := #[[], []]

@[expose] def kBase : Array Nat := #[0, 1, 2]

@[expose] def uWordsK : List (List Int) :=
  [
    [1, 2, 1, -2, 1, 2],
    [1, -2, 1, -2, 1, 2],
    [2, 2],
    [1, 1, 2, 2, 1, 1, 2, 2, 1]]

@[expose] def uStrong : Array (Array Nat) := (uWordsK.map (wordA 20520 kStrong kInv)).toArray

@[expose] def uDeriv : Array (List Int) := #[[], [], [], []]

@[expose] def uBase : Array Nat := #[0]

@[expose] def sWordsK : List (List Int) :=
  [
    [-2, 1, 1, -2, 1, -2, 1, 1, 1],
    [2, 2, -1, 2, 1],
    [1, -2, -2, -1],
    [2, 1, 1, 2, -1, -2, 1, 2]]

@[expose] def sStrong : Array (Array Nat) := (sWordsK.map (wordA 20520 kStrong kInv)).toArray

@[expose] def sDeriv : Array (List Int) := #[[], [], [], []]

@[expose] def sBase : Array Nat := #[0, 1, 2]

@[expose] def conjWordsAB : List (List Int) :=
  [
    [2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2,
      1, 2, 2, 1, 2, 2],
    [2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2,
      1, 2, 1, 2],
    [2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1,
      2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2],
    [2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2,
      1, 2, 2, 1, 2],
    [],
    [2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1,
      2, 1, 2, 2, 1, 2, 1, 2, 1, 2],
    [2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2],
    [2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2,
      1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2],
    [2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1,
      2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2],
    [2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2,
      2, 1, 2, 2, 1, 2, 2],
    [2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1,
      2, 2, 1, 2, 2, 1, 2, 2],
    [2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1,
      2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2],
    [2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2,
      1, 2, 2, 1, 2, 2],
    [2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2],
    [2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2,
      1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2],
    [2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2],
    [2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2,
      1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2],
    [2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1,
      2, 2, 1, 2, 2, 1, 2, 2, 1, 2],
    [2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2],
    [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1,
      2, 1, 2, 1, 2, 1, 2, 1, 2],
    [2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1,
      2, 1, 2, 2, 1, 2, 1, 2, 1, 2],
    [2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2,
      1, 2, 1, 2, 2, 1, 2, 1, 2],
    [2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2,
      1, 2, 2, 1, 2, 1, 2, 1, 2, 2],
    [2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2],
    [2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2,
      1, 2, 1, 2],
    [2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2,
      1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2],
    [2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2],
    [2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1,
      2, 1, 2],
    [2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2,
      1, 2, 1, 2, 1, 2],
    [2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1,
      2, 1, 2],
    [2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2,
      1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2],
    [2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2,
      1, 2, 1, 2],
    [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2,
      1, 2],
    [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2,
      1, 2, 1, 2, 2, 1, 2, 2, 1, 2],
    [2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2]]

@[expose] def conjInvols : List (Array Nat) :=
  conjWordsAB.map fun w =>
    let c := wordA 20520 abArr abInv w
    compA 20520 (compA 20520 c abArr[0]!) (invCand 20520 c)

end CFSG.ClassicalInvolution.J3Data

end

namespace CertificateChecks.KernelSchreierFam.J3CqBind
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.J3Data

public theorem kWords_len : kWordsAB.length = 2 := rfl

end CertificateChecks.KernelSchreierFam.J3CqBind

namespace CertificateChecks.KernelSchreierFam.J3CqBind
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.J3Data

public theorem sWords_len : sWordsK.length = 4 := rfl

end CertificateChecks.KernelSchreierFam.J3CqBind

namespace CertificateChecks.KernelSchreierFam.J3CqBind
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.J3Data
open CFSG.Monster.B.Co2.Native

public theorem kStrong_size : kStrong.size = 2 := by
  unfold kStrong
  simp [kWords_len]

end CertificateChecks.KernelSchreierFam.J3CqBind
