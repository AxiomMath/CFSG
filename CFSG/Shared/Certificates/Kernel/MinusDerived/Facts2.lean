module

public import CFSG.OddTranspositions.PartThree.Eleven.Minus.DerivedCheck
import Certificates.Kernel.MinusDerived.Facts2

namespace CertificateChecks.KernelMinusL
open CFSG.OddTranspositions.PartThree
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.Monster.B.Fischer
open CFSG.RankThree.Native

public theorem local_ok : minusLLocalCheck (minusLEnum ()) = true := by
  unfold minusLLocalCheck
  rw [← loc0, ← loc1, ← loc2, ← loc3, memX (by norm_num), memX (by norm_num), memX (by norm_num),
    memX (by norm_num), validX (by norm_num), validX (by norm_num), validX (by norm_num),
    validX (by norm_num)]
  rfl

end CertificateChecks.KernelMinusL

namespace CertificateChecks.KernelMinusL
open CFSG.OddTranspositions.PartThree
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.BfsPin
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.RankThree.Native

public theorem gens_ok : minusLGensCheck () = true := by
  unfold minusLGensCheck
  have hv : allLt 5 (fun k => validA 65 minusLGens[k]!) = true := by
    rw [allLt_iff]
    intro k hk
    rw [bind.2 k hk]
    exact validA_unpack (perm k (by rw [nums.1]; exact hk))
  have g0 : eqA 65 minusLGens[0]! (compA 65 minusTable[0]! minusTable[1]!) = true :=
    gen_eq (k := 0) (by norm_num)
  have g1 : eqA 65 minusLGens[1]! (compA 65 minusTable[0]! minusTable[3]!) = true :=
    gen_eq (k := 1) (by norm_num)
  have g2 : eqA 65 minusLGens[2]! (compA 65 minusTable[0]! minusTable[4]!) = true :=
    gen_eq (k := 2) (by norm_num)
  have g3 : eqA 65 minusLGens[3]! (compA 65 minusTable[0]! minusTable[10]!) = true :=
    gen_eq (k := 3) (by norm_num)
  have g4 : eqA 65 minusLGens[4]! (compA 65 minusTable[0]! minusTable[11]!) = true :=
    gen_eq (k := 4) (by norm_num)
  rw [bind.1, hv, g0, g1, g2, g3, g4]
  rfl

end CertificateChecks.KernelMinusL
