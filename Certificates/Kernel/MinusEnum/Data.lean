module

public import Certificates.Kernel.LocalComp.BfsGenKey
public import CFSG.OddTranspositions.PartThree.Eleven.Minus.PermData
public meta import CFSG.OddTranspositions.PartThree.Eleven.Minus.PermData

public section

namespace CertificateChecks.KernelMinusEnum

meta def rows : List (Array Nat) := CFSG.OddTranspositions.PartThree.minusTable.toList

end CertificateChecks.KernelMinusEnum

end

set_option maxRecDepth 400000

#lc_bfs_key CertificateChecks.KernelMinusEnum.ME CertificateChecks.KernelMinusEnum.rows
  CFSG.OddTranspositions.PartThree.minusBase 65 7 520

namespace CertificateChecks.KernelMinusFrame
open CFSG.OddTranspositions.PartThree
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.BfsPin
open CFSG.RankThree.Native

public theorem keyInj {N : ℕ} {T : ℕ → ℕ} {SK : List ℕ} (hK : keysSK 65 7 minusBase N T SK = true) :
    ∀ i < N, ∀ j < N, keyA 65 minusBase (unpack 65 7 (T i)) =
      keyA 65 minusBase (unpack 65 7 (T j)) → i = j := by
  intro i hi j hj e
  rw [keyA_unpack KernelMinusEnum.keysM, keyA_unpack KernelMinusEnum.keysM] at e
  exact keysSK_spec hK i hi j hj e

end CertificateChecks.KernelMinusFrame
