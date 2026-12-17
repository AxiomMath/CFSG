module

public import Certificates.Data.Kernel.LyOmega.Base
public import CFSG.Certificates.Kernel.LyOmega.Defs
import CFSG.Certificates.Kernel.LyOmega.SoundB1
import CFSG.Certificates.Kernel.LyOmega.SoundB2
import CFSG.Certificates.Kernel.LyOmega.SoundB3
import CFSG.Certificates.Kernel.LyOmega.SoundB4
import CFSG.Certificates.Kernel.LyOmega.SoundB5
import CFSG.Certificates.Kernel.LyOmega.SoundB6
import CFSG.Certificates.Kernel.LyOmega.SoundMulCore
import CFSG.Certificates.Kernel.LyOmega.SoundCNode
import CFSG.Certificates.Kernel.LyOmega.SoundC1
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace CFSG.KS.LyOm

open CFSG.KC.LyOm CFSG.KC.Ord CFSG.KC.LL

theorem sLeaf_sound {C : SConsts} (hC : sConstsOK C = true) {KX PT : ℕ → ℕ} {Ks : List ℕ}
    {m n b r : ℕ} (hKs : ∀ s < m, LCanon 11 49 49 (pickL Ks s)) (h : sLeaf C KX PT Ks m n b = true)
    (hr : r < 64) (hi0 : 0 < 64 * b + r) (hin : 64 * b + r < n) :
    fldW (sRec PT (64 * b + r)) 0 20 < 64 * b + r ∧ fldW (sRec PT (64 * b + r)) 20 2 < m ∧
      ((∀ j < 64 * b + r, LCanon 11 1 49 (getRec KX 539 j)) →
        LCanon 11 1 49 (getRec KX 539 (64 * b + r)) ∧
        vec49 (getRec KX 539 (64 * b + r)) = Matrix.vecMul
          (vec49 (getRec KX 539 (fldW (sRec PT (64 * b + r)) 0 20)))
          (kM (pickL Ks (fldW (sRec PT (64 * b + r)) 20 2)))) := by
  exact SB6.sLeaf_sound_of hC (fun hr hX hK => MC.sBlk_sound hC hr hX hK) hKs h hr hi0 hin

theorem kronOK_sound {A B K : ℕ} (h : kronOK A B K = true) :
    LCanon 11 49 49 K ∧ ∀ i j k l : Fin 7, kM K ⟨7 * i + j, by omega⟩ ⟨7 * k + l, by omega⟩ =
      smM A i k * smM B j l := by
  exact SB3.kronOK_sound h

end CFSG.KS.LyOm

end
