module

public import Certificates.Kernel.Sporadic.Fi24Net.PTab
public import Certificates.Kernel.Sporadic.Fi24Pc.PTab
import Certificates.Kernel.Sporadic.Fi24Net.PTabSound
import Certificates.Kernel.Sporadic.Fi24Pc.PTabSound

namespace CFSG.KD.Fi24Pc.Ck
open CFSG.KC
open CFSG.KC.Fi24Pc
open CFSG.KC.Fi24NetPt
open CFSG.KD.Fi24Pc

public theorem xone_of {l v0 v1 v2 v3 v4 v5 : Nat} (hg : Nat.blt (nth J.tgt l) 5 = true)
    (hn : nwOK (f32 J.RP l) = true)
    (a0 : apP CFSG.KD.Fi24Net.letPT (nthL J.tw (nth J.tgt l))
      (apP CFSG.KD.Fi24Net.letPT (nthL J.trans l) 0) = v0)
    (b0 : apP CFSG.KD.Fi24Net.letPT (nthL J.trans l)
      (apP CFSG.KD.Fi24Pc.letPX (nwL (f32 J.RP l)) 0) = v0)
    (a1 : apP CFSG.KD.Fi24Net.letPT (nthL J.tw (nth J.tgt l))
      (apP CFSG.KD.Fi24Net.letPT (nthL J.trans l) 305530) = v1)
    (b1 : apP CFSG.KD.Fi24Net.letPT (nthL J.trans l)
      (apP CFSG.KD.Fi24Pc.letPX (nwL (f32 J.RP l)) 305530) = v1)
    (a2 : apP CFSG.KD.Fi24Net.letPT (nthL J.tw (nth J.tgt l))
      (apP CFSG.KD.Fi24Net.letPT (nthL J.trans l) 5604) = v2)
    (b2 : apP CFSG.KD.Fi24Net.letPT (nthL J.trans l)
      (apP CFSG.KD.Fi24Pc.letPX (nwL (f32 J.RP l)) 5604) = v2)
    (a3 : apP CFSG.KD.Fi24Net.letPT (nthL J.tw (nth J.tgt l))
      (apP CFSG.KD.Fi24Net.letPT (nthL J.trans l) 221549) = v3)
    (b3 : apP CFSG.KD.Fi24Net.letPT (nthL J.trans l)
      (apP CFSG.KD.Fi24Pc.letPX (nwL (f32 J.RP l)) 221549) = v3)
    (a4 : apP CFSG.KD.Fi24Net.letPT (nthL J.tw (nth J.tgt l))
      (apP CFSG.KD.Fi24Net.letPT (nthL J.trans l) 266275) = v4)
    (b4 : apP CFSG.KD.Fi24Net.letPT (nthL J.trans l)
      (apP CFSG.KD.Fi24Pc.letPX (nwL (f32 J.RP l)) 266275) = v4)
    (a5 : apP CFSG.KD.Fi24Net.letPT (nthL J.tw (nth J.tgt l))
      (apP CFSG.KD.Fi24Net.letPT (nthL J.trans l) 186844) = v5)
    (b5 : apP CFSG.KD.Fi24Net.letPT (nthL J.trans l)
      (apP CFSG.KD.Fi24Pc.letPX (nwL (f32 J.RP l)) 186844) = v5) :
    xone l = true := by
  unfold xone transOK cb
  rw [hg, hn, ← CFSG.KD.Fi24Net.letPT_eq, ← CFSG.KD.Fi24Pc.letPX_eq]
  dsimp only
  rw [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5]
  simp only [Nat.beq_refl]
  rfl

end CFSG.KD.Fi24Pc.Ck
