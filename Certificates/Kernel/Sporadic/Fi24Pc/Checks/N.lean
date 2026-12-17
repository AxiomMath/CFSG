module

public import Certificates.Kernel.Sporadic.Fi24Pc.Data
import CFSG.Certificates.Kernel.Common.SliceRange

public section

#kc_slice_range CFSG.KD.Fi24Pc.nck CFSG.KD.Fi24Pc.Ck.n 0 16
#kc_slice_range CFSG.KD.Fi24Pc.wck CFSG.KD.Fi24Pc.Ck.w 0 304

end

namespace CFSG.KD.Fi24Pc.Ck

public theorem xck_of {g : Nat}
    (h0 : xone (Nat.add (Nat.mul 8 g) 0) = true)
    (c0 : Nat.blt (Nat.add (Nat.mul 8 g) 0) 824 = true)
    (h1 : xone (Nat.add (Nat.mul 8 g) 1) = true)
    (c1 : Nat.blt (Nat.add (Nat.mul 8 g) 1) 824 = true)
    (h2 : xone (Nat.add (Nat.mul 8 g) 2) = true)
    (c2 : Nat.blt (Nat.add (Nat.mul 8 g) 2) 824 = true)
    (h3 : xone (Nat.add (Nat.mul 8 g) 3) = true)
    (c3 : Nat.blt (Nat.add (Nat.mul 8 g) 3) 824 = true)
    (h4 : xone (Nat.add (Nat.mul 8 g) 4) = true)
    (c4 : Nat.blt (Nat.add (Nat.mul 8 g) 4) 824 = true)
    (h5 : xone (Nat.add (Nat.mul 8 g) 5) = true)
    (c5 : Nat.blt (Nat.add (Nat.mul 8 g) 5) 824 = true)
    (h6 : xone (Nat.add (Nat.mul 8 g) 6) = true)
    (c6 : Nat.blt (Nat.add (Nat.mul 8 g) 6) 824 = true)
    (h7 : xone (Nat.add (Nat.mul 8 g) 7) = true)
    (c7 : Nat.blt (Nat.add (Nat.mul 8 g) 7) 824 = true) :
    xck g = true := by
  unfold xck
  change bAnd(bIf(Nat.blt (Nat.add (Nat.mul 8 g) 7) 824, xone (Nat.add (Nat.mul 8 g) 7), true),
    bAnd(bIf(Nat.blt (Nat.add (Nat.mul 8 g) 6) 824, xone (Nat.add (Nat.mul 8 g) 6), true),
    bAnd(bIf(Nat.blt (Nat.add (Nat.mul 8 g) 5) 824, xone (Nat.add (Nat.mul 8 g) 5), true),
    bAnd(bIf(Nat.blt (Nat.add (Nat.mul 8 g) 4) 824, xone (Nat.add (Nat.mul 8 g) 4), true),
    bAnd(bIf(Nat.blt (Nat.add (Nat.mul 8 g) 3) 824, xone (Nat.add (Nat.mul 8 g) 3), true),
    bAnd(bIf(Nat.blt (Nat.add (Nat.mul 8 g) 2) 824, xone (Nat.add (Nat.mul 8 g) 2), true),
    bAnd(bIf(Nat.blt (Nat.add (Nat.mul 8 g) 1) 824, xone (Nat.add (Nat.mul 8 g) 1), true),
    bAnd(bIf(Nat.blt (Nat.add (Nat.mul 8 g) 0) 824, xone (Nat.add (Nat.mul 8 g) 0), true),
    true)))))))) = true
  rw [c0, h0, c1, h1, c2, h2, c3, h3, c4, h4, c5, h5, c6, h6, c7, h7]

end CFSG.KD.Fi24Pc.Ck
