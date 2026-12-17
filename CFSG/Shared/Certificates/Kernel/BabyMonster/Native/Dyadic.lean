module

public import CFSG.Certificates.Kernel.BabyMonster.Native.Dyadic
public import CFSG.Certificates.Kernel.MonsterConv.Perm

namespace CFSG.KC.BM.Dy

public theorem benes_cons (M D : Nat) (Ms Ds : List Nat) (x : Nat) :
    benes (M :: Ms) (D :: Ds) x = benes Ms Ds (CFSG.KC.MonsterConv.Perm.dsw D M x) := by
  show forceB (Nat.land (Nat.xor (Nat.shiftRight x D) x) M) (fun t =>
    forceB (Nat.xor x (Nat.xor t (Nat.shiftLeft t D))) (fun x' => benes Ms Ds x')) = _
  rw [BenesW.forceB_eq, BenesW.forceB_eq]
  rfl

end CFSG.KC.BM.Dy
