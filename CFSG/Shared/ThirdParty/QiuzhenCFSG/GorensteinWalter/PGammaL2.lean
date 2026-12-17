module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PGammaL2

namespace CFSG.GH74.Generic.BProg.B3.S3KG
open Matrix
open CFSG.GorensteinWalter
variable {F : Type} [Field F] [Finite F]

public theorem finite_pGammaL2 : Finite (PGammaL2 F) := by
  have : Finite (F ≃+* F) :=
    Finite.of_injective (fun e : F ≃+* F => (e : F → F)) DFunLike.coe_injective
  have : Finite (PGL2 F) :=
    Finite.of_surjective (Matrix.ProjGenLinGroup.mk : GL (Fin 2) F → PGL2 F)
      Matrix.ProjGenLinGroup.mk_surjective
  exact Finite.of_injective (fun x : PGammaL2 F => (x.left, x.right))
    fun x y h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

end CFSG.GH74.Generic.BProg.B3.S3KG
