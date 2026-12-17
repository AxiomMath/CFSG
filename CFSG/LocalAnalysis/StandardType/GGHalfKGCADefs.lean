module

public import CFSG.LocalAnalysis.StandardType.GGHalfKGCDefs

public section

namespace CFSG.StandardType

abbrev GGKGCF : Type := GaloisField 2 1

@[expose] noncomputable def ggKGCAFix {V : Type} [AddCommGroup V] [Module GGKGCF V] (k : V ≃ₗ[GGKGCF] V) :
    Submodule GGKGCF V :=
  LinearMap.ker ((k : V →ₗ[GGKGCF] V) - 1)

@[expose] noncomputable def ggKGCAPlane {V : Type} [AddCommGroup V] [Module GGKGCF V] (k : V ≃ₗ[GGKGCF] V) :
    Submodule GGKGCF V :=
  LinearMap.ker ((k : V →ₗ[GGKGCF] V) ^ 2 + (k : V →ₗ[GGKGCF] V) + 1)

end CFSG.StandardType

end

namespace CFSG.StandardType

public lemma ggKGCACent_add_self {M : Type} [AddCommGroup M] [Module GGKGCF M] (x : M) :
    x + x = 0 := by
  have h : (2 : GGKGCF) = 0 := CharP.cast_eq_zero GGKGCF 2
  rw [← two_smul GGKGCF x, h, zero_smul]

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggKGCFive_neg_eq {M : Type} [AddCommGroup M] [Module GGKGCF M] (x : M) :
    -x = x := by
  have h1 : (-1 : GGKGCF) = 1 := CharTwo.neg_eq 1
  calc -x = (-1 : GGKGCF) • x := by rw [neg_smul, one_smul]
    _ = (1 : GGKGCF) • x := by rw [h1]
    _ = x := one_smul _ _

end CFSG.StandardType
