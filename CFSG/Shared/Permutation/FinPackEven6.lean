module

public import CFSG.Permutation.FinPackEven6

namespace CFSG.Permutation.FinPack

public theorem pc6_inj : Function.Injective pc6 := fun σ τ h =>
  enc_inj (by norm_num) (by rw [← lo6_pc6 σ, h, lo6_pc6])

end CFSG.Permutation.FinPack
