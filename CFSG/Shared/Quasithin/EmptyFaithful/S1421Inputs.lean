module

public import CFSG.Quasithin.EmptyFaithful.S1421Inputs
public import CFSG.Quasithin.Vol2.GoldschmidtF431D4Stab

namespace CFSG.Quasithin.D4Hex
open CFSG.LargeExtraspecial.S63
open CFSG.Quasithin

public theorem mem_autStab_H_of_fix {α : MulAut D} (h : α d4z = d4z) : α ∈ autStab d4H := by
  show ∀ x, x ∈ d4H ↔ α x ∈ d4H
  intro x
  rw [mem_d4H_iff_comm, mem_d4H_iff_comm]
  constructor
  · intro hx
    have h1 := congrArg α hx
    rw [map_mul, map_mul, h] at h1
    exact h1
  · intro hx
    apply α.injective
    rw [map_mul, map_mul, h]
    exact hx

end CFSG.Quasithin.D4Hex
