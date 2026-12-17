module

public import CFSG.ClassicalInvolution.Generic.Frame
public import CFSG.ClassicalInvolution.Models.OrthogonalPairs.Fundamental

namespace CFSG.ClassicalInvolution.RouteD.Exotic
open CFSG.ClassicalInvolution.Models.OrthogonalPairs
open CFSG.ClassicalInvolution.Generic
variable {K : Type} {V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

omit [FiniteDimensional K V] in
public theorem not_commutes_self (hodd : Odd (Nat.card K)) (h4 : 4 ≤ Nat.card K)
    {L : Subgroup (V ≃ₗ[K] V)} {i : V ≃ₗ[K] V} (h : IsFundamental Q L i) : ¬ Commutes L L := by
  intro hc
  have hcomm := IsFundamental.commutator_eq h4 h
  have hbot : L ≤ ⊥ := by
    rw [← hcomm]
    refine Subgroup.commutator_le.mpr fun x hx y hy => ?_
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hc x hx y hy
  exact IsFundamental.ne_one hodd h (Subgroup.mem_bot.mp (hbot h.mem))

end CFSG.ClassicalInvolution.RouteD.Exotic
