module

public import CFSG.GH74.GLS.Bg.Statements
import CFSG.GroupTheory.LocalCores.PrimeSetCore

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L182
open Subgroup
open CFSG
open CFSG.GH74.GLS.Bg
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem op_commute_of_ne {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≠ p) (M : Subgroup G)
    {y e : G} (hy : y ∈ Op q M) (he : e ∈ Op p M) : y * e = e * y := by
  obtain ⟨y', hy', rfl⟩ := hy
  obtain ⟨e', he', rfl⟩ := he
  have hcomm := (CFSG.LocalCores.distinct_prime_cores_commute (G := ↥M) hq hp hqp).2
  have hmem : ⁅y', e'⁆ ∈ ⁅pCore q ↥M, pCore p ↥M⁆ := Subgroup.commutator_mem_commutator hy' he'
  rw [hcomm, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
  exact congrArg Subtype.val hmem

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L182
