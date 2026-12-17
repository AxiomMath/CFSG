module

public import Mathlib.GroupTheory.PGroup
import CFSG.LocalAnalysis.ComponentClassification.HSFLitA7Sec8AData
import CFSG.Mathlib.GroupTheory.Solvable

namespace CFSG.ComponentClassification.HSFLit.KD8ab
open CFSG
open Subgroup
open Sec8
variable {X : Type} [Group X] [Finite X]

public theorem false_of_gen_transfer_one [IsSimpleGroup X] (hX : ∃ a b : X, a * b ≠ b * a)
    {H K : Subgroup X} (hH : IsPGroup 2 H)
    (hmax : ∀ R : Subgroup X, IsPGroup 2 R → H ≤ R → R = H) (hKH : K ≤ H)
    (hKn : ∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K)
    (habel : ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ K) {g : X} (hgH : g ∈ H) (hgK : g ∉ K)
    (hgp : ∃ n : ℕ, g ^ 2 ^ n = 1)
    (hfus : ∀ (m : ℤ) (a : X), a⁻¹ * g ^ m * a ∈ H → (g ^ m)⁻¹ * (a⁻¹ * g ^ m * a) ∈ K) :
    False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set P := sylowOfMax hH fun R hR hle => hmax R hR hle
  have hindex : Nat.Coprime 2 H.index :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr P.not_dvd_index
  have hKnormal : (K.subgroupOf H).Normal := by
    rw [normal_subgroupOf_iff hKH]
    intro k h hk hh
    exact hKn h hh k hk
  have hcomm : ⁅H, H⁆ ≤ K := by
    rw [commutator_le]
    intro a ha b hb
    exact habel a ha b hb
  have h1 := CFSG.Quasithin.generalized_thompson_transfer_one hindex ⟨hKH, hKnormal⟩ hcomm hgH
    hgK hgp hfus
  rw [commutator_eq_top_of_nonabelian hX] at h1
  exact h1 (mem_top g)

end CFSG.ComponentClassification.HSFLit.KD8ab
