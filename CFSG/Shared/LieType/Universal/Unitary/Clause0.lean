module

public import CFSG.LieType.BorelTits.UnitaryForm
public import CFSG.LieType.Universal.Unitary.Basic
import CFSG.LieType.Universal.Unitary.Clause0
import CFSG.LinearAlgebra.LinearGroups.UnitaryScalarKernel
import CFSG.Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.LieType.Universal.Unitary
open CFSG.LieType.BorelTits
open CFSG.Open

public lemma card_center_SU_three_of_card {F : Type} [Field F] [Finite F] [CharP F 2] {f : ℕ}
    (hF : Nat.card F = (2 ^ f) ^ 2) (hf : 2 ≤ f) :
    Nat.card (Subgroup.center (SU (unitaryInvolution F 2 f) 3)) =
      Nat.gcd 3 (2 ^ f + 1) := by
  have hpair := three_pair_ne hf
  have hcenterStated : Nat.card (Subgroup.center (StatedSU 3 (2 ^ f) F)) =
      Nat.gcd 3 (2 ^ f + 1) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [(isQuasisimple_statedSU_of_card (p := 2) (f := f) hF (n := 3) le_rfl hpair).2]
    exact (CFSG.LinearGroups.unitary_scalar_kernel (p := 2) (f := f) Nat.prime_two hF
      (n := 3) (by norm_num)).2.2
  rw [← hcenterStated, ← Subgroup.map_center_eq (equivStatedSU (p := 2) (f := f) hF 3),
    Subgroup.card_map_of_injective (equivStatedSU (p := 2) (f := f) hF 3).injective]

end CFSG.LieType.Universal.Unitary
