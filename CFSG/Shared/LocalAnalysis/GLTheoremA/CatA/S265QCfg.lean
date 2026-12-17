module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.S265QCfg
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

namespace CFSG.LocalAnalysis.GLTheoremA.S265G
open CFSG.LocalAnalysis.GLTheoremA
open CFSG.LocalAnalysis.GLTheoremA.S265
set_option linter.unusedSectionVars false
variable {Ω : Type} [Group Ω] [Finite Ω] {S : Subgroup Ω} {B : Subgroup Ω} {T : Subgroup Ω} {x : Ω} {b : Ω}

public theorem card_le_three_mul_card_map (cfg : QUCfg 3 S B T x b) {C : Type} [Group C]
    {Φ : Ω →* MulAut C} (hker : ∀ c ∈ B, Φ c = 1 → c ∈ Subgroup.zpowers x) :
    Nat.card B ≤ 3 * Nat.card ↥(B.map Φ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hle : B ⊓ Φ.ker ≤ Subgroup.zpowers x := fun c hc =>
    hker c (Subgroup.mem_inf.1 hc).1 (MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 hc).2)
  have hcard : Nat.card ↥(B ⊓ Φ.ker) ≤ 3 := by
    calc Nat.card ↥(B ⊓ Φ.ker) ≤ Nat.card (Subgroup.zpowers x) := Subgroup.card_le_of_le hle
      _ = 3 := by rw [Nat.card_zpowers]; exact orderOf_eq_prime (cfg.elem.2 x cfg.xB) cfg.x1
  rw [card_eq_card_inf_ker_mul_card_map Φ B]
  exact Nat.mul_le_mul_right _ hcard

end CFSG.LocalAnalysis.GLTheoremA.S265G
