module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Finite.Defs
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Quasithin.Background.Module

namespace CFSG.QuasithinUnique.Setup.X5
open CFSG.Quasithin
variable {W : Type*} [CommGroup W]

public theorem eq_one_of_centralizes_irreducible [Finite W] [Nontrivial W] (hW : ∀ w : W, w * w = 1)
    (L : Subgroup (MulAut W))
    (hirr : ∀ U : Subgroup W, (∀ g ∈ L, ∀ u ∈ U, g u ∈ U) → U = ⊥ ∨ U = ⊤)
    {z : MulAut W} (hz : ∀ g ∈ L, g * z = z * g) {k : ℕ} (hzk : z ^ (2 ^ k) = 1) : z = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA : IsPGroup 2 W := fun w => ⟨1, by simpa [sq] using hW w⟩
  have hA1 : 1 < Nat.card W := Finite.one_lt_card
  have hY : IsPGroup 2 (Subgroup.zpowers z) := by
    intro g
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp g.2
    refine ⟨k, Subtype.ext ?_⟩
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hzk, one_zpow]
  obtain ⟨a, ha1, hafix⟩ := exists_ne_one_fixed_of_pgroup hA hA1 hY
  have hUne : fixV (Subgroup.zpowers z) ≠ ⊥ := by
    intro hbot
    have : a ∈ fixV (Subgroup.zpowers z) := fun y hy => hafix y hy
    rw [hbot, Subgroup.mem_bot] at this
    exact ha1 this
  have hinv : ∀ g ∈ L, ∀ u ∈ fixV (Subgroup.zpowers z), g u ∈ fixV (Subgroup.zpowers z) := by
    intro g hg u hu
    rw [Quasithin.mem_fixV_zpowers_iff_apply] at hu ⊢
    have := congrArg (fun m : MulAut W => m u) (hz g hg)
    simp only [MulAut.mul_apply] at this
    rw [← this, hu]
  rcases hirr _ hinv with h0 | htop
  · exact absurd h0 hUne
  · apply MulEquiv.ext
    intro w
    have : w ∈ fixV (Subgroup.zpowers z) := by rw [htop]; exact Subgroup.mem_top w
    rw [Quasithin.mem_fixV_zpowers_iff_apply] at this
    simpa using this

end CFSG.QuasithinUnique.Setup.X5
