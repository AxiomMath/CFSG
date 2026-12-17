module

public import CFSG.LocalAnalysis.StandardType.GGOneFiveDefs
import CFSG.Mathlib.SetTheory.Cardinal.Finite

namespace CFSG.StandardType

public theorem ggIsReflection_congr_iff {G G' : Type} [Group G] [Group G'] {p : ℕ} {Bs : Subgroup G}
    {Bs' : Subgroup G'} (σ : ↥Bs ≃* ↥Bs') (φ : MulAut ↥Bs) :
    GGIsReflection p (MulAut.congr σ φ) ↔ GGIsReflection p φ := by
  unfold GGIsReflection
  rw [card_fixed_congr σ φ, Nat.card_congr σ.symm.toEquiv, ← map_pow,
    map_eq_one_iff _ (MulAut.congr σ).injective]

end CFSG.StandardType
