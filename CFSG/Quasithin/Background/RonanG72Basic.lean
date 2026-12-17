module

public import CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds.AutRank
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilyBinary
public import CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds.Exclusion
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.Quasithin.RonanG72

open CFSG.Quasithin CFSG.Quasithin.G11 CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

theorem le_finrank_of_mulEquiv {L : Subgroup (GLV V)} {S : Type} [Group S] (e : ↥L ≃* S)
    {ρ : ℕ}
    (hDim : ∀ (W : Type) [CommGroup W] [Finite W], (∀ w : W, w * w = 1) →
      ∀ σ : S →* MulAut W, Function.Injective σ → 2 ^ ρ ≤ Nat.card W) :
    ρ ≤ Module.finrank (ZMod 2) V := by
  let σ : S →* MulAut (Multiplicative V) :=
    (toMulSub L).subtype.comp ((toMulSubEquiv L).toMonoidHom.comp e.symm.toMonoidHom)
  have hσ : Function.Injective σ :=
    Subtype.val_injective.comp ((toMulSubEquiv L).injective.comp e.symm.injective)
  have hd := hDim (Multiplicative V) H13.NQBlock.multiplicative_mul_self σ hσ
  rw [natCard_multiplicative] at hd
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hd

theorem mulEquiv_of_cover {L : Subgroup (GLV V)} (hq : CFSG.IsQuasisimple ↥L) (hirr : IsIrr L ⊤)
    {S : Type} [Group S] (e : (↥L ⧸ Subgroup.center ↥L) ≃* S)
    (hCover : ∀ (E : Type) [Group E] [Finite E] [Group.IsPerfect E] (π : E →* S),
      Function.Surjective π → π.ker ≤ Subgroup.center E → Odd (Nat.card π.ker) → π.ker = ⊥) :
    Nonempty (↥L ≃* S) := by
  obtain ⟨f, -⟩ := exists_mulEquiv_of_cover ⟨hq.1.commutator_eq_top, hq.2.1⟩ hirr e hCover
  exact ⟨f⟩

theorem ten_le_of_eleven_dvd {L : Subgroup (GLV V)} {S : Type} [Group S]
    (e : (↥L ⧸ Subgroup.center ↥L) ≃* S) (h : 11 ∣ Nat.card S) :
    10 ≤ Module.finrank (ZMod 2) V := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have := orderOf_two_le_finrank_of_dvd_card_quotient e (p := 11) (by norm_num) h
  rwa [CFSG.QuasithinUnique.Setup.X1.orderOf_two_zmod_11] at this

theorem twelve_le_of_thirteen_dvd {L : Subgroup (GLV V)} {S : Type} [Group S]
    (e : (↥L ⧸ Subgroup.center ↥L) ≃* S) (h : 13 ∣ Nat.card S) :
    12 ≤ Module.finrank (ZMod 2) V := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have := orderOf_two_le_finrank_of_dvd_card_quotient e (p := 13) (by norm_num) h
  rwa [orderOf_two_zmod_thirteen] at this

end CFSG.Quasithin.RonanG72
