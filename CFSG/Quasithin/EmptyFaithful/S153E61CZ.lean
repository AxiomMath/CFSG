module

public import CFSG.Quasithin.EmptyFaithful.S153E61CA
public import CFSG.Quasithin.EmptyFaithful.S153E61CD
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

public section

namespace CFSG.Quasithin

open CFSG.Open
open CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits
open scoped commutatorElement Pointwise

namespace S153E

variable {G : Type} [Group G] [Finite G] {T Mc M V₁ V₂ : Subgroup G} {t : G}
  {N₁ N₂ : Subgroup (MulAut ↥(VZ T M))} {g : G} {s : ℕ} {y t₁ : G}

theorem Pi_elemAbelian (cx : Ctx15350 T Mc M V₁ V₂ t) (c : Chain15359 cx N₁ N₂ g s y t₁) :
    (∀ a ∈ Pi153 T Mc M V₁ N₁ g, ∀ b ∈ Pi153 T Mc M V₁ N₁ g, a * b = b * a ∧ a * a = 1) ∧
    (∀ a ∈ Pi153 T Mc M V₁ N₂ g, ∀ b ∈ Pi153 T Mc M V₁ N₂ g, a * b = b * a ∧ a * a = 1) := by
  obtain ⟨h₁, h₂⟩ := S153E61C.Pi_sq_eq_one cx c.toChain15354
  exact ⟨fun a ha b hb => ⟨comm_of_sq h₁ ha hb, h₁ a ha⟩,
    fun a ha b hb => ⟨comm_of_sq h₂ ha hb, h₂ a ha⟩⟩

end S153E

end CFSG.Quasithin
