module

public import CFSG.CGT.PushingUpLit.CGT6.EmbRes
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.CGT.PushingUpLit
open scoped commutatorElement
variable {V : Type} [CommGroup V]

public theorem normalizer_fixW {G : Subgroup (MulAut V)} {W : Subgroup V} (h : GInv G W) :
    G ≤ Subgroup.normalizer (fixW W : Set (MulAut V)) := by
  have key : ∀ g ∈ G, ∀ x ∈ fixW W, g * x * g⁻¹ ∈ fixW W := by
    intro g hg x hx w hw
    have h1 : g⁻¹ w ∈ W := h g⁻¹ (G.inv_mem hg) w hw
    show g (x (g⁻¹ w)) = w
    rw [hx _ h1]
    simp
  intro g hg
  exact mem_normalizer_of_conj' (key g hg) (fun x hx => by
    simpa using key g⁻¹ (G.inv_mem hg) x hx)

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.CGT.PushingUpLit
open scoped commutatorElement
variable {V : Type} [CommGroup V]

public theorem normalizer_trivQ_of_ginv {G : Subgroup (MulAut V)} {W : Subgroup V} (h : GInv G W) :
    G ≤ Subgroup.normalizer (trivQ W : Set (MulAut V)) := by
  have key : ∀ g ∈ G, ∀ x ∈ trivQ W, g * x * g⁻¹ ∈ trivQ W := by
    intro g hg x hx v
    have h1 : (g * x * g⁻¹) v * v⁻¹ = g (x (g⁻¹ v) * (g⁻¹ v)⁻¹) := by
      simp [MulAut.mul_apply]
    rw [h1]
    exact h g hg _ (hx _)
  intro g hg
  exact mem_normalizer_of_conj' (key g hg) (fun x hx => by
    simpa using key g⁻¹ (G.inv_mem hg) x hx)

end CFSG.CGT.PushingUpLit.CGT6
