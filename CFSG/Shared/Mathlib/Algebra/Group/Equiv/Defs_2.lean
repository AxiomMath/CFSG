module

public import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Commute.Hom

namespace CFSG.RankThree.PartOne.KFOUT3
variable {Γ : Type} [Group Γ]

public theorem commute_map_iff (φ : Γ ≃* Γ) {a b : Γ} : Commute (φ a) (φ b) ↔ Commute a b :=
  ⟨fun h => φ.injective (by rw [map_mul, map_mul]; exact h.eq), fun h => h.map φ⟩

end CFSG.RankThree.PartOne.KFOUT3
