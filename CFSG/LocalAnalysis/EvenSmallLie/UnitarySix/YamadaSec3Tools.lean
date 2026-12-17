module

public import CFSG.Sporadic.Schreier.Enumeration

public section

namespace CFSG.EvenSmallLie.UnitarySix.YamadaSec3

open CFSG.Certificates CFSG.Sporadic.Schreier

variable {n : ℕ}

theorem inf_eq_of_forall {X Y Z : Subgroup (Equiv.Perm (Fin n))} (hZX : Z ≤ X)
    (h : ∀ g ∈ X, (g ∈ Y ↔ g ∈ Z)) : X ⊓ Y = Z :=
  le_antisymm (fun g hg => (h g hg.1).1 hg.2) fun g hg => ⟨hZX hg, (h g (hZX hg)).2 hg⟩

theorem inf_eq_bot_of_forall {X Y : Subgroup (Equiv.Perm (Fin n))}
    (h : ∀ g ∈ X, g ∈ Y → g = 1) : X ⊓ Y = ⊥ :=
  eq_bot_iff.2 fun g hg => (Subgroup.mem_bot).2 (h g hg.1 hg.2)

end CFSG.EvenSmallLie.UnitarySix.YamadaSec3
