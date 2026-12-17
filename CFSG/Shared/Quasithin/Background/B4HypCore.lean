module

public import CFSG.Quasithin.Background.B4HypCore
import CFSG.Quasithin.Background.A1aFStar

namespace CFSG.Quasithin.B42L2
variable {V : Type} [CommGroup V] [Finite V]

public theorem le_normalizer_of_b4HypCore {G L : Subgroup (MulAut V)} (h : B4HypCore G L) :
    G ≤ Subgroup.normalizer (L : Set (MulAut V)) := by
  obtain ⟨hL, -, -⟩ := h
  subst hL
  exact le_normalizer_quasithinGenFitting G

end CFSG.Quasithin.B42L2

namespace CFSG.Quasithin.B42Ln
variable {V : Type} [CommGroup V] [Finite V] {G : Subgroup (MulAut V)} {L : Subgroup (MulAut V)}

public theorem le_G_core (h : B4HypCore G L) : L ≤ G := by
  rw [h.1]
  exact quasithinGenFitting_le G

end CFSG.Quasithin.B42Ln
