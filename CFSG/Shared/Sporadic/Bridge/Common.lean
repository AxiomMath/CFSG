module

public import CFSG.Sporadic.Bridge.Common

namespace CFSG.ComponentClassification.GMS78.RuCz
open CFSG.Sporadic.Bridge

public theorem wordProd_cons {G : Type*} [Group G] (x : ℕ → G) (l : ℕ × Bool) (w : List (ℕ × Bool)) :
    wordProd x (l :: w) = (if l.2 then x l.1 else (x l.1)⁻¹) * wordProd x w := by
  simp only [wordProd, List.map_cons, List.prod_cons]

end CFSG.ComponentClassification.GMS78.RuCz
