module

public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S35Stmt2

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin.F7
open CFSG.Quasithin.F53Mod
open scoped commutatorElement

namespace F53.Stellmacher

open CosetGeom F53

open S35.II

namespace S35.T21

variable {G : Type} [Group G] [Finite G] {H M S : Subgroup G}

@[expose] def FixZ (H M : Subgroup G) : Prop :=
  ∀ δ l : Geo H M, vtype δ = false → l ∈ nbrs δ →
    (Zv l).relIndex (fixSecIn (stab δ ⊓ stab l) (Zv l) (Vn δ)) ≤ 2

end S35.T21

end F53.Stellmacher

end CFSG.Quasithin
