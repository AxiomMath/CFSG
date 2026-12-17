module

public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S35Sit
public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S35Stmt
import CFSG.Quasithin.EmptyFaithful.Stellmacher.S35Std4

namespace CFSG.Quasithin.F53.Stellmacher.S35.II
open scoped commutatorElement
open CosetGeom
open F53
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {M : Subgroup G} {S : Subgroup G}

public theorem back_of_PD (hS : Sit H M S) {β α' : Geo H M} (hp : S34.PD β α') :
    ∃ m γ' : Geo H M, Back H M β α' m γ' := by
  obtain ⟨m, γ', hm, hγ, h1, h2, -⟩ := Std.PD_geodesic hS hp
  exact ⟨m, γ', hm, hγ, h1, h2⟩

end CFSG.Quasithin.F53.Stellmacher.S35.II
