module

public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf2
public import CFSG.Sporadic.Schreier.J4SSylowBase

public section

set_option linter.unusedSectionVars false

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Q3.Q3T6D

variable {G : Type} [Group G] [Finite G]
  {K K' J : Subgroup G} {S : Sylow 2 G} {R R' W V : Subgroup G} {z t : G}

theorem Std20Frame.isSolvable_member (d : Std20Frame K K' J S R R' W V z t) {M : Subgroup G}
    (hM : M ∈ CoreAssembly.conjClass K) : Group.IsSolvable ↥M := by
  have hK : Group.IsSolvable ↥K := isSolvable_of_twoGroup_oddCore d.twoGroup
  obtain ⟨g, rfl⟩ := hM
  let e : ↥K ≃* ↥(conjSub g K) :=
    Subgroup.equivMapOfInjective K (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf
