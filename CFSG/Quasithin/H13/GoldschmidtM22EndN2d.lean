module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.Background.A4Defs
public import CFSG.Quasithin.Background.E3Defs

public section

namespace CFSG.Quasithin.H13.GM22

open CFSG.Open CFSG.Blueprint CFSG.Quasithin.E3 CFSG.Quasithin

variable {G : Type} [Group G] [Finite G] {T M L V : Subgroup G}

theorem oTwoUpper_conjSubgroup (A : Subgroup G) (g : G) :
    oTwoUpper (conjSubgroup A g) = conjSubgroup (oTwoUpper A) g :=
  oTwoUpper_map (MulAut.conj g⁻¹).toMonoidHom A

end CFSG.Quasithin.H13.GM22
