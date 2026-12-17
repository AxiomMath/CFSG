module

public import CFSG.Quasithin.Background.A3Structure312Defs
public import CFSG.Quasithin.Background.F1Models

namespace CFSG.Quasithin.H13.KG1297

public theorem modO2_congr {G : Type} [Group G] {H H' : Subgroup G} (h : H = H') :
    Nonempty (ModO2 H ≃* ModO2 H') := by
  subst h
  exact ⟨MulEquiv.refl _⟩

end CFSG.Quasithin.H13.KG1297
