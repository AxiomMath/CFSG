module

public import CFSG.Quasithin.Background.F918P6
public import CFSG.Quasithin.Vol2.Ch3Sec2Conj

namespace CFSG.Quasithin.H13.T325
open CFSG.Quasithin
open scoped IsMulCommutative Pointwise
variable {G : Type} [Group G] {A : Subgroup G}

public theorem actCompat_autOn_onA [IsMulCommutative ↥A] (X : Subgroup G) :
    ActCompat (MonoidHom.id ↥A) (autOn X A) (onA A X) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hg, fun p => rfl⟩
  · intro a ha
    exact ⟨conjAct A a, ⟨a, ha, rfl⟩, fun p => rfl⟩

end CFSG.Quasithin.H13.T325
