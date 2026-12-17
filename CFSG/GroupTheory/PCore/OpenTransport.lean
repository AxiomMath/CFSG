module

public import CFSG.Assembly.Defs

public section

namespace CFSG

theorem Assembly.pCoreOf_eq_open (p : ℕ) {G : Type*} [Group G] (H : Subgroup G) :
    Assembly.pCoreOf p H = Open.pCoreOf p H :=
  rfl

end CFSG
