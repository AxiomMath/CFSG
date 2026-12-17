module

public import CFSG.Assembly.Defs

public section

namespace CFSG

theorem Open.pCore_eq_pCore (p : ℕ) (G : Type*) [Group G] :
    Open.pCore p G = CFSG.pCore p G :=
  rfl

end CFSG
