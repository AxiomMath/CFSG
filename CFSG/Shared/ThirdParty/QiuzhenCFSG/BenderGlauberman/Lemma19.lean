module

public import CFSG.Quasithin.Background.A1cModuleDefs
public import CFSG.Quasithin.Background.Module
public import CFSG.ThirdParty.QiuzhenCFSG.BenderGlauberman.Lemma19

namespace CFSG.Quasithin.LRed4
open scoped commutatorElement
variable {V : Type} [CommGroup V]

public theorem fixed_top_eq_fixV (A : Subgroup (MulAut V)) : XMod.fixed ↥A (⊤ : Subgroup V) = fixV A := by
  ext v
  constructor
  · rintro ⟨-, h⟩ x hx
    exact h ⟨x, hx⟩
  · intro h
    exact ⟨Subgroup.mem_top _, fun a => h a a.2⟩

end CFSG.Quasithin.LRed4
