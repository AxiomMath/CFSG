module

public import CFSG.Quasithin.Background.E11Stmt
public import CFSG.Quasithin.Background.G11BridgeRestrict
public import CFSG.Quasithin.Background.G9StmtsModels
import CFSG.Quasithin.Background.G10Clifford
import CFSG.Quasithin.Background.G93ApplyRestrict

namespace CFSG.Quasithin.G11.G117
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] {B : LinearMap.BilinForm (ZMod 2) V} {Γ : Subgroup (GLV V)} {v₁ : V} {W : Submodule (ZMod 2) V} {X : Subgroup (GLV V)} {X₀ : Subgroup (GLV V)} {L : Subgroup (GLV V)} (h108 : G108Hyp B Γ v₁ W X X₀ L)

omit h108 [Finite V] in
public theorem endOn_eq_endCommutant {H : Subgroup (GLV V)} {I : Submodule (ZMod 2) V}
    (hH : Invariant H I) : endOn H I = endCommutant (restrictRange H I hH) := by
  unfold endOn endCommutant
  congr 1
  ext f
  constructor
  · rintro ⟨h, hh, hmem, rfl⟩
    exact ⟨restrictEquiv h I hh, restrictEquiv_mem_restrictRange hH hmem, rfl⟩
  · rintro ⟨h', hh', rfl⟩
    obtain ⟨k, hk, rfl⟩ := (mem_restrictRange_iff' hH).1 hh'
    exact ⟨k, hH.conjSub_eq hk, hk, rfl⟩

end CFSG.Quasithin.G11.G117
