module

public import CFSG.Quasithin.Background.A3StructureDefs
public import CFSG.Quasithin.Background.D2Decomp

namespace CFSG.Quasithin
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {Γ : Type} [Group Γ] [Finite Γ] (φ : ↥H →* Γ)

omit [Finite Γ] in
public theorem isQuotientOfSQTK_range (hH : SQTKGroup ↥H) : IsQuotientOfSQTKTC ↥φ.range :=
  ⟨↥H, inferInstance, inferInstance,
    fun p hp hp2 => hH.1 p hp hp2, hH.2,
    φ.rangeRestrict, φ.rangeRestrict_surjective⟩

end CFSG.Quasithin
