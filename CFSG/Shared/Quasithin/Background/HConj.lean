module

public import CFSG.Quasithin.Background.HConj
public import CFSG.SignalizerFunctorTheorem.NearModels.Suzuki.FieldAut

namespace CFSG.Quasithin.H.Sz
open CFSG.Blueprint
open Matrix
open CFSG.SignalizerFunctorTheorem.NearModels.Suzuki (szFieldAut coe_szFieldAut map_mem_suzukiGroup)
open scoped Matrix
variable {a : ℕ} {K : Type} [Field K]

public theorem fieldMap_mul_natAut (σ : K ≃+* K) (γ : suzukiGroup a K) :
    fieldMap σ * natAut (suzukiGroup a K) γ * (fieldMap σ)⁻¹ =
      natAut (suzukiGroup a K) (szFieldAut a K σ γ) :=
  toAddMap_injective fun v => by
    rw [toAddMap_natAut, coe_szFieldAut]
    exact toAddMap_fieldMap_conj σ (γ : GL (Fin 4) K) v

end CFSG.Quasithin.H.Sz
