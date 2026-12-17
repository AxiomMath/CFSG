module

public import CFSG.Timmesfeld.LieEmbed.UnitaryForms
import CFSG.LieType.Steinberg.CentralExt.SUOddFieldThreeRadical

namespace CFSG.Timmesfeld.Transvection.ModelRank
open Matrix
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Unitary
open CFSG.Timmesfeld.LieEmbed
variable {F : Type} [Field F] {σ : F ≃+* F} {n : ℕ}

public theorem uForm_mulVec_of_isometry {M : Matrix (Fin n) (Fin n) F}
    (hM : conjTr σ M * antidiag n * M = antidiag n) (x y : Fin n → F) :
    uForm σ (M *ᵥ x) (M *ᵥ y) = uForm σ x y :=
  (CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree.aform_isometry_iff σ M).2 hM x y

end CFSG.Timmesfeld.Transvection.ModelRank
