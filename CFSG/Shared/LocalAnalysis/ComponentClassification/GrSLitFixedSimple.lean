module

public import CFSG.LocalAnalysis.ComponentClassification.HarrisLitFamily
import CFSG.LocalAnalysis.ComponentClassification.GrSLitFixedSimple

namespace CFSG.ComponentClassification.HarrisLit.Q81
open CFSG
open Subgroup

public theorem isTwoQuasisimple_of_surjective {X Y : Type} [Group X] [Group Y] [Finite X] [Finite Y]
    (hX : IsTwoQuasisimple X) (f : X →* Y) (hf : Function.Surjective f)
    (hY : pPrimeCore 2 Y ≠ ⊤) :
    IsTwoQuasisimple Y ∧ Nonempty (X ⧸ Open.fusionZStar X ≃* Y ⧸ Open.fusionZStar Y) := by
  have : Group.IsPerfect X := hX.1
  have hYp : Group.IsPerfect Y := Group.IsPerfect.ofSurjective hf
  obtain ⟨e⟩ := GrSLit.nonempty_fusionZStar_equiv_of_surjective' f hf hX.2 hY
  refine ⟨⟨hYp, ?_⟩, ⟨e⟩⟩
  obtain ⟨eX⟩ := GrSLit.nonempty_quotient_center_equiv_fusionZStar X
  obtain ⟨eY⟩ := GrSLit.nonempty_quotient_center_equiv_fusionZStar Y
  let e' : (X ⧸ pPrimeCore 2 X) ⧸ center (X ⧸ pPrimeCore 2 X) ≃*
      (Y ⧸ pPrimeCore 2 Y) ⧸ center (Y ⧸ pPrimeCore 2 Y) := (eX.trans e).trans eY.symm
  obtain ⟨-, hsX, a, b, hab⟩ := hX.2
  have : IsSimpleGroup ((X ⧸ pPrimeCore 2 X) ⧸ center (X ⧸ pPrimeCore 2 X)) := hsX
  refine ⟨Group.IsPerfect.ofSurjective (QuotientGroup.mk'_surjective _), e'.symm.isSimpleGroup,
    e' a, e' b, fun h => hab ?_⟩
  apply e'.injective
  rw [map_mul, map_mul, h]

end CFSG.ComponentClassification.HarrisLit.Q81
