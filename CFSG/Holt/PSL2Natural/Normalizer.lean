module

public import CFSG.Holt.PSL2Natural.Defs
public import CFSG.Open.FusionDefs
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherLinearTwoEven
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.DihedralCore
import CFSG.Mathlib.FieldTheory.Finite.GaloisField

public section

namespace CFSG.Holt

open MulAction CFSG.GorensteinWalter CFSG.ComponentClassification.CatalogueSchreierLinearTwo
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher (even_linear_two_involution_normal_forms)
open CFSG.Open (fusionIsSylowIn)

variable {Δ : Type*} {L : Subgroup (Equiv.Perm Δ)} {n : ℕ}

private theorem IsNaturalPSL2.finite (hL : IsNaturalPSL2 L n) : Finite Δ := by
  obtain ⟨-, ψ, -⟩ := hL
  exact Finite.of_equiv _ ψ

end CFSG.Holt
