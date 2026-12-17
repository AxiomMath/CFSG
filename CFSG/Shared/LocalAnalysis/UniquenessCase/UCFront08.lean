module

public import CFSG.LocalAnalysis.UniquenessCase.UCFront08
import CFSG.GroupTheory.PerfectResidualNodes
import CFSG.SignalizerFunctorTheorem.Nonsolvable.SolComponent.Radical

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.R8105
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem derInf8_map_conj (X : Subgroup G) (g : G) :
    F08.DerInf8 (X.map (MulAut.conj g).toMonoidHom) =
      (F08.DerInf8 X).map (MulAut.conj g).toMonoidHom := by
  have h := CFSG.SignalizerFunctorTheorem.Nonsolvable.map_perfectResidual_map
    (MulAut.conj g).toMonoidHom X
  simpa only [F08.DerInf8, CFSG.perfectResidual] using h.symm

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.R8105

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem isPerfect_derInf8 (X : Subgroup G) : Group.IsPerfect ↥(F08.DerInf8 X) := by
  have hperf : Group.IsPerfect ↥((⨅ n : ℕ, Subgroup.derivedSeries ↥X n) : Subgroup ↥X) :=
    CFSG.perfect_residual_characterization.2.2.1
  have := hperf
  unfold F08.DerInf8
  exact Group.IsPerfect.map X.subtype

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.UniquenessCase.UC22.F08
open scoped commutatorElement
variable {Y : Type} [Group Y]

public theorem commutator_derInf8_self [Finite Y] (F : Subgroup Y) :
    ⁅DerInf8 F, DerInf8 F⁆ = DerInf8 F := by
  have hperf : Group.IsPerfect ↥((⨅ n : ℕ, Subgroup.derivedSeries ↥F n) : Subgroup ↥F) :=
    CFSG.perfect_residual_characterization.2.2.1
  have := hperf
  have h : Group.IsPerfect ↥(DerInf8 F) := by
    unfold DerInf8
    exact Group.IsPerfect.map F.subtype
  exact Subgroup.isPerfect_iff.mp h

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
