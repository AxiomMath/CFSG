module

public import CFSG.Foundations.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG.ComponentClassification.GSLit
open CFSG
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem conjugate_centralizer (F : Subgroup G) (g : G) :
    conjugate (centralizer (F : Set G)) g = centralizer (conjugate F g : Set G) :=
  map_centralizer_mulAut (MulAut.conj g⁻¹) F

end CFSG.ComponentClassification.GSLit
