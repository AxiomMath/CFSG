module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.GH74.GLS.IVK.Defs
public import CFSG.GH74.GLS.Stage1.Thm2.Recip.Core
public import CFSG.GroupTheory.ABGDGroups.LinearASeven
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.GroupTheory.SpecificGroups.Dihedral

public section

namespace CFSG.GH74.GLS.IVK.Lifted

open Subgroup Matrix CFSG CFSG.GH74.GLS CFSG.GH74.GLS.IVK CFSG.GorensteinWalter CFSG.ABGLocalTools
  CFSG.ABGDGroups CFSG.Assembly.LowTwoRank CFSG.GH74.GLS.Stage1.Thm2.Recip
  CFSG.ComponentClassification.CatalogueSchreierLinearTwo

section Dihedral

theorem isSolvable_of_isDihedralOrder {Y : Type} [Group Y] {m : ℕ} (h : IsDihedralOrder Y m) :
    Group.IsSolvable Y := by
  obtain ⟨k, -, hk, ⟨e⟩⟩ := h
  have : NeZero k := ⟨by omega⟩
  have := isSolvable_dihedralGroup k
  exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective

end Dihedral

end CFSG.GH74.GLS.IVK.Lifted
