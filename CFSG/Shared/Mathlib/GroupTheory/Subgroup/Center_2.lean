module

public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.GroupTheory.Subgroup.Center

namespace CFSG
open Subgroup
variable {S : Type*} {T : Type*} [Group S] [Group T]

public theorem map_center_subtype_of_mulEquiv (φ : S ≃* T) (K : Subgroup S) :
    ((center K).map K.subtype).map φ.toMonoidHom =
      (center (K.map φ.toMonoidHom)).map (K.map φ.toMonoidHom).subtype := by
  ext x
  rw [mem_map_subtype_center]
  constructor
  · rintro ⟨y, hy, rfl⟩
    replace hy := (mem_map_subtype_center K y).mp hy
    refine ⟨⟨y, hy.1, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom]
    rw [← map_mul, ← map_mul, hy.2 z hz]
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    refine ⟨y, (mem_map_subtype_center K y).mpr ⟨hy, fun z hz => φ.injective ?_⟩, rfl⟩
    have := h (φ z) ⟨z, hz, rfl⟩
    simpa only [MulEquiv.coe_toMonoidHom, map_mul] using this

end CFSG

namespace CFSG.RankThree.PartTwo.Sec12.Item125Diag
open CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_range_conj_mul (X : Type*) [Group X] [Finite X] :
    Nat.card (MulAut.conj : X →* MulAut X).range * Nat.card (Subgroup.center X) =
      Nat.card X := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center X)]
  congr 1
  rw [← conj_ker_eq_center]
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv).symm

end CFSG.RankThree.PartTwo.Sec12.Item125Diag
