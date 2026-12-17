
module

public import CFSG.Quasithin.Background.A3StructureDefs
public import CFSG.LinearAlgebra.LinearGroups.Perfect
public import CFSG.LocalAnalysis.SectionRank.Ccomm.PrimeLinear
import CFSG.Adapters.StatedPSLTwo
import CFSG.Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Combinatorics.Additive.FreimanHom
import CFSG.Shared.LinearAlgebra.LinearGroups.Perfect

public section

namespace CFSG.Quasithin.A36B

open Matrix

theorem isQuasisimple_sl2 {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) :
    CFSG.IsQuasisimple (SpecialLinearGroup (Fin 2) (ZMod r)) := by
  have := Fact.mk hr
  have hperf := A313.isPerfect_sl2 hr h5
  have hsimple : IsSimpleGroup (SpecialLinearGroup (Fin 2) (ZMod r) ⧸
      Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod r))) := isSimple_psl2 hr h5
  refine ⟨hperf, hsimple, ?_⟩
  by_contra hcon
  push Not at hcon
  have hcomm : IsMulCommutative (SpecialLinearGroup (Fin 2) (ZMod r) ⧸
      Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod r))) := ⟨⟨fun a b => hcon a b⟩⟩
  exact Group.IsPerfect.not_isMulCommutative _ hcomm

theorem sq_eq_one_of_mem_center_sl2 {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    {z : SpecialLinearGroup (Fin 2) (ZMod r)} (hz : z ∈ Subgroup.center _) : z ^ 2 = 1 := by
  have h1 := pow_card_eq_one' (G := Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod r)))
    (x := ⟨z, hz⟩)
  rw [A313.card_center_sl2 hr hr2] at h1
  exact congrArg Subtype.val h1

theorem isPSL_of_mulEquiv {r : ℕ} {Y Y' : Type} [Group Y] [Group Y'] (e : Y' ≃* Y)
    (h : IsPSL 2 r 1 Y) : IsPSL 2 r 1 Y' := by
  obtain ⟨hadm, K, hK, hfin, hcard, ⟨f⟩⟩ := h
  exact ⟨hadm, K, hK, hfin, hcard, ⟨e.trans f⟩⟩

end CFSG.Quasithin.A36B
