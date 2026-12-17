module

public import CFSG.LieType.Universal.Spin.Twisted.Datum
public import CFSG.LieType.Universal.Spin.Generation.Frame
public import CFSG.LieType.Universal.SpinClause0

public section

namespace CFSG.LieType.Universal.Spin.Twisted

open CliffordAlgebra QuadraticMap CFSG.LieType.RootSystem CFSG.ClassicalGroups.Orthogonal

variable (n : ℕ) {K : Type*} [Field K] {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)

theorem spinAction_twShortRoot_eq_eichler (i : Fin (n - 1)) (s : Bool) (p : Fin 2 → K) :
    spinAction (quadMinus n K b c) (twShortRoot n hirr i s (.ofAdd p)) =
      eichler (quadMinus n K b c) (minusVec n i s) (planeVec n p) := by
  refine LinearEquiv.ext fun v => ?_
  rw [spinAction_twShortRoot, eichler_apply (quadMinus_minusVec n b c i s)
    (polar_minusVec_planeVec n b c i s p), quadMinus_planeVec', add_smul, sub_sub]

theorem minusDatum_iSup_eq_top {K : Type} [Field K] [Finite K] {b c : K}
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hn : 4 ≤ n) :
    ⨆ γ ∈ roots (isFiniteType_cartanB (n - 1)) ∅, minusRootGroup n hirr γ = ⊤ := by
  have := isPerfect_spinGroup_quadMinus hn hirr
  refine (minusFrame n b c).toHypFrame.eq_top_of_longRoot_mem ?_ ?_ ?_
    (range_spinAction_quadMinus hn hirr).le
  · intro i j hij s t x
    have hγ := mem_roots_of_toStdB_eq_long n hij s t
      (toStdB_ofStdB (n - 1) (Pi.single i (boolSign s) + Pi.single j (boolSign t)))
    exact Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem hγ
      (longRoot_mem_minusRootGroup n hirr hij s t (toStdB_ofStdB (n - 1) _) x))
  · intro i s v hv
    rw [eq_planeVec_of_polar_minusVec n b c hv, minusFrame_vec,
      ← spinAction_twShortRoot_eq_eichler n hirr i s]
    have hγ := mem_roots_of_toStdB_eq_short n i s
      (toStdB_ofStdB (n - 1) (Pi.single i (boolSign s)))
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem hγ
      (twShortRoot_mem_minusRootGroup n hirr i s (toStdB_ofStdB (n - 1) _) _)))
  · intro v hv hQ
    rw [eq_planeVec_of_polar_minusVec n b c hv] at hQ ⊢
    rw [quadMinus_planeVec'] at hQ
    by_contra h0
    refine planeNorm_ne_zero hirr (fun hw => h0 ?_) hQ
    rw [hw, planeVec_zero]

end CFSG.LieType.Universal.Spin.Twisted

end

namespace CFSG.ClassicalInvolution.WeakCT
open CliffordAlgebra
open QuadraticMap
open CFSG.LieType.RootSystem
open CFSG.ClassicalGroups.Orthogonal
open CFSG.LieType.Universal.Spin
open CFSG.LieType.Universal.Spin.Twisted
open scoped MatrixGroups
variable {F : Type} [Field F] [Finite F] {b : F} {c : F} (hirr : ∀ s : F, s ^ 2 + b * s + c ≠ 0)

omit [Finite F] in
public theorem elementaryGroup_le_map_iSup_three :
    elementaryGroup (quadMinus 3 F b c) ≤
      (⨆ γ ∈ roots (isFiniteType_cartanB (3 - 1)) ∅, minusRootGroup 3 hirr γ).map
        (spinAction (quadMinus 3 F b c)) := by
  refine (minusFrame 3 b c).toHypFrame.elementaryGroup_le_map_spinAction ?_ ?_ ?_
  · intro i j hij s t x
    have hγ := mem_roots_of_toStdB_eq_long 3 hij s t
      (toStdB_ofStdB (3 - 1) (Pi.single i (boolSign s) + Pi.single j (boolSign t)))
    exact Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem hγ
      (longRoot_mem_minusRootGroup 3 hirr hij s t (toStdB_ofStdB (3 - 1) _) x))
  · intro i s v hv
    rw [eq_planeVec_of_polar_minusVec 3 b c hv, minusFrame_vec,
      ← spinAction_twShortRoot_eq_eichler 3 hirr i s]
    have hγ := mem_roots_of_toStdB_eq_short 3 i s
      (toStdB_ofStdB (3 - 1) (Pi.single i (boolSign s)))
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem hγ
      (twShortRoot_mem_minusRootGroup 3 hirr i s (toStdB_ofStdB (3 - 1) _) _)))
  · intro v hv hQ
    rw [eq_planeVec_of_polar_minusVec 3 b c hv] at hQ ⊢
    rw [quadMinus_planeVec'] at hQ
    by_contra h0
    refine planeNorm_ne_zero hirr (fun hw => h0 ?_) hQ
    rw [hw, planeVec_zero]

end CFSG.ClassicalInvolution.WeakCT
