module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC11Case2Nat
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC11Case2OrthCore
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC11OrthFrMain

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open Matrix

public theorem s16c11_modelRF3_orthMinus_free {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2)
    {m : ℕ} (hm : m = 3 ∨ m = 4) {b c : K} (hpoly : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    S16C11ModelRF3 (FFModel.nat
      (CFSG.MatrixModel.isometryCore (StatedQuadMinus m K b c))) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hK' : Fintype.card K = 2 := by rwa [← Nat.card_eq_fintype_card]
  let e : K ≃+* ZMod 2 := (ZMod.ringEquivOfPrime K Nat.prime_two hK').symm
  have hpoly' : ∀ t : ZMod 2, t ^ 2 + e b * t + e c ≠ 0 := by
    intro t h0
    apply hpoly (e.symm t)
    apply e.injective
    simpa using h0
  have hbc : e b = 1 ∧ e c = 1 := by
    have h0 := hpoly' 0
    have h1 := hpoly' 1
    generalize e b = x at h0 h1 ⊢
    generalize e c = y at h0 h1 ⊢
    revert x y
    decide
  obtain ⟨hb, hc⟩ := hbc
  have hmap := CFSG.ClassicalInvolution.Upgrade.map_closure_preserving e
    (CFSG.ClassicalInvolution.Upgrade.statedQuadMinus_comp (n := m) (b := b) (c := c) e hb hc)
  exact s16c11_modelRF3_of_ringEquiv e hmap (s16c11_modelRF3_orthMinus_zmod_struct hm)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
