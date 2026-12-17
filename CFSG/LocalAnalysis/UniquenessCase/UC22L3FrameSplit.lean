module

public import CFSG.LocalAnalysis.UniquenessCase.UC22L3Frame
public import CFSG.LocalAnalysis.UniquenessCase.UC22S2112aR34L3PSplitDefs
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open Subgroup
open CFSG.Blueprint (LieModel)

@[expose] def L3FrameExists (t : CFSG.Open.StatedLieTag) : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (p : ℕ), p.Prime → 5 ≤ p → LieModel X t 3 p 1 →
    Subgroup.center X = ⊥ ∧
      ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p) (F : L3Frame (MulAut X) p k),
        F.I = (MulAut.conj : X →* MulAut X).range ∧
          ∃ K₀ : Subgroup X, ⁅K₀, K₀⁆ = K₀ ∧ Nat.card K₀ = p * (p ^ 2 - 1) ∧
            F.Kb = K₀.map (MulAut.conj : X →* MulAut X)

@[expose] def L3ThreeNoFive : Prop :=
  ∀ (X : Type) [Group X] [Finite X], (LieModel X .PSL 3 3 1 ∨ LieModel X .PSU 3 3 1) →
    ¬ 5 ∣ Nat.card (MulAut X)

theorem l3InvertSplit_of_frames (hlin : L3FrameExists .PSL)
    (huni : L3FrameExists .PSU) (h3 : L3ThreeNoFive) : L3InvertSplit := by
  intro X _ _ p hp hp2 hX A S B hIA hS hBA hBab hBodd h3B h5B hperm hinv
  have : Finite (MulAut X) :=
    Finite.of_injective (fun α : MulAut X => (α : X → X)) DFunLike.coe_injective
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp3 : p = 3
  · subst hp3
    exact absurd (dvd_trans h5B (Subgroup.card_subgroup_dvd_card B)) (h3 X hX)
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    by_contra h
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · exact absurd hp (by norm_num)
  obtain ⟨hZ, k, _, _, _, F, hFI, K₀, hK₀, hK₀c, hFK⟩ :=
    hX.elim (hlin X p hp hp5) (huni X p hp hp5)
  refine F.exists_inv hp5 (hFI.le.trans hIA) hS hBab hBodd h3B h5B hperm ?_
  rintro g hg d hdB hdp hdK
  rw [hFI] at hg
  obtain ⟨x₀, rfl⟩ := hg
  let f : X →* X := (MulAut.conj x₀).toMonoidHom
  have hfinj : Function.Injective f := fun _ _ h => (MulAut.conj x₀).injective h
  refine hinv (K₀.map f) ?_ ?_ d hdB hdp ?_
  · rw [← Subgroup.map_commutator, hK₀]
  · rw [Subgroup.card_map_of_injective hfinj, hK₀c]
  · rintro _ ⟨y, hy, rfl⟩
    have hyK : MulAut.conj y ∈ F.Kb := by
      rw [hFK]
      exact ⟨y, hy, rfl⟩
    have h := hdK _ hyK
    have hconj : MulAut.conj x₀ * MulAut.conj y * (MulAut.conj x₀)⁻¹ = MulAut.conj (f y) := by
      rw [← map_mul, ← map_inv, ← map_mul]
      rfl
    rw [hconj] at h
    apply conj_inj_of_center_bot hZ
    rw [← mul_conj_mul_inv, h, mul_inv_cancel_right]

end CFSG.LocalAnalysis.UniquenessCase.UC22
