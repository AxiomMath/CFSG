module

public import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.Heis.CoordSpec
public import CFSG.Adapters.ProjectiveSpecialLinear

public noncomputable section

namespace CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.SeitzReduction

set_option linter.unusedSectionVars false


variable (τ : Tag) (K : Type) [Field K]

@[expose] def heisCoord : ModGL τ K → (Fin τ.rank → ℤ) → K :=
  Classical.choose (exists_heisCoord τ K)

theorem heisCoord_spec : HeisCoordSpec τ K (heisCoord τ K) :=
  Classical.choose_spec (exists_heisCoord τ K)

variable {τ K}

theorem heisCoord_one : heisCoord τ K 1 = 0 := by
  have h := (heisCoord_spec τ K).mul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  exact left_eq_add.1 h |>.symm ▸ rfl

theorem heisCoord_inv {q : ModGL τ K} (hq : q ∈ Qθ τ K) : heisCoord τ K q⁻¹ = -heisCoord τ K q := by
  have h := (heisCoord_spec τ K).mul q hq q⁻¹ (inv_mem hq)
  rw [mul_inv_cancel, heisCoord_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis

end

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrE8.HeisActAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.SeitzReduction
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis
set_option linter.unusedSectionVars false
variable {τ : Tag} {F : Type} [Field F]

public theorem _root_.CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredE6Aux.pinnedX_mem_Qθ_of_Deg1 {β : Fin τ.rank → ℤ} (hβ : β ∈ Deg1 τ) (t : F) :
    pinnedX τ F β t ∈ Qθ τ F :=
  pinnedX_mem_rootSpan ((CoordAux.mem_radRoots_iff β).2 (Or.inl hβ)) t

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrE8.HeisActAux

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrE8.HeisAux1
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.SeitzReduction
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis
set_option linter.unusedSectionVars false
variable {τ : Tag}

public theorem _root_.CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredF4Aux.Aux5.Qθ_ind {K : Type} [Field K] {P : ModGL τ K → Prop}
    (hone : P 1) (hmul : ∀ x y, x ∈ Qθ τ K → y ∈ Qθ τ K → P x → P y → P (x * y))
    (hinv : ∀ x, x ∈ Qθ τ K → P x → P x⁻¹)
    (h₁ : ∀ β ∈ Deg1 τ, ∀ t : K, P (pinnedX τ K β t))
    (h₂ : ∀ t : K, P (pinnedX τ K (highRoot τ) t)) :
    ∀ x ∈ Qθ τ K, P x := by
  let H : Subgroup (ModGL τ K) :=
    { carrier := {x | x ∈ Qθ τ K ∧ P x}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, hmul x y hx.1 hy.1 hx.2 hy.2⟩
      one_mem' := ⟨one_mem _, hone⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, hinv x hx.1 hx.2⟩ }
  have hle : Qθ τ K ≤ H := by
    show rootSpan τ K (parabolicRadicalRoots τ (Jθ τ)) ≤ H
    refine iSup₂_le fun α hα => ?_
    intro g hg
    obtain ⟨t, rfl⟩ := mem_rootSubgroup.1 hg
    rcases (CoordAux.mem_radRoots_iff α).1 hα with h | rfl
    · exact ⟨pinnedX_mem_rootSpan hα t, h₁ α h t⟩
    · exact ⟨pinnedX_mem_rootSpan hα t, h₂ t⟩
  exact fun x hx => (hle hx).2

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrE8.HeisAux1

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrE8.HeisAux1
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.SeitzReduction
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis
set_option linter.unusedSectionVars false
variable {τ : Tag}

public theorem comm_Qθ_pinnedX_of {F : Type} [Field F] {γ β : Fin τ.rank → ℤ}
    (hβ : β ∈ Deg1 τ) (hsum : γ + β = highRoot τ) (N c : F)
    (hform : ∀ s : F, pinnedX τ F γ s * pinnedX τ F β c * (pinnedX τ F γ s)⁻¹ *
      (pinnedX τ F β c)⁻¹ = pinnedX τ F (highRoot τ) (N * s * c))
    {q : ModGL τ F} (hq : q ∈ Qθ τ F) :
    q * pinnedX τ F β c * q⁻¹ * (pinnedX τ F β c)⁻¹ =
      pinnedX τ F (highRoot τ) (N * c * heisCoord τ F q γ) := by
  have hs := heisCoord_spec τ F
  refine IrredF4Aux.Aux5.Qθ_ind (P := fun x => x * pinnedX τ F β c * x⁻¹ * (pinnedX τ F β c)⁻¹ =
      pinnedX τ F (highRoot τ) (N * c * heisCoord τ F x γ)) ?_ ?_ ?_ ?_ ?_ q hq
  · show 1 * pinnedX τ F β c * 1⁻¹ * (pinnedX τ F β c)⁻¹ =
      pinnedX τ F (highRoot τ) (N * c * heisCoord τ F 1 γ)
    rw [heisCoord_one, Pi.zero_apply, mul_zero, pinnedX_zero, one_mul, inv_one, mul_one,
      mul_inv_cancel]
  · intro x z hx hz ex ez
    have hcomm : x * pinnedX τ F (highRoot τ) (N * c * heisCoord τ F z γ) =
        pinnedX τ F (highRoot τ) (N * c * heisCoord τ F z γ) * x :=
      (CoordAux.Uθ_comm (mem_rootSubgroup.2 ⟨_, rfl⟩)
        (parabolicRadical_le_posUnipotent (Jθ τ) hx)).symm
    show x * z * pinnedX τ F β c * (x * z)⁻¹ * (pinnedX τ F β c)⁻¹ =
      pinnedX τ F (highRoot τ) (N * c * heisCoord τ F (x * z) γ)
    calc x * z * pinnedX τ F β c * (x * z)⁻¹ * (pinnedX τ F β c)⁻¹
        = x * (z * pinnedX τ F β c * z⁻¹ * (pinnedX τ F β c)⁻¹) * x⁻¹ *
            (x * pinnedX τ F β c * x⁻¹ * (pinnedX τ F β c)⁻¹) := by group
      _ = x * pinnedX τ F (highRoot τ) (N * c * heisCoord τ F z γ) * x⁻¹ *
            pinnedX τ F (highRoot τ) (N * c * heisCoord τ F x γ) := by rw [ex, ez]
      _ = pinnedX τ F (highRoot τ) (N * c * heisCoord τ F z γ) *
            pinnedX τ F (highRoot τ) (N * c * heisCoord τ F x γ) := by
          rw [hcomm, mul_inv_cancel_right]
      _ = pinnedX τ F (highRoot τ) (N * c * heisCoord τ F (x * z) γ) := by
          rw [← pinnedX_add, hs.mul _ hx _ hz, Pi.add_apply]
          congr 1
          ring
  · intro x hx ex
    have hcomm : x⁻¹ * pinnedX τ F (highRoot τ) (-(N * c * heisCoord τ F x γ)) =
        pinnedX τ F (highRoot τ) (-(N * c * heisCoord τ F x γ)) * x⁻¹ :=
      (CoordAux.Uθ_comm (mem_rootSubgroup.2 ⟨_, rfl⟩)
        (parabolicRadical_le_posUnipotent (Jθ τ) (inv_mem hx))).symm
    show x⁻¹ * pinnedX τ F β c * x⁻¹⁻¹ * (pinnedX τ F β c)⁻¹ =
      pinnedX τ F (highRoot τ) (N * c * heisCoord τ F x⁻¹ γ)
    calc x⁻¹ * pinnedX τ F β c * x⁻¹⁻¹ * (pinnedX τ F β c)⁻¹
        = x⁻¹ * (x * pinnedX τ F β c * x⁻¹ * (pinnedX τ F β c)⁻¹)⁻¹ * x := by group
      _ = x⁻¹ * pinnedX τ F (highRoot τ) (-(N * c * heisCoord τ F x γ)) * x := by
          rw [ex, pinnedX_neg]
      _ = pinnedX τ F (highRoot τ) (-(N * c * heisCoord τ F x γ)) := by
          rw [hcomm, inv_mul_cancel_right]
      _ = pinnedX τ F (highRoot τ) (N * c * heisCoord τ F x⁻¹ γ) := by
          rw [heisCoord_inv hx, Pi.neg_apply]
          congr 1
          ring
  · intro δ hδ t
    show pinnedX τ F δ t * pinnedX τ F β c * (pinnedX τ F δ t)⁻¹ * (pinnedX τ F β c)⁻¹ =
      pinnedX τ F (highRoot τ) (N * c * heisCoord τ F (pinnedX τ F δ t) γ)
    rw [hs.pinnedX_deg1 δ hδ t]
    rcases eq_or_ne δ γ with rfl | hne
    · rw [hform t, Pi.single_eq_same]
      congr 1
      ring
    · have hnot : δ + β ∉ rootFinset τ := by
        intro hr
        have h2 := CoordAux.eq_highRoot_of_two_le (mem_rootFinset.1 hr) (by
          rw [Pi.add_apply, (CoordAux.mem_Deg1.1 hδ).2, (CoordAux.mem_Deg1.1 hβ).2]
          norm_num)
        rw [← hsum] at h2
        exact hne (add_right_cancel h2)
      rw [(CoordAux.commute_pinnedX_of_not_isRoot_add hδ hβ hnot t c).eq, mul_inv_cancel_right,
        mul_inv_cancel, Pi.single_eq_of_ne hne.symm, mul_zero, pinnedX_zero]
  · intro t
    show pinnedX τ F (highRoot τ) t * pinnedX τ F β c * (pinnedX τ F (highRoot τ) t)⁻¹ *
        (pinnedX τ F β c)⁻¹ =
      pinnedX τ F (highRoot τ) (N * c * heisCoord τ F (pinnedX τ F (highRoot τ) t) γ)
    rw [CoordAux.Uθ_comm (mem_rootSubgroup.2 ⟨t, rfl⟩) (CoordAux.pinnedX_mem_pos hβ c),
      mul_inv_cancel_right, mul_inv_cancel, hs.pinnedX_highRoot, Pi.zero_apply, mul_zero,
      pinnedX_zero]

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrE8.HeisAux1
