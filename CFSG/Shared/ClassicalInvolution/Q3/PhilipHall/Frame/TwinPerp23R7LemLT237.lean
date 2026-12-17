module

public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23R7Not9
import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23R7LemLT237
import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23R8L7Abs
import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23R8ZTwoSec

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.L7
open CFSG
open CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Disconnected.AschTight
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.PhilipHall.Frame
open CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.LemL
set_option linter.unusedSectionVars false
variable {n : ℕ} {Y : Type} [Group Y] [Finite Y] {R : Subgroup Y} {S : Sylow 2 R} {t : Y} {K' : Subgroup Y} {W : Subgroup Y} {u : Y} {e : Y} {g : Y} {Z : Subgroup Y} {V : Subgroup Y}

public theorem centModE_of_central (hc : P23Cfg n Y R S t K' W u e g) (hZ : P23ZData t u e Z) (hVZ : V ≤ Z)
    {c₁ c₂ : Y} (hc₁ : c₁ ∈ p23Orb Z t e) (hVc₁ : V ≤ aSub R Z c₁) (hc₂ : c₂ ∈ Z)
    (hc₂X : c₂ ∈ rLayerSub (Om R) V)
    (hcen : QuotientGroup.mk' (classicalInvolutionOddCore ↥(rLayerSub (Om R) V)) ⟨c₂, hc₂X⟩ ∈
      Subgroup.center (SecQuot (rLayerSub (Om R) V))) : CentModE R c₁ c₂ := by
  have hΩ : HypOmegaGen (Om R) := ZTwo.hΩ_of hc
  obtain ⟨-, hE₀E, hE₀X, hcov⟩ := LemL.p23_cover_V hc hZ hVZ hc₁ hVc₁
  have hc₁Z : c₁ ∈ Z := hZ.orb_le hc₁
  have hA : c₂ ∈ Subgroup.centralizer ((V ⊔ Subgroup.zpowers c₁ : Subgroup Y) : Set Y) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    exact hZ.comm h ((sup_le hVZ (Subgroup.zpowers_le.mpr hc₁Z)) hh) c₂ hc₂
  have hN := F7L.mem_normalizer_rLayerSub hΩ hA
  exact centMod_of_central_cover hE₀E hE₀X hcov hc₂X hcen
    (fun y hy => (Subgroup.mem_normalizer_iff.mp hN y).mp hy)
    (fun o ho => F7C.conj_mem_oddCoreOf_rLayer hΩ (hZ.le_cent hc₁Z hc₂) ho)

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.L7
