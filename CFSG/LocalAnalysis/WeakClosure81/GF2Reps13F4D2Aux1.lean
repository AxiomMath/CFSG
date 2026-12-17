module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour.Hyperplanes
public import CFSG.LocalAnalysis.WeakClosure81.GF2Reps13OneBetaCA
public import CFSG.Quasithin.Background.B1Coprime
import CFSG.Shared.LocalAnalysis.UniquenessCase.PartTwo.DefsModule_3

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.LocalAnalysis.UniquenessCase.PartTwo CFSG.Quasithin CFSG.Open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour
open CFSG.LocalAnalysis.RankThreeUC.BinaryRepresentations (hyperplanes)
open scoped commutatorElement

variable {W : Type} [CommGroup W] [Finite W]

theorem f4d2_sum_rk_le_commSub_ne (hW : ∀ w : W, w * w = 1)
    {E : Subgroup (MulAut W)}
    (hdec : iSupIndep (fun D : hyperplanes 7 E => hypPart E D))
    (hMstab : StableUnder E (commSub ⊤ E)) (hMfix : commSub ⊤ E ⊓ fixV E = ⊥)
    (hEcomm : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    {z : MulAut W} (hz : orderOf z = 7) (hzE : z ∈ E)
    (hzhyp : Subgroup.zpowers z ∈ hyperplanes 7 E)
    (T : Finset (Subgroup (MulAut W))) (hT : ∀ D ∈ T, D ∈ hyperplanes 7 E)
    (hTz : ∀ D ∈ T, D ≠ Subgroup.zpowers z) :
    ∑ D ∈ T, rk ↥(hypPart E D) ≤ rk ↥(commSub ⊤ (Subgroup.zpowers z)) := by
  classical
  have hsum := Inputs1719.SevenFour.rk_iSup_hypPart_eq_sum hdec T hT
  have hle : (⨆ D ∈ T, hypPart E D) ≤ commSub ⊤ (Subgroup.zpowers z) := by
    refine iSup_le fun D => iSup_le fun hD => ?_
    exact f4d2_component_le_commSub hW hz hMstab hMfix hEcomm hzE (hT D hD) hzhyp (hTz D hD)
  calc ∑ D ∈ T, rk ↥(hypPart E D) = rk ↥(⨆ D ∈ T, hypPart E D) := hsum.symm
    _ ≤ rk ↥(commSub ⊤ (Subgroup.zpowers z)) := rk_mono hle

end CFSG.LocalAnalysis.WeakClosure81
