module

public import CFSG.LocalAnalysis.RankThreeUC.BinaryRepresentations.FixedSpace
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.DefsModule
import CFSG.Quasithin.Background.B1Coprime

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open CFSG.LocalAnalysis.RankThreeUC.BinaryRepresentations (hyperplanes)
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

public theorem f4d2_component_le_commSub (hW : ∀ w : W, w * w = 1)
    {z : MulAut W} (hz : orderOf z = 7) {E : Subgroup (MulAut W)} {M : Subgroup W}
    (hMstab : StableUnder E M) (hMfix : M ⊓ fixV E = ⊥)
    (hEcomm : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hzE : z ∈ E)
    {D : Subgroup (MulAut W)}
    (hD : D ∈ CFSG.LocalAnalysis.RankThreeUC.BinaryRepresentations.hyperplanes 7 E)
    (hzhyp : Subgroup.zpowers z ∈
      CFSG.LocalAnalysis.RankThreeUC.BinaryRepresentations.hyperplanes 7 E)
    (hDz : D ≠ Subgroup.zpowers z) :
    M ⊓ fixV D ≤ commSub ⊤ (Subgroup.zpowers z) := by
  classical
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hW2 : ∀ w : W, w ^ 2 = 1 := fun w => by rw [pow_two]; exact hW w
  have hZodd : Odd (Nat.card ↥(Subgroup.zpowers z)) := by
    rw [Nat.card_zpowers, hz]
    norm_num
  have hsup : D ⊔ Subgroup.zpowers z = E :=
    CFSG.LocalAnalysis.RankThreeUC.BinaryRepresentations.sup_eq_of_hyperplanes hD hzhyp hDz
  have hUstab : StableUnder (Subgroup.zpowers z) (M ⊓ fixV D) := by
    intro y hy m hm
    rw [Subgroup.mem_inf] at hm ⊢
    refine ⟨hMstab y (Subgroup.zpowers_le.mpr hzE hy) m hm.1, ?_⟩
    rw [mem_fixV] at hm ⊢
    intro d hd
    have hcomm : d * y = y * d :=
      hEcomm d (hD.1 hd) y (Subgroup.zpowers_le.mpr hzE hy)
    rw [← MulAut.mul_apply, hcomm, MulAut.mul_apply, hm.2 d hd]
  have hfix : (M ⊓ fixV D) ⊓ fixV (Subgroup.zpowers z) = ⊥ := by
    rw [inf_assoc, ← RankThree.S4Free.Stell.fixV_sup_eq_inf D (Subgroup.zpowers z), hsup, hMfix]
  have hdec := CFSG.Quasithin.B1.coprime_decomp hW2 hZodd hUstab
  have hEq : M ⊓ fixV D = commSub (M ⊓ fixV D) (Subgroup.zpowers z) := by
    have h := hdec.1
    rw [hfix, bot_sup_eq] at h
    exact h.symm
  calc M ⊓ fixV D = commSub (M ⊓ fixV D) (Subgroup.zpowers z) := hEq
    _ ≤ commSub ⊤ (Subgroup.zpowers z) := commSub_mono le_top le_rfl

end CFSG.LocalAnalysis.WeakClosure81
