module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenKJPrimeTransport
import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open

theorem s16k_natOmegaPlus_zmod {W : Type} [CommGroup W] {H : Subgroup (MulAut W)}
    {I Z : Subgroup W} {n : ℕ} (h : NatOmegaPlus H I Z n 1) :
    (FFModel.nat (StatedOmega (StatedQuadPlus (n / 2) (ZMod 2)))).Realizes H I Z := by
  obtain ⟨-, F, hF, hfin, hcard, hreal⟩ := h
  obtain ⟨e⟩ := s16k_field_two (K := F) (by simpa using hcard)
  exact s16k_realizes_natOmega_map e
    (fun v => CFSG.ClassicalInvolution.Upgrade.statedQuadPlus_comp e v) hreal

theorem s16k_natOmegaMinus_zmod {W : Type} [CommGroup W] {H : Subgroup (MulAut W)}
    {I Z : Subgroup W} {n : ℕ} (h : NatOmegaMinus H I Z n 1) :
    (FFModel.nat (StatedOmega (StatedQuadMinus (n / 2) (ZMod 2) 1 1))).Realizes H I Z := by
  obtain ⟨-, F, hF, hfin, b, c, hcard, hpoly, hreal⟩ := h
  obtain ⟨e⟩ := s16k_field_two (K := F) (by simpa using hcard)
  obtain ⟨hb, hc⟩ := bc_of_irred e hpoly
  exact s16k_realizes_natOmega_map e
    (fun v => CFSG.ClassicalInvolution.Upgrade.statedQuadMinus_comp e hb hc v) hreal

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
