module

public import CFSG.LocalAnalysis.GLTheoremA.S12.Inputs123
import CFSG.Adapters.TauCetiLieModels
import CFSG.Models.Blueprint
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

namespace CFSG.LocalAnalysis.GLTheoremA.I167
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
set_option linter.unusedSectionVars false

public theorem exists_label_isLnA_aux1 {S : Type} [Group S] {n : ℕ} (hn : 5 ≤ n)
    (h : catalogIs S (isLnA n 2)) : CFSG.Blueprint.LieModel S .PSL n 2 1 := by
  obtain ⟨i, hi, ⟨e⟩⟩ := h
  unfold isLnA at hi
  rcases hi with hi | hs | hs | hs | hs
  · cases i with
    | cyclic p hp => simp [onLie] at hi
    | alternating d hd => simp [onLie] at hi
    | sporadic s => simp [onLie] at hi
    | lie d =>
      obtain ⟨t, hv⟩ := d
      cases t with
      | A r q =>
        simp only [onLie, isLnEps] at hi
        obtain ⟨hr, hq⟩ := hi
        obtain ⟨h1, h2⟩ := primePower_eq_of_card_pow Nat.prime_two (s := 1) (by norm_num)
          (hq.trans (by norm_num))
        have hm : CFSG.Models.LieModel S .PSL n 2 1 := by
          simpa [h1, h2, hr] using CFSG.Models.lieModel_A r q hv e
        exact CFSG.Models.LieModel.toBlueprint (by decide) hm
      | _ => simp [onLie, isLnEps] at hi
  · omega
  · omega
  · omega
  · omega

end CFSG.LocalAnalysis.GLTheoremA.I167
