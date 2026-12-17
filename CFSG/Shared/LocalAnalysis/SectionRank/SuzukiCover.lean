module

public import CFSG.LocalAnalysis.ComponentClassification.AschbacherToolkitBenderAutSuzukiModel
import CFSG.LocalAnalysis.SectionRank.SuzukiCover

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.BenderSuzuki.MatrixGroups
open CFSG.BenderSuzuki.PFAppendixIII
open CFSG.ComponentClassification.AschbacherToolkit.Bender.SuzukiAut
open CFSG.SectionRank
open scoped Pointwise

public theorem card_torusSub (m : ℕ) (hm : 0 < m) :
    Nat.card (torusSub m) = 2 ^ (2 * m + 1) - 1 := by
  let K := BinaryGaloisField (2 * m + 1)
  have hbij : Function.Bijective
      (fun x : Kˣ => (⟨torus m x, torus_mem m x⟩ : torusSub m)) := by
    refine ⟨fun x y hxy => szTorus_injective m (Subtype.ext_iff.mp hxy), fun g => ?_⟩
    obtain ⟨x, hx⟩ := (mem_torusSub m hm).mp g.2
    exact ⟨x, Subtype.ext hx.symm⟩
  calc Nat.card (torusSub m) = Nat.card Kˣ :=
        (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
    _ = Nat.card K - 1 := Nat.card_units K
    _ = 2 ^ (2 * m + 1) - 1 := by rw [natCard_binaryGaloisField]

end CFSG.LocalAnalysis.UniquenessCase.UC22
