module

public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieRowY1KerA4Lift
public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieRowY1Pieces
public import CFSG.Adapters.TauCetiLieModels
import CFSG.Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie

open CFSG.Open CFSG.LocalAnalysis.GLTheoremA.KD264LieA4

theorem KD264Y1KerA4_holds : KD264Y1KerA4 := by
  unfold KD264Y1KerA4 KD264Y1Kernel
  intro d _hfin _hns _hk2 _hk3 hP E hE hc
  obtain ⟨d1, hd1⟩ := d
  obtain ⟨q, rfl, h3⟩ := hP
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hcard : Nat.card (GaloisField q.p q.exponent) = q.card := by
    rw [CFSG.Models.card_galoisField q, TauCeti.PrimePower.card_def q]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_three_of_dvd (GaloisField q.p q.exponent)
    (by rw [hcard]; exact h3)
  let e := CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 3 q hd1
  apply kerConcl_of_equiv e E
  apply kerConcl_PSL4 hζ
  · exact isElemAbelian_three_map e hE
  · rw [Subgroup.card_map_of_injective e.injective, hc]

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie

end
