module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.F151Defs
import CFSG.LocalAnalysis.GLTheoremA.CatA.T171ShapeFamInOrthTransMark
public import CFSG.LocalAnalysis.GLTheoremA.CatA.MIAut
import CFSG.Shared.LocalAnalysis.GLTheoremA.CatA.MIAut

public section

namespace CFSG.LocalAnalysis.GLTheoremA.F151

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.LocalAnalysis.GLTheoremA

private theorem isOrthIdx_iff {idx : TauCeti.LieTypeIndex} :
    isOrthIdx idx ↔ ∃ (n : ℕ) (q : TauCeti.PrimePower),
      idx = .D n q ∨ idx = .twistedD n q := by
  cases idx <;> simp [isOrthIdx]

theorem orthModelTrans_holds : OrthModelTrans := by
  intro hIso hPlus hMinus S _ _ p hp hp2 hcat hshape
  obtain ⟨i, hi, ⟨e⟩⟩ := hcat
  cases i with
  | lie d =>
    obtain ⟨idx, hvalid⟩ := d
    simp only [onLie, CharTwoOf] at hi
    obtain ⟨horth, hchar⟩ := hi
    rw [isOrthIdx_iff] at horth
    obtain ⟨m, q, rfl | rfl⟩ := horth
    · have hq2 : q.p = 2 := by simpa using hchar
      have hm4 : 4 ≤ m := by
        have h := hvalid
        rw [TauCeti.LieTypeIndex.valid_iff] at h
        simpa [TauCeti.LieTypeIndex.inStandardRange_iff] using h.1
      have hcatD : catalogIs S (onLie fun i => ∃ q' : TauCeti.PrimePower,
          i = .D m q' ∧ q'.card = 2 ^ q.exponent) := by
        refine ⟨.lie ⟨.D m q, hvalid⟩, ⟨q, rfl, ?_⟩, ⟨e⟩⟩
        rw [TauCeti.PrimePower.card_def, hq2]
      have hLM := T171Sh.lieModel_of_catalogIs_D hcatD
      have hclass := hLM.statedClassicalModel (by simp [CFSG.Blueprint.classicalTags])
      obtain ⟨-, K, hKfield, hKfinite, hKcard, ⟨eS⟩⟩ := hclass
      let : Field K := hKfield
      let : Finite K := hKfinite
      have hplus := hPlus m q.exponent K hm4 hKcard p hp hp2
      have eS' : S ≃* CFSG.Assembly.LargeEvenProj
          (CFSG.Assembly.LargeEvenOmega (CFSG.Assembly.LargeEvenQPlus K m)) := eS
      exact (hIso markTransport_holds) _ _ eS'.symm p hplus
    · have hq2 : q.p = 2 := by simpa using hchar
      have hm4 : 4 ≤ m := by
        have h := hvalid
        rw [TauCeti.LieTypeIndex.valid_iff] at h
        exact TauCeti.LieTypeIndex.four_le_of_twistedD_inStandardRange h.1
      have hcatD : catalogIs S (onLie fun i => ∃ q' : TauCeti.PrimePower,
          i = .twistedD m q' ∧ q'.card = 2 ^ q.exponent) := by
        refine ⟨.lie ⟨.twistedD m q, hvalid⟩, ⟨q, rfl, ?_⟩, ⟨e⟩⟩
        rw [TauCeti.PrimePower.card_def, hq2]
      have hLM := T171Sh.lieModel_of_catalogIs_twistedD hcatD
      have hclass := hLM.statedClassicalModel (by simp [CFSG.Blueprint.classicalTags])
      obtain ⟨-, K, hKfield, hKfinite, hKcard, b, c, hbc, ⟨eS⟩⟩ := hclass
      let : Field K := hKfield
      let : Finite K := hKfinite
      have hminus := hMinus m q.exponent K hm4 hKcard b c hbc p hp hp2
      have eS' : S ≃* CFSG.Assembly.LargeEvenProj
          (CFSG.Assembly.LargeEvenOmega (CFSG.Assembly.LargeEvenQMinus (m - 1) b c)) :=
        eS.trans (CFSG.StandardType.omegaMinusProjEquiv m b c).symm
      exact (hIso markTransport_holds) _ _ eS'.symm p hminus
  | cyclic n hn => simp [onLie] at hi
  | alternating n hn => simp [onLie] at hi
  | sporadic s => simp [onLie] at hi

end CFSG.LocalAnalysis.GLTheoremA.F151

end
