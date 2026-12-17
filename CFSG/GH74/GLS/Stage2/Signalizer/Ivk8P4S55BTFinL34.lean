module

public import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8P4S55BTFinFour
public import CFSG.GH74.GLS.Stage2.Signalizer.Odd87L34Cls3
import Certificates.Kernel.L34Four.Final
import CFSG.Shared.LocalAnalysis.ComponentClassification.PSL3FourExactModel

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT

open Subgroup CFSG CFSG.Blueprint CFSG.Certificates CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Sporadic.Schreier CFSG.Sporadic.Schreier.Native FinGlue FinFour
  CFSG.ComponentClassification.PSL3Four

namespace FinL34


theorem noFourPerfIn_R : NoFourPerfIn R :=
  noFourPerfIn_of_reps (c := 1) (fun x hx => Or.inl hx) (mul_one 1)
    (fun x hx => by simpa using hx) [r₁, r₂, r₃, r₄] Nat.prime_two Nat.prime_three (by norm_num)
    (a := 30) (b := 30) KD.L34Four.l34Four_facts.1 KD.L34Four.l34Four_facts.2

end FinL34

theorem finCellB_l34 {Y : Type}
    [Group Y] (hY : LieModel Y .PSL 3 2 2) : FinCellB Y := by
  obtain ⟨e⟩ := EvenSporadicStandard.L34Q8.nonempty_equiv_S_of_lieModel hY
  exact finCellB_of (NoFourPerf.of_equiv
    (CFSG.GH74.GLS.Stage2.Signalizer.Odd87.Cls3.conjIso.trans (MulAut.congr e.symm)).symm
    (NoFourPerf.of_in FinL34.noFourPerfIn_R))

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT
