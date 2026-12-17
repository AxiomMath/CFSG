module

public import CFSG.GH74.Generic.BProg.Vocab
public import CFSG.GH74.Generic.S3.FourGroup
import CFSG.Mathlib.Algebra.Field.ZMod

namespace CFSG.GH74.Generic.BProg.B3.S3Rk1Four

public theorem cycFour_of_qShape3 {Kt : Type} [Group Kt] (h : QShape3 Kt) : S3.CycFour Kt := by
  obtain ⟨p, f, hp, hp2, hq, hL | hL⟩ := h
  · obtain ⟨-, -, F, _, _, hF, ⟨e⟩⟩ := lieModel_psl_data hL
    exact S3.CycFour.of_mulEquiv e.symm
      (S3.cycFour_psl (Ring.two_ne_zero (ringChar_ne_two_of_card hp hp2 hF)))
  · obtain ⟨-, hf, F, _, _, hF, ⟨e⟩⟩ := lieModel_psu_data hL
    have hU : CFSG.LocalAnalysis.ComponentInitial.UnitaryFieldData p f F :=
      ⟨hp, hf, by rw [hF, ← pow_mul, mul_comm]⟩
    exact S3.CycFour.of_mulEquiv e.symm (S3.cycFour_psu hU hp2)

end CFSG.GH74.Generic.BProg.B3.S3Rk1Four
