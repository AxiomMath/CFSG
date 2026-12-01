module

public import CFSG.ClassicalInvolution.Q3.Q3T7P24Final
public import CFSG.ClassicalInvolution.Q3.Q3T7P24H02

public section

set_option autoImplicit false

namespace CFSG.ClassicalInvolution.Q3.Q3T7P24

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Q3.Q3T7

section Inputs


@[expose] def Hyp51Three : Prop := Hyp51VertexThree ∧ Hyp51TwinInnerThree

theorem h3_of_inputs (h23 : Sup23_2Three) (h51 : Hyp51Three) : H3Three :=
  Q3T8.Asc77.S24B.h3_proved ⟨h23⟩ ⟨h51.1⟩ ⟨h51.2⟩

theorem c24_1Three_of_inputs (h23 : Sup23_2Three) (h51 : Hyp51Three) : C24_1Three :=
  c24_1Three_of_h3 (h3_of_inputs h23 h51)

end Inputs

end CFSG.ClassicalInvolution.Q3.Q3T7P24
