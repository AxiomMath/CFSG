module

public import CFSG.Quasithin.Background.B5Inputs
import CFSG.Quasithin.H13.VolII16SL3

namespace CFSG.Quasithin.H13.VolI

public theorem asI16Cover_holds : AsI16Cover := by
  intro V _ _ hV2 L hI h
  rcases h with ⟨n, hn, h⟩ | h | h
  · exact binaryNaturalSL_three_eq_bot hV2 hI hn h
  · exact binaryNaturalSL_four_eq_bot hV2 hI h
  · exact binaryNaturalSL_five_eq_bot hV2 hI h

end CFSG.Quasithin.H13.VolI
