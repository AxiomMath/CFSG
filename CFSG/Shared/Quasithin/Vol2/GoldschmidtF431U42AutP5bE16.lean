module

public import CFSG.Quasithin.Vol2.GoldschmidtF431U42AutP1Tau
import CFSG.Quasithin.Vol2.GoldschmidtF431U42AutP5bE16
import CFSG.Quasithin.Vol2.GoldschmidtF431U42AutP5bVA

namespace CFSG.GH74.QTGen4.U42
open CFSG.Quasithin
open CFSG.Quasithin.H13.F431.U42Aut
open U42F431

public theorem ext_card_VA :
    Nat.card VA = 16 := by
  have h1 := card_VA_ge
  have h2 := card_le_length_of_reps VA (F := Vl) fun s hs => (mem_VA_iff s).mp hs
  rw [Vl_length] at h2
  omega

end CFSG.GH74.QTGen4.U42
