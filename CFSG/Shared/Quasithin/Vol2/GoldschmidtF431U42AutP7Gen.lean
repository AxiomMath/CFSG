module

public import CFSG.Quasithin.Vol2.GoldschmidtF431U42AutP0
public import CFSG.Quasithin.Vol2.GoldschmidtF431U42AutP7DatD1
import CFSG.Quasithin.Vol2.GoldschmidtF431U42AutP7Card
import CFSG.Quasithin.Vol2.GoldschmidtF431U42AutP7Gen

namespace CFSG.Quasithin.H13.F431.U42Aut
open CFSG.Quasithin
open CFSG.QuasithinUnique
open CFSG.Open
open U42F431
open CFSG.Quasithin.H13.F431.U42 (P45)

public theorem Dl1_complete :
    ∀ g ∈ P1h ⊓ Subgroup.centralizer ({fhatA} : Set Ah), ∃ l ∈ Dl1, RepL l (g : P45) :=
  rep_mem_D D1w Dl1 Dl1_eq (fun w hw => mem_P1h_of_repL (repL_aW w) (D1_check.2.2.1 w hw))
    D1_check.2.2.2 D1_check.1 card_C1 D1_check.2.1

end CFSG.Quasithin.H13.F431.U42Aut
