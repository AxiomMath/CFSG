module

public import CFSG.Quasithin.Recognition.M12AmalCheck
public import CFSG.Quasithin.Recognition.M12AmalE8Check
import CFSG.Quasithin.Recognition.M12AmalInst

namespace CFSG.Quasithin.M12AmalE8
open Equiv
open CFSG.Open
open CFSG.Quasithin.M12Amal

public theorem telG_mul {i j : ℕ} (hi : i < 64) (hj : j < 64) : telG i * telG j = telG (tmul i j) := by
  obtain ⟨hk, he⟩ := tmul_chk i hi j hj
  exact eq_of_compL_eq hi hj hk he

end CFSG.Quasithin.M12AmalE8
