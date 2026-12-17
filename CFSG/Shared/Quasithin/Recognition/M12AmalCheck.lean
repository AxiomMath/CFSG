module

public import CFSG.Quasithin.Recognition.M12AmalCheck
public import CFSG.Quasithin.Recognition.M12AmalE8Check

namespace CFSG.Quasithin.M12AmalE8
open Equiv
open CFSG.Open
open CFSG.Quasithin.M12Amal

public theorem telG_inv {i : ℕ} (hi : i < 64) : (telG i)⁻¹ = telG (tinv i) := by
  obtain ⟨hk, he⟩ := tinv_chk i hi
  have : telG i * telG (tinv i) = 1 :=
    eq_of_reprG (reprG_mul (reprG_tel i hi) (reprG_tel _ hk))
      (show ReprG (compL (tl i) (tl (tinv i))) 1 by rw [he]; exact reprG_one)
  exact inv_eq_of_mul_eq_one_right this

end CFSG.Quasithin.M12AmalE8
