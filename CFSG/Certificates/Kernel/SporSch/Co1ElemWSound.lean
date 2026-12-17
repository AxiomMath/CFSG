module

public import Certificates.Data.Kernel.SporSch.Co1ElemW
public import CFSG.Certificates.Kernel.SporSch.Co1MatWSound

public section

set_option exponentiation.threshold 600

namespace CFSG.KS.SporSch.M24

open CFSG.Sporadic.Co1Schreier.Native CFSG.KS.Raw CFSG.KC.Enum

theorem mulK_lt24 (X Y : Nat) : mulK X Y < 2 ^ 576 := by
  apply Nat.lt_pow_two_of_testBit
  intro t ht
  unfold mulK
  rw [MatL.foldN_eq, MatL.pack_testBit (fun i => vmulK (rowK X i) Y), List.any_eq_false]
  intro i hi
  have hi24 := List.mem_range.1 hi
  rw [MatL.testBit_false_of_lt (MatL.vmulK_lt _ _) (by omega), Bool.and_false]
  exact Bool.false_ne_true

theorem mulWK_lt24 (X Y : Nat) : CFSG.KC.Co1B.mulWK X Y < 2 ^ 576 := by
  rw [CFSG.KC.Co1B.mulWK, CFSG.KC.F2W.mulW_eq, CFSG.KC.F2W.mulF_eq_orN]
  exact CFSG.KC.F2W.orN_fields_lt fun i _ => CFSG.KC.F2W.vmF_lt _ _ _

theorem mulWK_eq_mulK : CFSG.KC.Co1B.mulWK = mulK := by
  funext X Y
  apply co1Bfs_unpack_inj (mulWK_lt24 X Y) (mulK_lt24 X Y)
  rw [← mul_unpackW, MatL.unpack_mulK]

theorem powEW_eq : powEW = powK := by
  funext X e
  unfold powEW powK
  rw [mulWK_eq_mulK]

theorem eProdW_eq : eProdW = eProdK := by
  funext A n
  unfold eProdW eProdK
  rw [mulWK_eq_mulK, powEW_eq]

theorem incSlW_eq : incSlW = incSl := by
  funext A MsP lo len
  unfold incSlW incSl
  rw [eProdW_eq]

theorem eChkW_eq : eChkW = eK := by
  funext A MsP
  unfold eChkW eK
  rw [eProdW_eq]

end CFSG.KS.SporSch.M24

end
