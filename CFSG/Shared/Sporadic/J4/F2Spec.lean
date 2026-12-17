module

public import CFSG.Sporadic.J4.F2Spec
public import Certificates.Data.J4M2.Orbit

namespace CFSG.AGLEmbeddingD2.Wilson.MaximalityAmbient.EncBridge
open CFSG.Sporadic.J4
open CFSG.Sporadic.J4.Native
open CFSG.Quasithin.J4M2

public theorem natToV2_toNat (n : Nat) : (natToV2 n).toNat = n % 2 ^ 128 := by
  unfold natToV2 V2.toNat
  simp only [UInt64.toNat_ofNat']
  have h : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
  rw [h, Nat.mod_mul, Nat.mod_mod]

end CFSG.AGLEmbeddingD2.Wilson.MaximalityAmbient.EncBridge
