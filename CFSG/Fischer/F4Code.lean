module

public import CFSG.Fischer.F4
public import Certificates.Data.CFSGNative.F4.Basic
public import Mathlib.Data.LawfulXor.Basic

public section

namespace CFSG.Fischer

open CFSG.F4.Native

theorem code_mul (x y : F4) : (x * y).code.val = f4mul x.code.val y.code.val := by
  revert x y; decide

theorem code_zero : (0 : F4).code.val = 0 := rfl

@[expose] def codeOf (v : Fin 6 → F4) : ℕ :=
  (v 0).code.val + 4 * (v 1).code.val + 16 * (v 2).code.val + 64 * (v 3).code.val +
    256 * (v 4).code.val + 1024 * (v 5).code.val

theorem codeOf_lt (v : Fin 6 → F4) : codeOf v < 4096 := by
  have := AGLEmbedding.code_val_lt (v 0); have := AGLEmbedding.code_val_lt (v 1); have := AGLEmbedding.code_val_lt (v 2)
  have := AGLEmbedding.code_val_lt (v 3); have := AGLEmbedding.code_val_lt (v 4); have := AGLEmbedding.code_val_lt (v 5)
  unfold codeOf; omega

theorem coord_codeOf (v : Fin 6 → F4) (i : Fin 6) : coord (codeOf v) i.val = (v i).code.val := by
  have := AGLEmbedding.code_val_lt (v 0); have := AGLEmbedding.code_val_lt (v 1); have := AGLEmbedding.code_val_lt (v 2)
  have := AGLEmbedding.code_val_lt (v 3); have := AGLEmbedding.code_val_lt (v 4); have := AGLEmbedding.code_val_lt (v 5)
  unfold coord codeOf
  fin_cases i <;> simp <;> omega

@[expose] def vecOfCode (c : ℕ) : Fin 6 → F4 := fun i => ⟨⟨coord c i.val, by unfold coord; omega⟩⟩

theorem vecOfCode_codeOf (v : Fin 6 → F4) : vecOfCode (codeOf v) = v := by
  funext i
  apply Quasithin.H.L34Z.f4_eq_of_code
  show coord (codeOf v) i.val = _
  exact coord_codeOf v i

theorem foldl_xor_six (f : ℕ → ℕ) :
    (List.range 6).foldl (fun acc i => acc ^^^ f i) 0 =
      f 0 ^^^ f 1 ^^^ f 2 ^^^ f 3 ^^^ f 4 ^^^ f 5 := by
  simp [List.range_succ]

@[expose] def hermStd (x y : Fin 6 → F4) : F4 := ∑ i, x i * (y i) ^ 2

theorem code_sum_six (f : Fin 6 → F4) :
    (∑ i, f i).code.val =
      (f 0).code.val ^^^ (f 1).code.val ^^^ (f 2).code.val ^^^ (f 3).code.val ^^^
        (f 4).code.val ^^^ (f 5).code.val := by
  rw [Fin.sum_univ_six, Quasithin.H13.Ch9.L34Q.code_val_add, Quasithin.H13.Ch9.L34Q.code_val_add, Quasithin.H13.Ch9.L34Q.code_val_add, Quasithin.H13.Ch9.L34Q.code_val_add, Quasithin.H13.Ch9.L34Q.code_val_add]

theorem hermC_codeOf (x y : Fin 6 → F4) : hermC (codeOf x) (codeOf y) = (hermStd x y).code.val := by
  unfold hermC hermStd
  rw [foldl_xor_six, code_sum_six]
  simp only [pow_two, code_mul]
  have hx : ∀ k : Fin 6, coord (codeOf x) k.val = (x k).code.val := coord_codeOf x
  have hy : ∀ k : Fin 6, coord (codeOf y) k.val = (y k).code.val := coord_codeOf y
  have h0x : coord (codeOf x) 0 = (x 0).code.val := hx 0
  have h1x : coord (codeOf x) 1 = (x 1).code.val := hx 1
  have h2x : coord (codeOf x) 2 = (x 2).code.val := hx 2
  have h3x : coord (codeOf x) 3 = (x 3).code.val := hx 3
  have h4x : coord (codeOf x) 4 = (x 4).code.val := hx 4
  have h5x : coord (codeOf x) 5 = (x 5).code.val := hx 5
  have h0y : coord (codeOf y) 0 = (y 0).code.val := hy 0
  have h1y : coord (codeOf y) 1 = (y 1).code.val := hy 1
  have h2y : coord (codeOf y) 2 = (y 2).code.val := hy 2
  have h3y : coord (codeOf y) 3 = (y 3).code.val := hy 3
  have h4y : coord (codeOf y) 4 = (y 4).code.val := hy 4
  have h5y : coord (codeOf y) 5 = (y 5).code.val := hy 5
  rw [h0x, h1x, h2x, h3x, h4x, h5x, h0y, h1y, h2y, h3y, h4y, h5y]

end CFSG.Fischer

end

namespace CFSG.KC.Misc.Lines
open CFSG.Fischer

public theorem codeOf_vecOfCode' {c : ℕ} (hc : c < 4096) : codeOf (vecOfCode c) = c := by
  show c / 4 ^ 0 % 4 + 4 * (c / 4 ^ 1 % 4) + 16 * (c / 4 ^ 2 % 4) + 64 * (c / 4 ^ 3 % 4) +
    256 * (c / 4 ^ 4 % 4) + 1024 * (c / 4 ^ 5 % 4) = c
  norm_num
  omega

end CFSG.KC.Misc.Lines

namespace CFSG.LargeExtraspecial.SMod20.Aut
open CFSG.Fischer
open CFSG.F4.Native

public theorem hermC_vecOfCode (c d : ℕ) :
    hermC c d = (hermStd (vecOfCode c) (vecOfCode d)).code.val := by
  unfold hermC hermStd
  rw [foldl_xor_six, code_sum_six]
  simp only [pow_two, code_mul]
  rfl

end CFSG.LargeExtraspecial.SMod20.Aut

namespace CFSG.KC.U6.Snd
open CFSG.F4.Native

public theorem coord_lt (c i : ℕ) : coord c i < 4 := Nat.mod_lt _ (by norm_num)

end CFSG.KC.U6.Snd

namespace CFSG.SmithE.K
open CFSG.F4.Native

public theorem f4mul_lt (x y : Nat) : f4mul x y < 4 := by
  unfold f4mul
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le (Nat.mod_lt _ (by norm_num))
    (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))))) (by norm_num)

end CFSG.SmithE.K
