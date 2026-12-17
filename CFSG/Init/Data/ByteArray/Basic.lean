module
public import Init.Core
public import Init.Data.ByteArray.Basic
public import Init.GetElem


/-!
# Supplementary lemmas for `Init.Data.ByteArray.Basic`

Lemmas about notions from `Init.Data.ByteArray.Basic` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem byteArray_eq_of_beq {a b : ByteArray} (h : (a == b) = true) : a = b := by
  have h' : (a.data == b.data) = true := h
  exact ByteArray.ext (beq_iff_eq.1 h')

theorem data_set! (b : ByteArray) (m : Nat) (x : UInt8) :
    (b.set! m x).data = b.data.set! m x := rfl

theorem get!_data (x : ByteArray) (i : Nat) : x.get! i = x.data[i]! := by
  cases x
  rfl

section

theorem bytes_get (b : ByteArray) (n : Nat) : b[n]! = b.get! n := by
  rcases b with ⟨bs⟩
  by_cases h : n < bs.size
  · rw [getElem!_pos (ByteArray.mk bs) n h]
    change bs[n] = bs[n]!
    rw [getElem!_pos bs n h]
  · rw [getElem!_neg (ByteArray.mk bs) n h]
    change default = bs[n]!
    rw [getElem!_neg bs n h]

end

end CFSG
