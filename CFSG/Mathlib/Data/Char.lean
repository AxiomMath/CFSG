module

public import Mathlib.Data.Char
public import Mathlib.Order.Lattice
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Char.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.SimpLemmas
public import Mathlib.Computability.Reduce

/-!
# Supplementary lemmas for `Mathlib.Data.Char`

Lemmas about notions from `Mathlib.Data.Char` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem beq_char (c d : Char) : (c == d) = (c.toNat == d.toNat) :=
  Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, beq_iff_eq]; exact Char.toNat_inj.symm)

section

theorem charOfNat_toNat {c : ℕ} (hc : c < 128) : (Char.ofNat c).toNat = c := by
  rw [Char.toNat_ofNat, ite_eq_left]
  exact Or.inl (by omega)

theorem ofNat_toNat_cases (c : ℕ) :
    ((Char.ofNat c).toNat = c ∨ (Char.ofNat c).toNat = 0) ∧
      (c < 128 → (Char.ofNat c).toNat = c) := by
  unfold Char.ofNat
  split
  · exact ⟨Or.inl rfl, fun _ => rfl⟩
  · rename_i h
    exact ⟨Or.inr rfl, fun hc => absurd (Or.inl (by omega)) h⟩

end

end CFSG

end

namespace CFSG.KS.PK.F42Parse

public theorem digit_ofNat (c : ℕ) :
    (if (decide ('0' ≤ Char.ofNat c) && decide (Char.ofNat c ≤ '9')) = true then
        (Char.ofNat c).toNat - '0'.toNat else 0) = if 48 ≤ c ∧ c ≤ 57 then c - 48 else 0 := by
  obtain ⟨h1, h2⟩ := ofNat_toNat_cases c
  have e0 : '0'.toNat = 48 := rfl
  have e9 : '9'.toNat = 57 := rfl
  have hc : ((decide ('0' ≤ Char.ofNat c) && decide (Char.ofNat c ≤ '9')) = true) ↔
      (48 ≤ c ∧ c ≤ 57) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le,
      Char.toNat_val]
    rw [e0, e9]
    omega
  by_cases h : 48 ≤ c ∧ c ≤ 57
  · rw [ite_eq_left (hc.2 h), ite_eq_left h, e0]
    omega
  · rw [ite_eq_right (fun h' => h (hc.1 h')), ite_eq_right h]

end CFSG.KS.PK.F42Parse

namespace CFSG.KS.PK.F42Parse

public theorem ofNat_eq_char {c : ℕ} {d : Char} (hd : 0 < d.toNat) (hd' : d.toNat < 128) :
    Char.ofNat c = d ↔ c = d.toNat := by
  rw [← Char.toNat_inj]
  obtain ⟨h1, h2⟩ := ofNat_toNat_cases c
  constructor
  · intro h
    omega
  · intro h
    rw [h, Char.ofNat_toNat]

end CFSG.KS.PK.F42Parse

namespace CFSG.KS.PK.F42Parse

public theorem ne_nl_ofNat (c : ℕ) : (Char.ofNat c != '\n') = (c != 10) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq]
  rw [ofNat_eq_char (d := '\n') (by decide) (by decide)]
  rfl

end CFSG.KS.PK.F42Parse
