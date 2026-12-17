module

public import CFSG.Sporadic.J4
public import CFSG.Quasithin.Vol2.Ch11SecA11Cases1
import CFSG.Mathlib.Data.Nat.Prime.Defs
import CFSG.Shared.Quasithin.Background.A3StructureDefs_6

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Quasithin.Vol2.Ch11.SecA CFSG.Blueprint

variable {X : Type} [Group X]

theorem false_of_dvd_gl6
    (h : Nat.card X ∣ 20158709760)
    (hX : IsPSL 2 5 2 X ∨
      (∃ p : ℕ, p.Prime ∧ p ^ 2 % 5 = 1 ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧ IsPSL 2 p 1 X) ∨
      IsSporadic .J1 X ∨ IsSporadic .J4 X) : False := by
  have hsp : ∀ {s : TauCeti.SporadicName} {N : ℕ}, Nat.card (NativeSporadic.Carrier s) = N →
      IsSporadic s X → Nat.card X = N := fun hN ⟨e⟩ => (Nat.card_congr e.toEquiv).trans hN
  rcases hX with hX | ⟨p, hp, hp5, hp8, hX⟩ | hX | hX
  · rw [Ch4.L4314Row.card_of_isPSL (by norm_num) hX] at h
    exact absurd h (by decide)
  · have h2 := two_mul_card_of_isPSL_two hp (by omega) hX
    have hpX : p ∣ Nat.card X := by
      have : p ∣ 2 * Nat.card X := h2 ▸ dvd_mul_right p _
      exact ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left this
    rcases prime_dvd_card_GL_six hp (hpX.trans h) with rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · rw [hsp (s := .J1) (N := 175560) CFSG.Sporadic.J1.card_J1 hX] at h
    exact absurd h (by decide)
  · rw [hsp (s := .J4) (N := 86775571046077562880) CFSG.Sporadic.J4.card_J4 hX] at h
    exact absurd h (by decide)

theorem false_of_hat7_dvd_gl4 (h : Nat.card X ∣ 20160)
    (hX : IsHat X (alternatingGroup (Fin 7))) : False := by
  rw [Ch1Four.card_of_isHat' hX] at h
  have : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  rw [this] at h
  exact absurd h (by decide)

end CFSG.Quasithin.H13
