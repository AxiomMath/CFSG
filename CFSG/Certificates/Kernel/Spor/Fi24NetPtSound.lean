module

public import Certificates.Data.Kernel.Spor.Fi24NetPt
public import CFSG.Certificates.Kernel.Spor.Fi24NetSound
import CFSG.Mathlib.Data.Nat.Init
import CFSG.Mathlib.Data.Bool.Basic
import CFSG.Shared.Init.Data.Nat.Bitwise.Lemmas
import CFSG.Shared.Mathlib.Algebra.Group.Nat.Defs_2

public section

namespace CFSG.KS.Fi24NetPt

open CFSG.KC.Loop CFSG.KC.Fi24Net CFSG.KC.Fi24NetPt CFSG.KS.Fi24Net CFSG.KC.Benes

theorem swpK_eq (d m q : Nat) : swpK d m q = swp d m q := by
  unfold swpK swp
  rw [beq_bit, beq_bit]
  cases h1 : m.testBit q
  · cases h2 : Nat.ble d q
    · have h2' : ¬ d ≤ q := fun h => by rw [Nat.ble_eq_true_of_le h] at h2; cases h2
      simp only [Bool.false_eq_true, ite_false, h2', false_and]
    · have h2' : d ≤ q := Nat.le_of_ble_eq_true h2
      cases h3 : m.testBit (q - d)
      · simp only [Bool.false_eq_true, ite_false, and_false]
      · simp only [Bool.false_eq_true, ite_false, h2', and_self, ite_true]
        rfl
  · simp only [ite_true]
    rfl

theorem compF_succ (τ : Nat → Nat → Nat) (a n q : Nat) :
    compF τ a (n + 1) q = τ a (compF τ (a + 1) n q) := rfl

theorem ptF_rec (M : Nat → Nat) (q : Nat) : ∀ n, n ≤ 37 →
    (Nat.rec (motive := fun _ => Nat) q
      (fun j ih => strictN ih (fun y => swpK (ldist (Nat.sub (nat_lit 36) j))
        (M (Nat.sub (nat_lit 36) j)) y)) n : Nat) =
      compF (fun l => swp (ldist l) (M l)) (37 - n) n q
  | 0, _ => rfl
  | n + 1, hn => by
    change strictN _ _ = _
    rw [Ord.strictN_eqO, ptF_rec M q n (by omega), swpK_eq]
    have e : 37 - (n + 1) + 1 = 37 - n := by omega
    have e2 : Nat.sub 36 n = 37 - (n + 1) := by
      change 36 - n = 37 - (n + 1)
      omega
    rw [compF_succ, e, e2]

theorem ptF_eq (M : Nat → Nat) (q : Nat) : ptF M q = pF M q :=
  ptF_rec M q 37 (Nat.le_refl _)

theorem ptR_rec (M : Nat → Nat) (q : Nat) : ∀ n, n ≤ 37 →
    (Nat.rec (motive := fun _ => Nat) q
      (fun j ih => strictN ih (fun y => swpK (ldist j) (M j) y)) n : Nat) =
      compF (fun l => swp (ldist (36 - l)) (M (36 - l))) (37 - n) n q
  | 0, _ => rfl
  | n + 1, hn => by
    change strictN _ _ = _
    rw [Ord.strictN_eqO, ptR_rec M q n (by omega), swpK_eq]
    have e : 37 - (n + 1) + 1 = 37 - n := by omega
    have e2 : 36 - (37 - (n + 1)) = n := by omega
    rw [compF_succ, e, e2]

theorem ptR_eq (M : Nat → Nat) (q : Nat) : ptR M q = pR M q :=
  ptR_rec M q 37 (Nat.le_refl _)

theorem letN_eq (NW : Nat → Nat → Nat) (l x : Nat) : letN NW l x = LN NW l x := by
  unfold letN LN
  rw [KC.SlpM.chk_land, KC.SlpM.chk_shr]
  by_cases h : l % 2 = 0
  · have hb : Nat.beq (l % 2) 0 = true := by rw [h]; rfl
    rw [hb, ite_eq_left h]
    exact ptF_eq _ x
  · have hb : Nat.beq (l % 2) 0 = false := by
      cases e : Nat.beq (l % 2) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) h
    rw [hb, ite_eq_right h]
    exact ptR_eq _ x

theorem testBit_planeL {NW : Nat → Nat → Nat} {l : Nat} (hv : NV (NW (l / 2))) (v q : Nat) :
    (planeL NW l v).testBit q = v.testBit (LN NW l q) := by
  unfold planeL LN
  rw [KC.SlpM.chk_land, KC.SlpM.chk_shr]
  by_cases h : l % 2 = 0
  · have hb : Nat.beq (l % 2) 0 = true := by rw [h]; rfl
    rw [hb, ite_eq_left h]
    exact testBit_netF hv v q
  · have hb : Nat.beq (l % 2) 0 = false := by
      cases e : Nat.beq (l % 2) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) h
    rw [hb, ite_eq_right h]
    exact testBit_netR hv v q

end CFSG.KS.Fi24NetPt

end
