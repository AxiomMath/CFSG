module

public import Certificates.Data.Kernel.Sp62Pk
import CFSG.Certificates.Kernel.G2Three.Tables

namespace CFSG.KC.BfsK
open CFSG.KD.Sp62 (buildG stepG)

public theorem stepG_facts {st : ℕ → ℕ → ℕ} {X PA PB C POS : ℕ → ℕ} {n k hi : ℕ}
    (h : stepG st X PA PB C POS n k hi = true) (hm : n * k ≤ 64 * hi) :
    C 0 = 1 ∧ C (n * k) = n ∧ ∀ i < n * k, i / k < C i ∧ POS i ≤ C i ∧ POS i < n ∧
      X (POS i) = st (X (i / k)) (i % k) ∧
      (POS i = C i → C (i + 1) = C i + 1 ∧ PA (C i - 1) = i / k ∧ PB (C i - 1) = i % k) ∧
      (POS i ≠ C i → C (i + 1) = C i) := by
  unfold stepG at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨h0, h1, fun i hi => ?_⟩
  have e := CFSG.KC.G2Three.allBelow_g2 h2 hm i hi
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at e
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := e
  refine ⟨a, b, c, d, fun hpc => ?_, fun hpc => ?_⟩
  · have hb : Nat.beq (POS i) (C i) = true := Nat.beq_eq.mpr hpc
    rw [hb, _root_.Bool.cond_true] at e
    simp only [Bool.and_eq_true, Nat.beq_eq] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    rw [Nat.pred_eq_sub_one] at e2 e3
    exact ⟨e1, e2, e3⟩
  · have hb : Nat.beq (POS i) (C i) = false := by
      cases hq : Nat.beq (POS i) (C i)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hq) hpc
    rw [hb, Bool.cond_false] at e
    exact Nat.eq_of_beq_eq_true e

end CFSG.KC.BfsK

namespace CFSG.KC.BfsK
open CFSG.KD.Sp62 (buildG stepG)

public theorem buildG_at {st : ℕ → ℕ → ℕ} {X PA PB : ℕ → ℕ} {n k hi : ℕ}
    (h : buildG st X PA PB n k hi = true) (hm : n - 1 ≤ 64 * hi) :
    ∀ i < n - 1, PA i ≤ i ∧ PB i < k ∧ X (i + 1) = st (X (PA i)) (PB i) := by
  intro i hi'
  have := CFSG.KC.G2Three.allBelow_g2 h hm i hi'
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  exact ⟨h1, h2, h3⟩

end CFSG.KC.BfsK
