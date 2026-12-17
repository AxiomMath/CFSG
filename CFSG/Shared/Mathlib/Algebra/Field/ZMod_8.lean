module

public import Certificates.Data.TwoDepSmallLow
public import Mathlib.Algebra.Field.ZMod

namespace CFSG.StandardType
open Certificates.TwoDepSmallLow

public lemma l05nLY_inv_spec {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : (a : ZMod p) ≠ 0) :
    ((ggTWLInv p a : ℕ) : ZMod p) = ((a : ZMod p))⁻¹ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set b : ZMod p := ((a : ZMod p))⁻¹ with hbdef
  have hb : b * (a : ZMod p) = 1 := by rw [hbdef]; exact inv_mul_cancel₀ ha
  have hbne : b ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hb
    exact one_ne_zero hb.symm
  have hbval : b.val ≠ 0 := by
    intro h0
    apply hbne
    rw [← ZMod.natCast_zmod_val b, h0, Nat.cast_zero]
  have hmod : (b.val * a) % p = 1 := by
    have hcast : (((b.val * a) % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, hb, Nat.cast_one]
    have h' := (ZMod.natCast_eq_natCast_iff' ((b.val * a) % p) 1 p).mp hcast
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hp),
      Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at h'
  have hex : ∃ k ∈ List.range p, (decide (0 < k) && (k * a) % p == 1) = true := by
    refine ⟨b.val, List.mem_range.mpr (ZMod.val_lt b), ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨Nat.pos_of_ne_zero hbval, hmod⟩
  unfold ggTWLInv
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hk']
  simp only [Option.getD_some]
  have hpred : (decide (0 < k') && (k' * a) % p == 1) = true :=
    List.find?_some (p := fun x => decide (0 < x) && (x * a) % p == 1) hk'
  have hk'mod : (k' * a) % p = 1 := by
    have := hpred
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact this.2
  have hk'mul : (a : ZMod p) * (k' : ZMod p) = 1 := by
    rw [mul_comm, ← Nat.cast_mul, ← ZMod.natCast_mod (k' * a) p, hk'mod, Nat.cast_one]
  rw [hbdef]
  exact (ZMod.inv_eq_of_mul_eq_one p (a : ZMod p) (k' : ZMod p) hk'mul).symm

end CFSG.StandardType
