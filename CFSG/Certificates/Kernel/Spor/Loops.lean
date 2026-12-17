module

public import CFSG.Certificates.Kernel.Enum.Defs

public section

namespace CFSG.KS

open CFSG.KC.Enum

theorem bAnd_iff (a b : Bool) : Bool.rec (motive := fun _ => Bool) false b a = true ↔
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp

theorem allBlk_spec {b : Nat} {f : Nat → Bool} : ∀ {len : Nat}, allBlk b f len = true →
    ∀ l < len, f (Nat.add b l) = true
  | 0, _, l, hl => absurd hl (Nat.not_lt_zero l)
  | len + 1, h, l, hl => by
    have h' : Bool.rec (motive := fun _ => Bool) false (allBlk b f len) (f (Nat.add b len)) =
      true := h
    obtain ⟨h1, h2⟩ := (bAnd_iff _ _).1 h'
    rcases Nat.lt_or_ge l len with hll | hll
    · exact allBlk_spec h2 l hll
    · have : l = len := by omega
      subst this
      exact h1

theorem rec_blocks_spec {f : Nat → Bool} : ∀ {q : Nat},
    Nat.rec (motive := fun _ => Bool) true
      (fun h ih => Bool.rec (motive := fun _ => Bool) false ih
        (allBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64))) q = true →
    ∀ h < q, allBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64) = true
  | 0, _, h, hh => absurd hh (Nat.not_lt_zero h)
  | q + 1, hr, h, hh => by
    have hr' : Bool.rec (motive := fun _ => Bool) false
      (Nat.rec (motive := fun _ => Bool) true
        (fun h ih => Bool.rec (motive := fun _ => Bool) false ih
          (allBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64))) q)
      (allBlk (Nat.shiftLeft q (nat_lit 6)) f (nat_lit 64)) = true := hr
    obtain ⟨h1, h2⟩ := (bAnd_iff _ _).1 hr'
    rcases Nat.lt_or_ge h q with hq | hq
    · exact rec_blocks_spec h2 h hq
    · have : h = q := by omega
      subst this
      exact h1

theorem allN_spec {n : Nat} {f : Nat → Bool} (h : allN n f = true) : ∀ i < n, f i = true := by
  intro i hi
  have h' : Bool.rec (motive := fun _ => Bool) false
      (Nat.rec (motive := fun _ => Bool) true
        (fun h ih => Bool.rec (motive := fun _ => Bool) false ih
          (allBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64))) (Nat.shiftRight n (nat_lit 6)))
      (allBlk (Nat.shiftLeft (Nat.shiftRight n (nat_lit 6)) (nat_lit 6)) f
        (Nat.land n (nat_lit 63))) = true := h
  obtain ⟨h1, h2⟩ := (bAnd_iff _ _).1 h'
  have e6 : ∀ x : Nat, Nat.shiftLeft x (nat_lit 6) = x * 64 := fun x => by
    change x <<< 6 = x * 64
    rw [Nat.shiftLeft_eq]
  have e64 : Nat.shiftRight n (nat_lit 6) = n / 64 := by
    change n >>> 6 = n / 64
    rw [Nat.shiftRight_eq_div_pow]
  have er : Nat.land n (nat_lit 63) = n % 64 := by
    change n &&& (2 ^ 6 - 1) = n % 2 ^ 6
    exact Nat.and_two_pow_sub_one_eq_mod n 6
  have hi' : i = Nat.add (i / 64 * 64) (i % 64) := by
    simp only [Nat.add_eq]
    omega
  rcases Nat.lt_or_ge (i / 64) (n / 64) with hq | hq
  · have hb := rec_blocks_spec h2 (i / 64) (by rw [e64]; exact hq)
    rw [e6] at hb
    rw [hi']
    exact allBlk_spec hb (i % 64) (Nat.mod_lt i (by omega))
  · have hq' : i / 64 = n / 64 := by
      have : i / 64 ≤ n / 64 := Nat.div_le_div_right (Nat.le_of_lt hi)
      omega
    rw [e64, er, e6] at h1
    rw [hi', hq']
    exact allBlk_spec h1 (i % 64) (by omega)

end CFSG.KS

end

namespace CFSG.KS.Co1Row26683
open CFSG.KC.Enum

public theorem allBlk0 {f : Nat → Bool} {len : Nat} (h : allBlk 0 f len = true) :
    ∀ l < len, f l = true := fun l hl => by
  have := allBlk_spec h l hl
  rwa [Nat.add_eq, Nat.zero_add] at this

end CFSG.KS.Co1Row26683

namespace CertificateChecks.KernelSpor.Q3AG
open CFSG.KC.Enum
open CFSG.KS

public theorem allN_get {n : Nat} {f : Nat → Bool} (h : allN n f = true) {i : Nat} (hi : i < n) :
    f i = true := CFSG.KS.allN_spec h i hi

end CertificateChecks.KernelSpor.Q3AG

namespace CFSG.KS.ON
open CFSG.KC.Enum
open CFSG.KS

public theorem slice_pt {F : Nat → Bool} {SL NS : Nat}
    (h : ∀ s < NS, allBlk (Nat.mul s SL) F SL = true) : ∀ i < NS * SL, F i = true := by
  intro i hi
  have hSL : 0 < SL := by
    rcases Nat.eq_zero_or_pos SL with e | e
    · rw [e, Nat.mul_zero] at hi
      exact absurd hi (Nat.not_lt_zero _)
    · exact e
  have hs : i / SL < NS := by
    rw [Nat.div_lt_iff_lt_mul hSL]
    exact hi
  have := allBlk_spec (h (i / SL) hs) (i % SL) (Nat.mod_lt i hSL)
  have e : Nat.add (Nat.mul (i / SL) SL) (i % SL) = i := by
    change i / SL * SL + i % SL = i
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i SL
  rw [e] at this
  exact this

end CFSG.KS.ON

namespace CertificateChecks.KernelSporSch.J4InvP
open CFSG.KC.Enum
open CFSG.KS
set_option maxRecDepth 400000

public theorem _root_.CFSG.KC.D4K.forall_of_slices {k S : Nat} {f : Nat → Bool} (hk : 0 < k)
    (h : ∀ s < S, allBlk (Nat.mul k s) f k = true) : ∀ j < k * S, f j = true := by
  intro j hj
  have hs : j / k < S := (Nat.div_lt_iff_lt_mul hk).2 (by rwa [Nat.mul_comm])
  have := allBlk_spec (h _ hs) (j % k) (Nat.mod_lt j hk)
  rwa [show Nat.add (Nat.mul k (j / k)) (j % k) = j from Nat.div_add_mod j k] at this

end CertificateChecks.KernelSporSch.J4InvP

namespace CertificateChecks.KernelSporSch.PHSCount
open CFSG.KC.Enum
open CFSG.KS
set_option maxRecDepth 400000

public theorem blk_spec {R B N : Nat} {f : Nat → Bool} {h : Nat → Nat → Bool}
    (hh : ∀ g r, h g r = allBlk (Nat.mul (Nat.add (Nat.mul g R) r) B) f B)
    (hall : ∀ g < N, ∀ r < R, h g r = true) (hR : 0 < R) (hB : 0 < B) {i : Nat}
    (hi : i < N * R * B) : f i = true := by
  have hg : i / (R * B) < N := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hR hB)]
    rw [Nat.mul_assoc] at hi
    exact hi
  have h0 := hall (i / (R * B)) hg (i / B % R) (Nat.mod_lt _ hR)
  rw [hh] at h0
  have h1 := allBlk_spec h0 (i % B) (Nat.mod_lt _ hB)
  have e : Nat.add (Nat.mul (Nat.add (Nat.mul (i / (R * B)) R) (i / B % R)) B) (i % B) = i := by
    change (i / (R * B) * R + i / B % R) * B + i % B = i
    have h2 : i / (R * B) * R + i / B % R = i / B := by
      rw [Nat.mul_comm R B, ← Nat.div_div_eq_div_mul]
      exact Nat.div_add_mod' (i / B) R
    rw [h2]
    exact Nat.div_add_mod' i B
  rwa [e] at h1

end CertificateChecks.KernelSporSch.PHSCount
