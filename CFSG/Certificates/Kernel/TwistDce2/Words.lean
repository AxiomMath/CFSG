module

public import Certificates.Data.Kernel.TwistDce2.Defs
public import CFSG.Certificates.Kernel.TwistDce.Words
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Shared.Certificates.Kernel.TwistDce.Words

public section

namespace CFSG.Certificates.TwDce2.Words

open CFSG.KC.TwDce hiding evP isOne pathW wsK wsFail wsJ wsMk wsBad dKind dN1 dN2 isFact walkRun
  walkOK recOK nodesOK foldStep foldRange andB
open CFSG.KC (andB)
open CFSG.KC.TwDce2 CFSG.KC.YModel
open CFSG.Certificates.TwDce.Words hiding evP_eq isOne_spec wsMk_spec wsFail_lt dN1_lt dN2_lt
  andB_iff

theorem ivL_lt (INVM c : ℕ) : ivL INVM c < 16 := by
  unfold ivL
  show fld INVM (4 * c) 15 < 16
  rw [TwDce.Words.fld15]; exact Nat.mod_lt _ (by norm_num)

private noncomputable def invLoop (INVM w n m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i acc => Nat.lor acc (Nat.shiftLeft (ivL INVM (wAt w i))
      (Nat.mul 4 (Nat.sub (Nat.sub n 1) i)))) m

private theorem invLoop_succ (INVM w n m : ℕ) :
    invLoop INVM w n (m + 1) = invLoop INVM w n m ||| ivL INVM (wAt w m) * 16 ^ (n - 1 - m) := by
  show invLoop INVM w n m ||| (ivL INVM (wAt w m) <<< (4 * (n - 1 - m))) = _
  rw [Nat.shiftLeft_eq, stL_two_pow_four_mul]

private theorem invLoop_prop (INVM w n : ℕ) : ∀ m, m ≤ n → invLoop INVM w n m < 16 ^ n ∧
    ∀ j, invLoop INVM w n m / 16 ^ j % 16 =
      if j < n ∧ n - 1 - j < m then ivL INVM (wAt w (n - 1 - j)) else 0 := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨?_, fun j => ?_⟩
    · show 0 < 16 ^ n
      positivity
    · show 0 / 16 ^ j % 16 = _
      simp
  | succ m ih =>
    intro hm
    obtain ⟨hb, hf⟩ := ih (by omega)
    rw [invLoop_succ]
    refine ⟨TwDce.Words.or_lt16 hb (TwDce.Words.term_lt (ivL_lt INVM _) (by omega)), fun j => ?_⟩
    rw [TwDce.Words.fld_or', hf j, TwDce.Words.term_field (ivL_lt INVM _)]
    by_cases h1 : n - 1 - m = j
    · subst h1
      have h2 : ¬ (n - 1 - (n - 1 - m) < m) := by omega
      have e : n - 1 - (n - 1 - m) = m := by omega
      rw [ite_eq_left rfl, ite_eq_right (fun h => h2 h.2), ite_eq_left ⟨by omega, by omega⟩, e, Nat.zero_or]
    · have h3 : (j < n ∧ n - 1 - j < m + 1) ↔ (j < n ∧ n - 1 - j < m) := by omega
      rw [ite_eq_right h1, Nat.or_zero]
      simp only [h3]

theorem wInv_spec (INVM w : ℕ) : wLen (wInv INVM w) = wLen w ∧ wOK (wInv INVM w) = true ∧
    lst (wInv INVM w) = (lst w).reverse.map (ivL INVM) := by
  have hn := wLen_lt w
  have hwr : wInv INVM w = wMk (wLen w) (invLoop INVM w (wLen w) (wLen w)) := by
    unfold wInv
    rw [sN_eq]
    rfl
  obtain ⟨hb, hf⟩ := invLoop_prop INVM w (wLen w) (wLen w) le_rfl
  refine ⟨by rw [hwr]; exact TwDce.Words.wLen_wMk hn,
    by rw [hwr, TwDce.Words.wOK_iff, TwDce.Words.wStr_wMk hn, TwDce.Words.wLen_wMk hn]; exact hb, ?_⟩
  rw [hwr, TwDce.Words.lst_wMk hn]
  apply List.ext_getElem
  · simp [length_lst]
  · intro i hi1 hi2
    have hi : i < wLen w := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, lst, List.length_map,
      List.length_range]
    rw [hf i, ite_eq_left ⟨hi, by omega⟩]

private theorem below_loop (m w n : ℕ) :
    (Nat.rec (motive := fun _ => Bool) true
      (fun i acc => andB acc (Nat.blt (wAt w i) m)) n) = true ↔ ∀ i < n, wAt w i < m := by
  induction n with
  | zero => exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ n ih =>
    change andB _ (Nat.blt (wAt w n) m) = true ↔ _
    rw [KC.KDenseP.rpAnd, ih, Nat.blt_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h1 i hi
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem wBelow_spec {m w : ℕ} (h : wBelow m w = true) : wOK w = true ∧ ∀ c ∈ lst w, c < m := by
  unfold wBelow at h
  rw [KC.KDenseP.rpAnd] at h
  refine ⟨h.1, ?_⟩
  have := (below_loop m w (wLen w)).1 h.2
  intro c hc
  simp only [lst, List.mem_map, List.mem_range] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  exact this i hi

private theorem isOne_loop (F : ℕ → ℕ) (BS w : ℕ) : ∀ n,
    (Nat.rec (motive := fun _ => Bool) true
      (fun i acc => andB acc (sB (fld BS (Nat.mul 16 i) 65535) (fun b =>
        Nat.beq (evP F w b) b))) n) = true →
    ∀ i < n, evP F w (fld BS (16 * i) 65535) = fld BS (16 * i) 65535 := by
  intro n
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro h i hi
    change andB _ (sB (fld BS (Nat.mul 16 n) 65535) (fun b => Nat.beq (evP F w b) b)) = true at h
    rw [KC.KDenseP.rpAnd, sB_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.1 i hi
    · exact Nat.eq_of_beq_eq_true h.2

theorem isOne_spec {F : ℕ → ℕ} {BS NB w : ℕ} (h : isOne F BS NB w = true) :
    ∀ i < NB, (lst w).foldl (fun p c => fieldAt 11 (F c) p) (fld BS (16 * i) 65535) =
      fld BS (16 * i) 65535 := by
  unfold isOne at h
  rw [sB_eq] at h
  intro i hi
  rw [← Rels.evP_eq]
  exact isOne_loop F BS w NB h i hi

private theorem wsMk_eq {k f J : ℕ} (hk : k < 4096) (hf : f < 2) :
    wsMk k f J = k + f * 4096 + J * 65536 := by
  unfold wsMk
  show (k ||| (f <<< 12)) ||| (J <<< 16) = _
  have h1 : k ||| (f <<< 12) = f <<< 12 + k := by
    rw [Nat.or_comm]; exact (Nat.shiftLeft_add_eq_or_of_lt (by simpa using hk) f).symm
  have h2 : f <<< 12 + k < 2 ^ 16 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [h1, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h2 J, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  norm_num
  ring

theorem wsMk_spec {k f : ℕ} (hk : k < 4096) (hf : f < 2) (J : ℕ) :
    wsK (wsMk k f J) = k ∧ wsFail (wsMk k f J) = f ∧ wsJ (wsMk k f J) = J := by
  rw [wsMk_eq hk hf]
  refine ⟨?_, ?_, ?_⟩
  · unfold wsK
    show _ &&& (2 ^ 12 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  · unfold wsFail fld
    show ((_ : ℕ) >>> 12) &&& (2 ^ 1 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    omega
  · unfold wsJ
    show (_ : ℕ) >>> 16 = _
    rw [Nat.shiftRight_eq_div_pow]
    omega

theorem wsFail_lt (s : ℕ) : wsFail s < 2 := fld_lt_succ s 12 1

theorem dN1_lt (d : ℕ) : dN1 d < 4096 := fld_lt_succ d 4 4095

theorem dN2_lt (d : ℕ) : dN2 d < 4096 := fld_lt_succ d 16 4095

theorem land4095_lt (J : ℕ) : Nat.land J 4095 < 4096 :=
  Nat.lt_succ_of_le (Nat.and_le_right (n := J) (m := 4095))

theorem wsBad_fail (a : ℕ) : wsFail (wsBad a).1 = 1 :=
  (wsMk_spec (by norm_num) (by norm_num) 0).2.1

end CFSG.Certificates.TwDce2.Words

end
