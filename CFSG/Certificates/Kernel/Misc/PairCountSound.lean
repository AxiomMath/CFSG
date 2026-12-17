module

public import Certificates.Data.Kernel.Misc.PairCount
public import CFSG.Certificates.Kernel.Spor.RawDefs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import CFSG.Init.Prelude

public section

namespace CFSG.KC.Misc.PairCount

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw

private theorem pair_spec {N w K1 K2 : Nat} (hp : pairK N w K1 K2 = true) :
    ∀ x < N, pg w (mask w) K1 x < pg w (mask w) K2 x := by
  unfold pairK at hp
  induction N with
  | zero => intro x hx; omega
  | succ n ih =>
    have e : CFSG.KC.LQT.P.allN (n + 1)
        (fun x => Nat.blt (pg w (mask w) K1 x) (pg w (mask w) K2 x)) =
        CFSG.KC.Ord.andB (Nat.blt (pg w (mask w) K1 n) (pg w (mask w) K2 n))
          (CFSG.KC.LQT.P.allN n
            (fun x => Nat.blt (pg w (mask w) K1 x) (pg w (mask w) K2 x))) := rfl
    rw [e] at hp
    cases h1 : Nat.blt (pg w (mask w) K1 n) (pg w (mask w) K2 n) <;>
      rw [h1] at hp
    · exact absurd hp Bool.false_ne_true
    · intro x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
      · exact ih hp x hx
      · exact Nat.le_of_ble_eq_true h1

theorem cntAt_sound {N w K1 K2 i : Nat} (hp : pairK N w K1 K2 = true) :
    ((Finset.univ : Finset (Fin N)).filter fun x : Fin N =>
      i = pg w (mask w) K1 (x : ℕ) ∨ i = pg w (mask w) K2 (x : ℕ)).card = cntAt N w K1 K2 i := by
  have hl := pair_spec hp
  clear hp
  rw [← Finset.card_map Fin.valEmbedding]
  have hm : ((Finset.univ : Finset (Fin N)).filter fun x : Fin N =>
      i = pg w (mask w) K1 (x : ℕ) ∨ i = pg w (mask w) K2 (x : ℕ)).map Fin.valEmbedding =
      (Finset.range N).filter fun x =>
        i = pg w (mask w) K1 x ∨ i = pg w (mask w) K2 x := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    · rintro ⟨ha, hx⟩
      exact ⟨⟨a, ha⟩, hx, rfl⟩
  rw [hm]
  clear hm
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    change _ = cntAt n w K1 K2 i +
      Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 1) (Nat.beq (pg w (mask w) K1 n) i) +
      Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 1) (Nat.beq (pg w (mask w) K2 n) i)
    rw [nIf_beq_eq_ite, nIf_beq_eq_ite, ← ih (fun x hx => hl x (Nat.lt_succ_of_lt hx))]
    have := hl n (Nat.lt_succ_self n)
    have hn : n ∉ (Finset.range n).filter fun x =>
        i = pg w (mask w) K1 x ∨ i = pg w (mask w) K2 x := by
      simp
    have hc := Finset.card_insert_of_notMem hn
    split_ifs <;> omega

end CFSG.KC.Misc.PairCount

end

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co2T

public theorem anyLt_true {n : ℕ} {p : ℕ → Bool} (h : CFSG.Sporadic.Schreier.Co3.Native.anyLt n p = true) :
    ∃ i < n, p i = true := by
  unfold CFSG.Sporadic.Schreier.Co3.Native.anyLt at h
  rw [Nat.any_eq_finRange_any, List.any_eq_true] at h
  obtain ⟨⟨i, hi⟩, -, h⟩ := h
  exact ⟨i, hi, h⟩

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co2T
