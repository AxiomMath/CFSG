module

public import CFSG.Certificates.Kernel.Misc.KGrpSound
public import CFSG.Certificates.Kernel.Misc.PermClosProof
import CFSG.Certificates.Kernel.LocalQTPermSound

public section

namespace CFSG.KC.Misc.KG

open Equiv CFSG.KC.Ord CFSG.KC.LQT CFSG.KC.LQT.P CFSG.KC.Misc.Clos CFSG.GH74.KGroups

variable {n : ℕ}

variable {H : Subgroup (Perm (Fin n))} {N : ℕ} {E : ℕ → ℕ}

theorem exact_mem_proved (hn : n ≤ 32) (hE : ExactList pcode H N E) {k : ℕ} (hk : k < N)
    {g : Perm (Fin n)} (h : pcode g = E k) : g ∈ H := by
  obtain ⟨g', hg', he⟩ := hE.1 k hk
  rwa [← (CFSG.KC.Misc.KG.pcode_inj hn).1 (he.trans h.symm)]

theorem cnt_ord_proved (hn : n ≤ 32) (hE : ExactList pcode H N E) {m : ℕ} (hm : 0 < m) :
    cntN N (fun k => ordK n (E k) m) = Nat.card {g // g ∈ H ∧ orderOf g = m} :=
  CFSG.KC.Misc.KG.exact_cnt hn hE (fun c => ordK n c m) _ fun g _ => CFSG.KC.Misc.KG.ordK_iff hn g hm

theorem cnt_cent_proved (hn : n ≤ 32) (hE : ExactList pcode H N E) {r : Perm (Fin n)} {R : ℕ}
    (hr : pcode r = R) : cntN N (fun k => P.comm n (E k) R) = centCard H r := by
  rw [← hr]
  exact CFSG.KC.Misc.KG.exact_cnt hn hE (fun c => P.comm n c (pcode r)) _ fun g _ =>
    CFSG.KC.Misc.KG.comm_iff hn g r

theorem fib_card_proved (hn : n ≤ 32) (hE : ExactList pcode H N E) {a : Perm (Fin n)}
    {A ob : ℕ} (ha : pcode a = A) (hob : 0 < ob) {ws : List (List Bool × ℕ)}
    (hws : ∀ wk ∈ ws, 0 < wk.2) :
    cntN N (fibAt n E A ob ws) = Nat.card {y // y ∈ H ∧ orderOf y = ob ∧ PairInv ws a y} := by
  have e : fibAt n E A ob ws = fun k => andB (ordK n (E k) ob) (pairK n A (E k) ws) := by
    funext k
    rw [fibAt, E6Std.letB_eq']
  rw [e, ← ha]
  refine CFSG.KC.Misc.KG.exact_cnt hn hE (fun c => andB (ordK n c ob) (pairK n (pcode a) c ws)) _
    fun g _ => ?_
  rw [P.andB_iff, CFSG.KC.Misc.KG.ordK_iff hn g hob, CFSG.KC.Misc.KG.pairK_iff hn a g ws hws]

theorem cent_sound_proved (hn : n ≤ 32) (hE : ExactList pcode H N E) {a b : Perm (Fin n)}
    {A B : ℕ} (ha : pcode a = A) (hb : pcode b = B) (h : ∀ k < N, centAt n E A B k = true) :
    ∀ σ ∈ H, σ * a = a * σ → σ * b = b * σ → σ = 1 := by
  intro σ hσ h1 h2
  have := exact_forall hE (fun s => impB (andB (P.comm n s A) (P.comm n s B)) (isOne n s))
    (fun k hk => by have := h k hk; rwa [centAt, E6Std.letB_eq'] at this) σ hσ
  rw [P.impB_iff, P.andB_iff, ← ha, ← hb, CFSG.KC.Misc.KG.comm_iff hn, CFSG.KC.Misc.KG.comm_iff hn,
    CFSG.KC.Misc.KG.isOne_iff hn] at this
  exact this ⟨h1, h2⟩

theorem e9_sound_proved (hn : n ≤ 32) (hE : ExactList pcode H N E) {r : Perm (Fin n)} {R : ℕ}
    (hr : pcode r = R) {CL : List ℕ} (hc : ∀ k < N, inC3At n E R CL k = true)
    (h : e9K n CL = true) : E9At H r := by
  intro X hX hX1 Y hY hX3 hY3 hXY hXr hYr
  have h1 := (P.allL_iff _ _).1 h _ (CFSG.KC.Misc.KG.mem_CL3 hn hE hr hc X hX hXr hX3)
  have h2 := (P.allL_iff _ _).1 h1 _ (CFSG.KC.Misc.KG.mem_CL3 hn hE hr hc Y hY hYr hY3)
  rw [P.impB_iff, P.andB_iff, P.andB_iff, P.andB_iff, P.notB_iff, CFSG.KC.Misc.KG.isOne_iff hn,
    CFSG.KC.Misc.KG.cubeOne_iff hn, CFSG.KC.Misc.KG.cubeOne_iff hn, CFSG.KC.Misc.KG.comm_iff hn, KS.SlpPc.slw_or, KS.SlpPc.slw_or,
    CFSG.KC.Misc.KG.isOne_iff hn, CFSG.KC.Misc.KG.beq_iff hn, CFSG.KC.Misc.KG.pcode_pow hn, CFSG.KC.Misc.KG.beq_iff hn] at h2
  exact h2 ⟨hX1, hX3, hY3, hXY⟩

theorem e27_sound_proved (hn : n ≤ 32) (hE : ExactList pcode H N E) {X : Perm (Fin n)}
    {XK : ℕ} (hX : pcode X = XK) {CL : List ℕ} (hc : ∀ k < N, inC3At n E XK CL k = true)
    (h : e27K n XK CL = true) : E27At H X := by
  intro Y hY Z hZ hY3 hZ3 hXY hXZ hYZ
  have h1 := (P.allL_iff _ _).1 h _ (CFSG.KC.Misc.KG.mem_CL3 hn hE hX hc Y hY hXY.symm hY3)
  have h2 := (P.allL_iff _ _).1 h1 _ (CFSG.KC.Misc.KG.mem_CL3 hn hE hX hc Z hZ hXZ.symm hZ3)
  rw [P.impB_iff, CFSG.KC.Misc.KG.comm_iff hn, KS.SlpPc.slw_or, ← hX, CFSG.KC.Misc.KG.pow2K_eq hn, CFSG.KC.Misc.KG.pow3K_eq hn,
    CFSG.KC.Misc.KG.memL_map_iff hn, CFSG.KC.Misc.KG.memL_map_iff hn] at h2
  exact h2 hYZ

theorem cent3_sound_proved (hn : n ≤ 32) (hE : ExactList pcode H N E) {x : Perm (Fin n)}
    {XK : ℕ} (hx : pcode x = XK) {CL : List ℕ} (hc : ∀ k < N, inCAt n E XK CL k = true)
    (h : cent3K n XK CL = true) : Cent3At H x := by
  intro y hy hy3 hxy hyn k hk hkx hky
  have h1 := (P.allL_iff _ _).1 h _ (CFSG.KC.Misc.KG.mem_CL hn hE hx hc y hy hxy.symm)
  rw [P.impB_iff, P.andB_iff, P.notB_iff, CFSG.KC.Misc.KG.cubeOne_iff hn, ← hx, CFSG.KC.Misc.KG.pow2K_eq hn,
    CFSG.KC.Misc.KG.memL_map_iff hn] at h1
  have h2 := (P.allL_iff _ _).1 (h1 ⟨hy3, hyn⟩) _ (CFSG.KC.Misc.KG.mem_CL hn hE hx hc k hk hkx)
  rw [P.impB_iff, CFSG.KC.Misc.KG.comm_iff hn, CFSG.KC.Misc.KG.pow3K_eq hn, CFSG.KC.Misc.KG.memL_map_iff hn] at h2
  exact h2 hky

end CFSG.KC.Misc.KG

end
