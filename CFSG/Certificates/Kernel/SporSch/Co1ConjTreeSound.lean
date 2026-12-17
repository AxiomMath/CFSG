module

public import CFSG.Certificates.Kernel.SporSch.Co1BfsSound
public import CFSG.Sporadic.Co1I301.Inputs
import CFSG.Init.Data.Array.Basic
import CFSG.Init.Data.List.Control
import CFSG.Init.GetElem
import CFSG.Init.Prelude
import CFSG.Shared.Certificates.Data.Kernel.SporSch.Co1Bfs
import CFSG.Shared.Init.Data.Array.Lemmas_2

public section

namespace CFSG.KS.SporSch.M24

open CFSG.KS.Raw CFSG.Sporadic.Co1.TwoBNative CFSG.Sporadic.Co1.InvNative
  CFSG.Sporadic.SmallF2.Native CFSG.KC.Enum CFSG.KS CFSG.Sporadic.Co1Block.Native

section Gen

variable {α σ : Type} [Inhabited α]

private def ctrIStep (stp : α → Nat → α) (mem : σ → α → Bool) (ins : σ → α → σ) (h : Nat) (x : α)
    (s : Array α × σ × Array Nat × Array Nat) (l : Nat) : Array α × σ × Array Nat × Array Nat :=
  if (!mem s.2.1 (stp x l)) = true then
    (s.1.push (stp x l), ins s.2.1 (stp x l), s.2.2.1.push h, s.2.2.2.push l)
  else s

private def ctrHead (stp : α → Nat → α) (mem : σ → α → Bool) (ins : σ → α → σ) (ng : Nat)
    (s : Array α × σ × Array Nat × Array Nat) (i : Nat) : Array α × σ × Array Nat × Array Nat :=
  if hi : i < s.1.size then (List.range' 0 ng).foldl (ctrIStep stp mem ins i s.1[i]) s else s

private theorem ctr_range_forIn {β : Type} (g : β → Nat → β) (f : Nat → β → Id (ForInStep β))
    (hf : ∀ a b, f a b = ForInStep.yield (g b a)) (n : Nat) (init : β) :
    forIn (m := Id) [:n] init f = (List.range' 0 n).foldl g init := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  exact forIn_yield g f hf _ init

end Gen

private theorem ctr_conjTree_eq (G Gi : Array CFSG.Sporadic.Co1Schreier.Native.Rows)
    (root : CFSG.Sporadic.Co1Schreier.Native.Rows) (cap : Nat) :
    CFSG.Sporadic.Co1I301.Native.conjTree G Gi root cap =
      (fun s : Array CFSG.Sporadic.Co1Schreier.Native.Rows × Std.HashSet (Array Nat) × Array Nat ×
          Array Nat => (s.2.2.1, s.2.2.2))
        ((List.range' 0 cap).foldl
          (ctrHead (fun x l => CFSG.Sporadic.Co1Schreier.Native.mul
            (CFSG.Sporadic.Co1Schreier.Native.mul G[l]! x) Gi[l]!) (fun t y => t.contains y)
            (fun t y => t.insert y) G.size)
          (#[root], (∅ : Std.HashSet (Array Nat)).insert root, #[0], #[0])) := by
  unfold CFSG.Sporadic.Co1I301.Native.conjTree
  dsimp only [Id.run]
  rw [ctr_range_forIn (ctrHead (fun x l => CFSG.Sporadic.Co1Schreier.Native.mul
    (CFSG.Sporadic.Co1Schreier.Native.mul G[l]! x) Gi[l]!) (fun t y => t.contains y)
    (fun t y => t.insert y) G.size)]
  · rfl
  · intro i s
    unfold ctrHead
    by_cases hi : i < s.1.size
    · rw [dite_eq_left hi, dite_eq_left hi, ctr_range_forIn (ctrIStep (fun x l =>
        CFSG.Sporadic.Co1Schreier.Native.mul (CFSG.Sporadic.Co1Schreier.Native.mul G[l]! x) Gi[l]!)
        (fun t y => t.contains y) (fun t y => t.insert y) i s.1[i])]
      · rfl
      · intro l t
        unfold ctrIStep
        dsimp only
        split <;> rfl
    · rw [dite_eq_right hi, dite_eq_right hi]
      rfl

section Kernel

variable {F : Nat → Nat → Nat} {P PAR LAB W : Nat → Nat} {ng : Nat}

end Kernel

section Replay

variable {α σ : Type} [Inhabited α]

private structure CtrMatch (enc : Nat → α) (P PAR LAB : Nat → Nat) (SeenOK : σ → Nat → Prop)
    (c : Nat) (s : Array α × σ × Array Nat × Array Nat) : Prop where
  size : s.1.size = c
  pts : ∀ i < c, s.1[i]! = enc (P i)
  seen : SeenOK s.2.1 c
  psize : s.2.2.1.size = c
  par : ∀ i < c, s.2.2.1[i]! = PAR i
  lsize : s.2.2.2.size = c
  lab : ∀ i < c, s.2.2.2[i]! = LAB i

variable {stp : α → Nat → α} {mem : σ → α → Bool} {ins : σ → α → σ} {enc : Nat → α}
  {SeenOK : σ → Nat → Prop} {F : Nat → Nat → Nat} {P PAR LAB W : Nat → Nat} {ng N : Nat}

private theorem ctr_push_match {c : Nat} {s : Array α × σ × Array Nat × Array Nat}
    (hs : CtrMatch enc P PAR LAB SeenOK c s) {h l : Nat} (hh : PAR c = h) (hl : LAB c = l)
    (hσ : SeenOK (ins s.2.1 (enc (P c))) (c + 1)) :
    CtrMatch enc P PAR LAB SeenOK (c + 1)
      (s.1.push (enc (P c)), ins s.2.1 (enc (P c)), s.2.2.1.push h, s.2.2.2.push l) := by
  obtain ⟨hsz, hpts, -, hpsz, hpar, hlsz, hlab⟩ := hs
  refine ⟨by simp [hsz], fun i hi => ?_, hσ, by simp [hpsz], fun i hi => ?_, by simp [hlsz],
    fun i hi => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [get!_push_lt _ _ (by omega)]; exact hpts i hi
    · rw [← hsz, get!_push_eq, hsz]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [get!_push_lt _ _ (by omega)]; exact hpar i hi
    · rw [← hpsz, get!_push_eq, hpsz, hh]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [get!_push_lt _ _ (by omega)]; exact hlab i hi
    · rw [← hlsz, get!_push_eq, hlsz, hl]

private theorem ctr_row (hstp : ∀ x l, l < ng → stp (enc x) l = enc (F x l))
    (hmem : ∀ t c w, SeenOK t c → c ≤ N → w < N → mem t (enc (P w)) = decide (w < c))
    (hins : ∀ t c, SeenOK t c → c < N → SeenOK (ins t (enc (P c))) (c + 1)) {h : Nat} :
    ∀ k l c (s : Array α × σ × Array Nat × Array Nat), l + k ≤ ng → h < c →
      CtrMatch enc P PAR LAB SeenOK c s →
      bfsRowK F P PAR LAB W ng h k l c ≠ 0 → bfsRowK F P PAR LAB W ng h k l c ≤ N →
      CtrMatch enc P PAR LAB SeenOK (bfsRowK F P PAR LAB W ng h k l c)
          ((List.range' l k).foldl (ctrIStep stp mem ins h (enc (P h))) s) := by
  intro k
  induction k with
  | zero =>
    intro l c s _ _ hs _ _
    exact hs
  | succ k ih =>
    intro l c s hlk hhc hs hne hle
    have hmono := co1Bfs_bfsRowK_mono (F := F) (P := P) (PAR := PAR) (LAB := LAB) (W := W)
      (ng := ng) h (k + 1) l c hne
    rw [List.range'_succ, List.foldl_cons]
    rw [bfsRowK_succ_eq] at hne hle hmono ⊢
    unfold ctrIStep
    rw [hstp _ _ (by omega)]
    by_cases hw : W (h * ng + l) < c
    · rw [ite_eq_left hw] at hne hle hmono ⊢
      by_cases hp : P (W (h * ng + l)) = F (P h) l
      · rw [ite_eq_left hp] at hne hle hmono ⊢
        have hcN : c ≤ N := Nat.le_trans hmono hle
        rw [← hp, hmem _ _ _ hs.seen hcN (by omega), decide_eq_true hw]
        exact ih (l + 1) c s (by omega) hhc hs hne hle
      · rw [ite_eq_right hp] at hne
        exact absurd rfl hne
    · rw [ite_eq_right hw] at hne hle hmono ⊢
      by_cases hn : W (h * ng + l) = c ∧ P c = F (P h) l ∧ PAR c = h ∧ LAB c = l
      · rw [ite_eq_left hn] at hne hle hmono ⊢
        obtain ⟨hwc, hpc, hpar, hlab⟩ := hn
        have hcN : c < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self c)
          (Nat.le_trans (co1Bfs_bfsRowK_mono h k (l + 1) (c + 1) hne) hle)
        rw [← hpc, hmem _ _ _ hs.seen (by omega) hcN, decide_eq_false (Nat.lt_irrefl c)]
        simp only [Bool.not_false, ↓reduceIte]
        exact ih (l + 1) (c + 1) _ (by omega) (by omega)
          (ctr_push_match hs hpar hlab (hins _ _ hs.seen hcN)) hne hle
      · rw [ite_eq_right hn] at hne
        exact absurd rfl hne

private theorem ctr_run (hstp : ∀ x l, l < ng → stp (enc x) l = enc (F x l))
    (hmem : ∀ t c w, SeenOK t c → c ≤ N → w < N → mem t (enc (P w)) = decide (w < c))
    (hins : ∀ t c, SeenOK t c → c < N → SeenOK (ins t (enc (P c))) (c + 1)) (hN : 0 < N) :
    ∀ fuel h c (s : Array α × σ × Array Nat × Array Nat), h ≤ c →
      CtrMatch enc P PAR LAB SeenOK c s →
      bfsRunK F P PAR LAB W ng (N + 1) fuel h c = N →
      CtrMatch enc P PAR LAB SeenOK N
        ((List.range' h (N - h)).foldl (ctrHead stp mem ins ng) s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro h c s _ _ hr
    rw [co1Bfs_bfsRunK_zero] at hr
    omega
  | succ fuel ih =>
    intro h c s hhc hs hr
    rw [co1Bfs_bfsRunK_succ] at hr
    by_cases hc : h < c ∧ c < N + 1
    · rw [ite_eq_left hc] at hr
      by_cases h0 : bfsRowK F P PAR LAB W ng h ng 0 c = 0
      · rw [ite_eq_left h0] at hr; omega
      · rw [ite_eq_right h0] at hr
        have hle : bfsRowK F P PAR LAB W ng h ng 0 c ≤ N :=
          hr ▸ co1Bfs_bfsRunK_mono (N + 1) fuel (h + 1) _ (by omega)
        have hs' := ctr_row (stp := stp) (mem := mem) (ins := ins) (W := W) hstp hmem hins ng 0 c s
          (by omega) hc.1 hs h0 hle
        have hcr := co1Bfs_bfsRowK_mono (F := F) (P := P) (PAR := PAR) (LAB := LAB) (W := W)
          (ng := ng) h ng 0 c h0
        have e : N - h = (N - (h + 1)) + 1 := by omega
        have hlt : h < s.1.size := by rw [hs.size]; exact hc.1
        have hx : ctrHead stp mem ins ng s h =
            (List.range' 0 ng).foldl (ctrIStep stp mem ins h (enc (P h))) s := by
          unfold ctrHead
          rw [dite_eq_left hlt, ← getElem!_pos s.1 h hlt, hs.pts h hc.1]
        rw [e, List.range'_succ, List.foldl_cons, hx]
        exact ih (h + 1) _ _ (by omega) hs' hr
    · rw [ite_eq_right hc] at hr
      have hhN : h = N := by
        rcases Nat.lt_or_ge h c with h1 | h1
        · exact absurd ⟨h1, by omega⟩ hc
        · omega
      rw [hhN, Nat.sub_self, List.range'_zero, List.foldl_nil, ← hr]
      exact hs

end Replay

private def CtrSeenSet (P : Nat → Nat) (t : Std.HashSet (Array Nat)) (c : Nat) : Prop :=
  ∀ y, t.contains y = true ↔ ∃ i < c, unpack 24 24 (P i) = y

private theorem ctr_seenSet_mem {P : Nat → Nat} {N : Nat} (hP : ∀ i < N, P i < 2 ^ 576)
    (hinj : ∀ a < N, ∀ b < N, P a = P b → a = b) (t : Std.HashSet (Array Nat)) (c w : Nat)
    (ht : CtrSeenSet P t c) (hc : c ≤ N) (hw : w < N) :
    t.contains (unpack 24 24 (P w)) = decide (w < c) := by
  apply Bool.eq_iff_iff.2
  rw [ht, decide_eq_true_iff]
  constructor
  · rintro ⟨i, hi, e⟩
    have := hinj i (by omega) w hw (co1Bfs_unpack_inj (hP i (by omega)) (hP w hw) e)
    omega
  · intro hwc
    exact ⟨w, hwc, rfl⟩

private theorem ctr_seenSet_ins {P : Nat → Nat} (t : Std.HashSet (Array Nat)) (c : Nat)
    (ht : CtrSeenSet P t c) : CtrSeenSet P (t.insert (unpack 24 24 (P c))) (c + 1) := by
  intro y
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, ht]
  constructor
  · rintro (e | ⟨i, hi, e⟩)
    · exact ⟨c, Nat.lt_succ_self c, e⟩
    · exact ⟨i, by omega, e⟩
  · rintro ⟨i, hi, e⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact Or.inr ⟨i, hi, e⟩
    · exact Or.inl e

theorem conjTree_of_K {GM GIM : Nat → Nat} {ng N R : Nat} {P PAR LAB W S : Nat → Nat}
    (h : bfsK (ctStepK GM GIM) P PAR LAB W S ng (N + 1) N R = true) :
    CFSG.Sporadic.Co1I301.Native.conjTree (gensArr ng GM) (gensArr ng GIM) (unpack 24 24 R) N =
      (Array.ofFn (n := N) fun i => PAR i.val, Array.ofFn (n := N) fun i => LAB i.val) := by
  obtain ⟨hN, hP0, hpar0, hlab0, hd, hr⟩ := co1Bfs_bfsK_sound h
  obtain ⟨hP, hinj⟩ := co1Bfs_bfsDistK_sound hd
  have hσ0 : CtrSeenSet P ((∅ : Std.HashSet (Array Nat)).insert (unpack 24 24 (P 0))) 1 := by
    have h0 : CtrSeenSet P (∅ : Std.HashSet (Array Nat)) 0 := fun y => by
      simp only [Std.HashSet.contains_empty, Bool.false_eq_true, false_iff]
      rintro ⟨i, hi, -⟩
      omega
    exact ctr_seenSet_ins _ 0 h0
  have hstp : ∀ x l, l < ng →
      CFSG.Sporadic.Co1Schreier.Native.mul
        (CFSG.Sporadic.Co1Schreier.Native.mul (gensArr ng GM)[l]! (unpack 24 24 x))
          (gensArr ng GIM)[l]! = unpack 24 24 (ctStepK GM GIM x l) := by
    intro x l hl
    rw [co1Bfs_gensArr_get hl, co1Bfs_gensArr_get hl, mul_unpackW, mul_unpackW]
    rfl
  have hs0 : CtrMatch (unpack 24 24) P PAR LAB (CtrSeenSet P) 1
      (#[unpack 24 24 (P 0)], (∅ : Std.HashSet (Array Nat)).insert (unpack 24 24 (P 0)), #[0],
        #[0]) := by
    refine ⟨rfl, fun i hi => ?_, hσ0, rfl, fun i hi => ?_, rfl, fun i hi => ?_⟩ <;>
      obtain rfl : i = 0 := by omega
    · rfl
    · exact hpar0.symm
    · exact hlab0.symm
  have hm := ctr_run (stp := fun x l => CFSG.Sporadic.Co1Schreier.Native.mul
      (CFSG.Sporadic.Co1Schreier.Native.mul (gensArr ng GM)[l]! x) (gensArr ng GIM)[l]!)
    (mem := fun t y => t.contains y) (ins := fun t y => t.insert y) (enc := unpack 24 24)
    (SeenOK := CtrSeenSet P) (W := W) hstp (ctr_seenSet_mem hP hinj)
    (fun t c ht _ => ctr_seenSet_ins t c ht) hN (N + 1) 0 1 _ (Nat.zero_le 1) hs0 hr
  rw [Nat.sub_zero] at hm
  rw [ctr_conjTree_eq, co1Bfs_gensArr_size, ← hP0]
  exact Prod.ext (ctr_eq_ofFn _ _ N hm.psize hm.par) (ctr_eq_ofFn _ _ N hm.lsize hm.lab)

end CFSG.KS.SporSch.M24

end
