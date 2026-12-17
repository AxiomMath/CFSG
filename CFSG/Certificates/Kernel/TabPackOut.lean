module

public import CFSG.Certificates.Kernel.TabPackM22
public import CFSG.LocalAnalysis.EvenSporadicStandard.M22Std.OutFactsCheck
import CFSG.Mathlib.Data.Bool.Basic
import CFSG.Shared.Init.Data.Nat.Package

public section

namespace CFSG.KTabPack.Out

open CFSG.EvenSporadicStandard.M22Std.TabCheck CFSG.EvenSporadicStandard.M22Std.OutCheck

@[expose] noncomputable def dedupN : List Nat → List Nat :=
  List.rec [] fun x l ih => Bool.rec (x :: ih) ih (memN x l)

@[expose] noncomputable def classN (TP : List (Nat × Nat)) (x : Nat) : List Nat :=
  dedupN (TP.map fun p => pmK (pmK p.1 22 x) 22 p.2)

@[expose] noncomputable def uniqN (T : List Nat) (TP : List (Nat × Nat)) (F : List Nat) : Bool :=
  allR (fun a =>
    !(allR (fun x => allR (fun y => commN 22 x y) (classN TP a)) (classN TP a)) ||
    !(Nat.beq (List.length (filterR (fun l => allR (fun x => commN 22 l x) (classN TP a)) T)) 16) ||
    allR (fun x => memN x F) (classN TP a))
  (filterR (fun x => Nat.beq (List.length (classN TP x)) 8) (filterR (isInvN 22) T))

@[expose] noncomputable def uniqA (T : List Nat) (TP : List (Nat × Nat)) (F : List Nat) (a : Nat) : Bool :=
  !(Nat.beq (List.length (classN TP a)) 8) ||
    (!(allR (fun x => allR (fun y => commN 22 x y) (classN TP a)) (classN TP a)) ||
    !(Nat.beq (List.length (filterR (fun l => allR (fun x => commN 22 l x) (classN TP a)) T)) 16) ||
    allR (fun x => memN x F) (classN TP a))

@[expose] noncomputable def uniqRepN (T : List Nat) (TP : List (Nat × Nat)) (F R : List Nat) : Bool :=
  allR (fun r => memN r T) R &&
    allR (fun a => anyR (fun r => memN a (classN TP r)) R) (filterR (isInvN 22) T) &&
    allR (uniqA T TP F) R

theorem dedupN_enc {n : Nat} : ∀ {l : List (List Nat)}, (∀ x ∈ l, W n x) → l.dedup.map enc = dedupN (l.map enc)
  | [], _ => by simp [dedupN]
  | x :: l, h => by
    have hl : ∀ y ∈ l, W n y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hm := decide_mem_enc (h x (List.mem_cons_self ..)) hl
    change _ = @Bool.rec (fun _ => List Nat) (enc x :: dedupN (l.map enc)) (dedupN (l.map enc))
      (memN (enc x) (l.map enc))
    rw [← hm, ← dedupN_enc hl]
    by_cases hx : x ∈ l
    · simp only [List.dedup_cons_of_mem hx, decide_eq_true hx]
    · simp only [List.dedup_cons_of_notMem hx, decide_eq_false hx, List.map_cons]

theorem tinv_W {t : List Nat} (ht : W 22 t) : W 22 (tinv t) := by
  refine ⟨by simp [tinv], fun j hj => ?_⟩
  simp only [tinv, List.mem_map] at hj
  obtain ⟨i, -, rfl⟩ := hj
  have := List.idxOf_le_length (l := t) (a := i)
  rw [ht.1] at this
  omega

theorem tmul_eq : tmul = tm := rfl

theorem isInv_eq : isInv = isInvT 22 := rfl

theorem comm_eq : comm = commT := rfl

theorem class_W {T : List (List Nat)} (hT : ∀ x ∈ T, W 22 x) {x : List Nat} (hx : W 22 x) :
    ∀ y ∈ classTabs T x, W 22 y := by
  intro y hy
  simp only [classTabs, List.mem_dedup, List.mem_map] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  rw [tmul_eq]
  exact W_tm (W_tm (hT a ha) hx) (tinv_W (hT a ha))

theorem class_enc {T : List (List Nat)} (hT : ∀ x ∈ T, W 22 x) {x : List Nat} (hx : W 22 x) :
    (classTabs T x).map enc = classN (T.map fun a => (enc a, enc (tinv a))) (enc x) := by
  have hm : ∀ y ∈ T.map (fun a => tmul (tmul a x) (tinv a)), W 22 y := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    rw [tmul_eq]
    exact W_tm (W_tm (hT a ha) hx) (tinv_W (hT a ha))
  rw [classTabs, dedupN_enc hm, classN, List.map_map, List.map_map]
  refine congrArg dedupN (List.map_congr_left fun a ha => ?_)
  simp only [Function.comp_apply, tmul_eq]
  rw [enc_tm (W_tm (hT a ha) hx) (tinv_W (hT a ha)), enc_tm (hT a ha) hx]

theorem uniqOK_eq {T F : List (List Nat)} (hT : ∀ x ∈ T, W 22 x) (hF : ∀ x ∈ F, W 22 x) :
    uniqOK T F = uniqN (T.map enc) (T.map fun a => (enc a, enc (tinv a))) (F.map enc) := by
  have hI := filter_W (f := isInvT 22) hT
  have hI8 := filter_W (f := fun x => (classTabs T x).length == 8) hI
  simp only [uniqOK, cls8Invs, uniqN, isInv_eq, comm_eq]
  rw [← filter_enc (fun x hx => isInv_enc (by decide) (hT x hx)),
    ← filter_enc (I := T.filter (isInvT 22)) (f := fun x => (classTabs T x).length == 8)
      (g := fun y => Nat.beq (classN (T.map fun a => (enc a, enc (tinv a))) y).length 8)
      (fun x hx => by rw [← class_enc hT (hI x hx), List.length_map, KC.NatBuckets.beqN])]
  refine all_enc hI8 fun a ha => ?_
  have hC := class_W hT (hI8 a ha)
  rw [← class_enc hT (hI8 a ha)]
  have p1 : ((classTabs T a).all fun x => (classTabs T a).all fun y => commT x y) =
      allR (fun x => allR (fun y => commN 22 x y) ((classTabs T a).map enc))
        ((classTabs T a).map enc) :=
    all_enc (g := fun x' => allR (fun y => commN 22 x' y) ((classTabs T a).map enc)) hC
      fun x hx => all_enc (g := fun y => commN 22 (enc x) y) hC
        fun y hy => comm_enc (hC x hx) (hC y hy)
  have p2 : ((T.filter fun l => (classTabs T a).all fun x => commT l x).length == 16) =
      Nat.beq (filterR (fun l => allR (fun x => commN 22 l x) ((classTabs T a).map enc))
        (T.map enc)).length 16 := by
    rw [← filter_enc (g := fun l' => allR (fun x => commN 22 l' x) ((classTabs T a).map enc))
      (fun l hl => all_enc (g := fun x => commN 22 (enc l) x) hC
      fun x hx => comm_enc (hT l hl) (hC x hx)), List.length_map, KC.NatBuckets.beqN]
  have p3 : ((classTabs T a).all fun x => decide (x ∈ F)) =
      allR (fun x => memN x (F.map enc)) ((classTabs T a).map enc) :=
    all_enc (g := fun x' => memN x' (F.map enc)) hC fun x hx => decide_mem_enc (hC x hx) hF
  rw [p1, p2, p3]

theorem any_enc {I : List Tab} {f : Tab → Bool} {g : Nat → Bool}
    (h : ∀ x ∈ I, f x = g (enc x)) : I.any f = anyR g (I.map enc) := by
  induction I with
  | nil => rfl
  | cons x l ih =>
    change (f x || l.any f) = (g (enc x) || anyR g (l.map enc))
    rw [h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem uniqAt_eq {T F : List (List Nat)} (hT : ∀ x ∈ T, W 22 x) (hF : ∀ x ∈ F, W 22 x)
    {a : List Nat} (ha : W 22 a) :
    uniqAt T F a = uniqA (T.map enc) (T.map fun a => (enc a, enc (tinv a))) (F.map enc) (enc a) := by
  have hC := class_W hT ha
  simp only [uniqAt, uniqA, comm_eq]
  rw [← class_enc hT ha]
  have p0 : ((classTabs T a).length == 8) = Nat.beq ((classTabs T a).map enc).length 8 := by
    rw [List.length_map, KC.NatBuckets.beqN]
  have p1 : ((classTabs T a).all fun x => (classTabs T a).all fun y => commT x y) =
      allR (fun x => allR (fun y => commN 22 x y) ((classTabs T a).map enc))
        ((classTabs T a).map enc) :=
    all_enc (g := fun x' => allR (fun y => commN 22 x' y) ((classTabs T a).map enc)) hC
      fun x hx => all_enc (g := fun y => commN 22 (enc x) y) hC
        fun y hy => comm_enc (hC x hx) (hC y hy)
  have p2 : ((T.filter fun l => (classTabs T a).all fun x => commT l x).length == 16) =
      Nat.beq (filterR (fun l => allR (fun x => commN 22 l x) ((classTabs T a).map enc))
        (T.map enc)).length 16 := by
    rw [← filter_enc (g := fun l' => allR (fun x => commN 22 l' x) ((classTabs T a).map enc))
      (fun l hl => all_enc (g := fun x => commN 22 (enc l) x) hC
      fun x hx => comm_enc (hT l hl) (hC x hx)), List.length_map, KC.NatBuckets.beqN]
  have p3 : ((classTabs T a).all fun x => decide (x ∈ F)) =
      allR (fun x => memN x (F.map enc)) ((classTabs T a).map enc) :=
    all_enc (g := fun x' => memN x' (F.map enc)) hC fun x hx => decide_mem_enc (hC x hx) hF
  rw [p0, p1, p2, p3]

theorem uniqRepOK_eq {T F R : List (List Nat)} (hT : ∀ x ∈ T, W 22 x) (hF : ∀ x ∈ F, W 22 x)
    (hR : ∀ x ∈ R, W 22 x) :
    uniqRepOK T F R =
      uniqRepN (T.map enc) (T.map fun a => (enc a, enc (tinv a))) (F.map enc) (R.map enc) := by
  have hI := filter_W (f := isInvT 22) hT
  simp only [uniqRepOK, uniqRepN, isInv_eq]
  rw [← filter_enc (fun x hx => isInv_enc (by decide) (hT x hx)),
    all_enc (g := fun r' => memN r' (T.map enc)) hR fun r hr => decide_mem_enc (hR r hr) hT,
    all_enc (g := fun a' => anyR (fun r => memN a' (classN (T.map fun a => (enc a, enc (tinv a))) r))
      (R.map enc)) hI fun a ha =>
      any_enc (g := fun r' => memN (enc a) (classN (T.map fun a => (enc a, enc (tinv a))) r'))
        fun r hr => by
          rw [← class_enc hT (hR r hr)]
          exact decide_mem_enc (hI a ha) (class_W hT (hR r hr)),
    all_enc (g := uniqA (T.map enc) (T.map fun a => (enc a, enc (tinv a))) (F.map enc)) hR
      fun r hr => uniqAt_eq hT hF (hR r hr)]

theorem reps_W : ∀ x ∈ s0Reps, W 22 x := by
  unfold W; decide +kernel

theorem s0_W : ∀ x ∈ s0Tabs, W 22 x := by
  rw [s0Tabs, M22.span_eq]
  exact spanT_W (by decide) (by unfold W; decide +kernel)

theorem f1_W : ∀ x ∈ f1Tabs, W 22 x := by
  unfold W; decide +kernel

end CFSG.KTabPack.Out
