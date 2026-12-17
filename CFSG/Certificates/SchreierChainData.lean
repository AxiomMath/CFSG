module

public import Mathlib.Combinatorics.Quiver.Schreier
public import Mathlib.Algebra.Group.End

public section

namespace CFSG.Certificates

abbrev SchreierLetter (j : ℕ) := Fin j × Bool

@[expose] def schreierLetterCode {j : ℕ} (a : SchreierLetter j) : ℤ :=
  if a.2 then (a.1.val + 1 : ℕ) else -((a.1.val + 1 : ℕ) : ℤ)

theorem schreierLetterCode_bounds {j : ℕ} (a : SchreierLetter j) :
    1 ≤ (schreierLetterCode a).natAbs ∧ (schreierLetterCode a).natAbs ≤ j := by
  rcases a with ⟨h, sign⟩
  cases sign <;> simp [schreierLetterCode] <;> omega

@[expose] def schreierWordValue {G : Type*} [Group G] {r : ℕ}
    (S : Fin r → G) (j : ℕ) (hj : j ≤ r) (w : List (SchreierLetter j)) : G :=
  Quiver.SchreierGraph.evalWord (fun h : Fin j => S ⟨h.val, h.isLt.trans_le hj⟩) w

theorem schreier_word_zero (w : List (SchreierLetter 0)) : w = [] := by
  cases w with
  | nil => rfl
  | cons a _ => exact Fin.elim0 a.1

theorem schreierWordValue_nil {G : Type*} [Group G] {r : ℕ}
    (S : Fin r → G) (j : ℕ) (hj : j ≤ r) :
    schreierWordValue S j hj [] = 1 := rfl

theorem schreierWordValue_cons_positive {G : Type*} [Group G] {r j : ℕ}
    (S : Fin r → G) (hj : j ≤ r) (a : Fin j) (w : List (SchreierLetter j)) :
    schreierWordValue S j hj ((a, true) :: w) =
      S ⟨a.val, a.isLt.trans_le hj⟩ * schreierWordValue S j hj w := rfl

theorem schreierWordValue_cons_negative {G : Type*} [Group G] {r j : ℕ}
    (S : Fin r → G) (hj : j ≤ r) (a : Fin j) (w : List (SchreierLetter j)) :
    schreierWordValue S j hj ((a, false) :: w) =
      (S ⟨a.val, a.isLt.trans_le hj⟩)⁻¹ * schreierWordValue S j hj w := rfl

@[expose] def schreierPermEq {n : ℕ} (g h : Equiv.Perm (Fin n)) : Bool :=
  (List.finRange n).all fun x => decide (g x = h x)

theorem schreierPermEq_eq_true_iff {n : ℕ} (g h : Equiv.Perm (Fin n)) :
    schreierPermEq g h = true ↔ g = h := by
  simp only [schreierPermEq, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro heq
    exact Equiv.ext fun x => heq x (List.mem_finRange x)
  · rintro rfl
    exact fun _ _ => rfl

structure RawSchreierDatum (n : ℕ) where
  degree_pos : 1 ≤ n
  originalCount : ℕ
  strongCount : ℕ
  baseCount : ℕ
  originalCount_le : originalCount ≤ strongCount
  original : Vector (Equiv.Perm (Fin n)) originalCount
  strong : Vector (Equiv.Perm (Fin n)) strongCount
  base : Vector (Fin n) baseCount
  base_distinct : base.toList.Nodup
  derivation : (j : Fin strongCount) → originalCount ≤ j.val →
    List (SchreierLetter j.val)

structure SchreierOrbitState (n : ℕ) where
  entries : List (Fin n × Equiv.Perm (Fin n))
  queue : List (Fin n)

namespace SchreierOrbitState

@[expose] def transversal? {n : ℕ} (q : SchreierOrbitState n) (x : Fin n) :
    Option (Equiv.Perm (Fin n)) := q.entries.lookup x

@[expose] def points {n : ℕ} (q : SchreierOrbitState n) : Set (Fin n) :=
  {x | (q.transversal? x).isSome = true}

@[expose] def initial {n : ℕ} (b : Fin n) : SchreierOrbitState n :=
  ⟨[(b, 1)], [b]⟩

@[expose] def discover {n : ℕ} (q : SchreierOrbitState n) (y : Fin n)
    (t : Equiv.Perm (Fin n)) : SchreierOrbitState n :=
  if (q.transversal? y).isSome then q
  else ⟨q.entries ++ [(y, t)], q.queue ++ [y]⟩

@[expose] def step {n : ℕ} (steps : List (Equiv.Perm (Fin n)))
    (q : SchreierOrbitState n) : SchreierOrbitState n :=
  match q.queue with
  | [] => q
  | x :: pending =>
    let tx := (q.transversal? x).getD 1
    steps.foldl (fun state s => state.discover (s x) (s * tx))
      ⟨q.entries, pending⟩

@[expose] def run {n : ℕ} (steps : List (Equiv.Perm (Fin n))) :
    ℕ → SchreierOrbitState n → SchreierOrbitState n
  | 0, q => q
  | fuel + 1, q => run steps fuel (step steps q)

theorem initial_transversal {n : ℕ} (b : Fin n) :
    (initial b).transversal? b = some 1 := by
  simp [initial, transversal?]

theorem discover_of_assigned {n : ℕ} (q : SchreierOrbitState n) (y : Fin n)
    (t : Equiv.Perm (Fin n)) (hy : (q.transversal? y).isSome = true) :
    q.discover y t = q := by
  simp [discover, hy]

theorem discover_of_unassigned {n : ℕ} (q : SchreierOrbitState n) (y : Fin n)
    (t : Equiv.Perm (Fin n)) (hy : q.transversal? y = none) :
    q.discover y t = ⟨q.entries ++ [(y, t)], q.queue ++ [y]⟩ := by
  simp [discover, hy]

theorem discover_preserves_transversal {n : ℕ} (q : SchreierOrbitState n)
    (x y : Fin n) (u t : Equiv.Perm (Fin n)) (hx : q.transversal? x = some u) :
    (q.discover y t).transversal? x = some u := by
  change q.entries.lookup x = some u at hx
  unfold discover
  split
  · exact hx
  · simp only [transversal?, List.lookup_append, hx, Option.some_or]

theorem discover_assigns_transversal {n : ℕ} (q : SchreierOrbitState n)
    (y : Fin n) (t : Equiv.Perm (Fin n)) (hy : q.transversal? y = none) :
    (q.discover y t).transversal? y = some t := by
  change q.entries.lookup y = none at hy
  simp [discover, transversal?, hy, List.lookup_append]

theorem discoveries_preserve_transversal {n : ℕ}
    (steps : List (Equiv.Perm (Fin n))) (q : SchreierOrbitState n)
    (x y : Fin n) (u tx : Equiv.Perm (Fin n)) (hx : q.transversal? x = some u) :
    (steps.foldl (fun state s => state.discover (s y) (s * tx)) q).transversal? x = some u := by
  induction steps generalizing q with
  | nil => exact hx
  | cons s steps ih =>
    exact ih (q.discover (s y) (s * tx))
      (discover_preserves_transversal q x (s y) u (s * tx) hx)

theorem step_preserves_transversal {n : ℕ} (steps : List (Equiv.Perm (Fin n)))
    (q : SchreierOrbitState n) (x : Fin n) (u : Equiv.Perm (Fin n))
    (hx : q.transversal? x = some u) : (step steps q).transversal? x = some u := by
  unfold step
  split
  · exact hx
  · exact discoveries_preserve_transversal steps _ x _ u _ hx

theorem run_preserves_transversal {n : ℕ} (steps : List (Equiv.Perm (Fin n)))
    (fuel : ℕ) (q : SchreierOrbitState n) (x : Fin n) (u : Equiv.Perm (Fin n))
    (hx : q.transversal? x = some u) : (run steps fuel q).transversal? x = some u := by
  induction fuel generalizing q with
  | zero => exact hx
  | succ fuel ih => exact ih (step steps q) (step_preserves_transversal steps q x u hx)

theorem run_initial_root {n : ℕ} (steps : List (Equiv.Perm (Fin n)))
    (fuel : ℕ) (b : Fin n) : (run steps fuel (initial b)).transversal? b = some 1 :=
  run_preserves_transversal steps fuel (initial b) b 1 (initial_transversal b)

theorem step_of_queue_empty {n : ℕ} (steps : List (Equiv.Perm (Fin n)))
    (q : SchreierOrbitState n) (hq : q.queue = []) : step steps q = q := by
  simp [step, hq]

theorem run_zero {n : ℕ} (steps : List (Equiv.Perm (Fin n))) (q : SchreierOrbitState n) :
    run steps 0 q = q := rfl

theorem run_succ {n : ℕ} (steps : List (Equiv.Perm (Fin n)))
    (fuel : ℕ) (q : SchreierOrbitState n) :
    run steps (fuel + 1) q = run steps fuel (step steps q) := rfl

end SchreierOrbitState

@[expose] def schreierSiftResidual {n : ℕ} :
    List (Fin n × SchreierOrbitState n) → Equiv.Perm (Fin n) →
      Option (Equiv.Perm (Fin n))
  | [], h => some h
  | (b, q) :: levels, h =>
    match q.transversal? (h b) with
    | none => none
    | some t => schreierSiftResidual levels (t⁻¹ * h)

@[expose] def schreierSiftSucceeds {n : ℕ}
    (levels : List (Fin n × SchreierOrbitState n)) (h : Equiv.Perm (Fin n)) : Bool :=
  match schreierSiftResidual levels h with
  | none => false
  | some residual => schreierPermEq residual 1

theorem schreierSiftSucceeds_eq_true_iff {n : ℕ}
    (levels : List (Fin n × SchreierOrbitState n)) (h : Equiv.Perm (Fin n)) :
    schreierSiftSucceeds levels h = true ↔ schreierSiftResidual levels h = some 1 := by
  unfold schreierSiftSucceeds
  cases he : schreierSiftResidual levels h with
  | none => simp
  | some residual => simp [schreierPermEq_eq_true_iff]

theorem schreierSiftSucceeds_nil {n : ℕ} (h : Equiv.Perm (Fin n)) :
    schreierSiftSucceeds [] h = true ↔ h = 1 :=
  schreierPermEq_eq_true_iff h 1

theorem schreierSiftSucceeds_eq_false_iff {n : ℕ}
    (levels : List (Fin n × SchreierOrbitState n)) (h : Equiv.Perm (Fin n)) :
    schreierSiftSucceeds levels h = false ↔ schreierSiftResidual levels h ≠ some 1 := by
  rw [Bool.eq_false_iff]
  exact not_congr (schreierSiftSucceeds_eq_true_iff levels h)

theorem schreierSiftResidual_unavailable {n : ℕ} (b : Fin n)
    (q : SchreierOrbitState n) (levels : List (Fin n × SchreierOrbitState n))
    (h : Equiv.Perm (Fin n)) (hu : q.transversal? (h b) = none) :
    schreierSiftResidual ((b, q) :: levels) h = none := by
  simp [schreierSiftResidual, hu]

theorem schreierSiftResidual_available {n : ℕ} (b : Fin n)
    (q : SchreierOrbitState n) (levels : List (Fin n × SchreierOrbitState n))
    (h t : Equiv.Perm (Fin n)) (ht : q.transversal? (h b) = some t) :
    schreierSiftResidual ((b, q) :: levels) h = schreierSiftResidual levels (t⁻¹ * h) := by
  simp [schreierSiftResidual, ht]

namespace RawSchreierDatum

@[expose] def levelGenerators {n : ℕ} (Q : RawSchreierDatum n) (i : ℕ) :
    List (Equiv.Perm (Fin n)) :=
  Q.strong.toList.filter fun s =>
    (Q.base.toList.take i).all fun b => decide (s b = b)

@[expose] def levelSteps {n : ℕ} (Q : RawSchreierDatum n) (i : ℕ) :
    List (Equiv.Perm (Fin n)) :=
  Q.levelGenerators i ++ (Q.levelGenerators i).map fun s => s⁻¹

theorem mem_levelGenerators_iff {n : ℕ} (Q : RawSchreierDatum n) (i : ℕ)
    (s : Equiv.Perm (Fin n)) :
    s ∈ Q.levelGenerators i ↔ s ∈ Q.strong.toList ∧
      ∀ b ∈ Q.base.toList.take i, s b = b := by
  simp [levelGenerators, List.all_eq_true]

theorem levelGenerators_zero {n : ℕ} (Q : RawSchreierDatum n) :
    Q.levelGenerators 0 = Q.strong.toList := by
  simp [levelGenerators]

@[expose] def orbitSearch {n : ℕ} (Q : RawSchreierDatum n) (i : Fin Q.baseCount) :
    SchreierOrbitState n :=
  SchreierOrbitState.run (Q.levelSteps i.val) n
    (SchreierOrbitState.initial (Q.base.get i))

@[expose] def orbitTables {n : ℕ} (Q : RawSchreierDatum n) :
    Vector (SchreierOrbitState n) Q.baseCount := Vector.ofFn Q.orbitSearch

theorem orbitTables_get {n : ℕ} (Q : RawSchreierDatum n) (i : Fin Q.baseCount) :
    Q.orbitTables.get i = Q.orbitSearch i := by
  simp [orbitTables, Vector.get]
  congr 1

@[expose] def siftLevels {n : ℕ} (Q : RawSchreierDatum n)
    (tables : Vector (SchreierOrbitState n) Q.baseCount) (i : ℕ) :
    List (Fin n × SchreierOrbitState n) :=
  ((List.finRange Q.baseCount).drop i).map fun j => (Q.base.get j, tables.get j)

@[expose] def sift {n : ℕ} (Q : RawSchreierDatum n) (h : Equiv.Perm (Fin n))
    (i : ℕ) : Bool :=
  schreierSiftSucceeds (Q.siftLevels Q.orbitTables i) h

theorem sift_terminal {n : ℕ} (Q : RawSchreierDatum n) (h : Equiv.Perm (Fin n)) :
    Q.sift h Q.baseCount = true ↔ h = 1 := by
  have hdrop : (List.finRange Q.baseCount).drop Q.baseCount = [] := by
    exact List.drop_eq_nil_iff.2 (by simp)
  simpa only [sift, siftLevels, hdrop, List.map_nil] using schreierSiftSucceeds_nil h

theorem sift_empty_base {n : ℕ} (Q : RawSchreierDatum n)
    (hbase : Q.baseCount = 0) (h : Equiv.Perm (Fin n)) :
    Q.sift h 0 = true ↔ h = 1 := by
  simpa only [hbase] using Q.sift_terminal h

@[expose] def orbitPoints {n : ℕ} (Q : RawSchreierDatum n) (i : Fin Q.baseCount) :
    Set (Fin n) := (Q.orbitSearch i).points

@[expose] def transversal? {n : ℕ} (Q : RawSchreierDatum n)
    (i : Fin Q.baseCount) (x : Fin n) : Option (Equiv.Perm (Fin n)) :=
  (Q.orbitSearch i).transversal? x

theorem transversal_root {n : ℕ} (Q : RawSchreierDatum n) (i : Fin Q.baseCount) :
    Q.transversal? i (Q.base.get i) = some 1 :=
  SchreierOrbitState.run_initial_root (Q.levelSteps i.val) n (Q.base.get i)

@[expose] def derivationValue {n : ℕ} (Q : RawSchreierDatum n)
    (j : Fin Q.strongCount) (hj : Q.originalCount ≤ j.val) : Equiv.Perm (Fin n) :=
  schreierWordValue Q.strong.get j.val (Nat.le_of_lt j.isLt) (Q.derivation j hj)

@[expose] def check {n : ℕ} (Q : RawSchreierDatum n) : Bool :=
  let initialOK := (List.finRange Q.originalCount).all fun j =>
    schreierPermEq (Q.strong.get (Fin.castLE Q.originalCount_le j)) (Q.original.get j)
  let wordsOK := (List.finRange Q.strongCount).all fun j =>
    if hj : Q.originalCount ≤ j.val then
      schreierPermEq (Q.strong.get j) (Q.derivationValue j hj)
    else true
  let terminalOK := (Q.levelGenerators Q.baseCount).all fun s => schreierPermEq s 1
  let tables := Q.orbitTables
  let schreierOK := (List.finRange Q.baseCount).all fun i =>
    let q := tables.get i
    (List.finRange n).all fun x =>
      match q.transversal? x with
      | none => true
      | some tx => (Q.levelSteps i.val).all fun s =>
        match q.transversal? (s x) with
        | none => false
        | some ty => schreierSiftSucceeds (Q.siftLevels tables (i.val + 1)) (ty⁻¹ * s * tx)
  initialOK && wordsOK && terminalOK && schreierOK

private theorem finite_schreier_row_check {n : ℕ} (q : SchreierOrbitState n)
    (steps : List (Equiv.Perm (Fin n))) (levels : List (Fin n × SchreierOrbitState n))
    (x : Fin n) :
    (match q.transversal? x with
      | none => true
      | some tx => steps.all fun s =>
        match q.transversal? (s x) with
        | none => false
        | some ty => schreierSiftSucceeds levels (ty⁻¹ * s * tx)) = true ↔
      ∀ tx, q.transversal? x = some tx → ∀ s ∈ steps, ∃ ty,
        q.transversal? (s x) = some ty ∧ schreierSiftSucceeds levels (ty⁻¹ * s * tx) = true := by
  cases hx : q.transversal? x with
  | none => simp
  | some tx =>
    simp only [List.all_eq_true, Option.some.injEq, forall_eq']
    apply forall_congr'
    intro s
    apply forall_congr'
    intro _
    cases q.transversal? (s x) <;> simp

theorem check_eq_true_iff {n : ℕ} (Q : RawSchreierDatum n) :
    Q.check = true ↔
      (∀ j : Fin Q.originalCount,
        Q.strong.get (Fin.castLE Q.originalCount_le j) = Q.original.get j) ∧
      (∀ (j : Fin Q.strongCount) (hj : Q.originalCount ≤ j.val),
        Q.strong.get j = Q.derivationValue j hj) ∧
      (∀ s ∈ Q.levelGenerators Q.baseCount, s = 1) ∧
      (∀ (i : Fin Q.baseCount) (x : Fin n) (tx : Equiv.Perm (Fin n)),
        (Q.orbitTables.get i).transversal? x = some tx →
        ∀ s ∈ Q.levelSteps i.val, ∃ ty : Equiv.Perm (Fin n),
          (Q.orbitTables.get i).transversal? (s x) = some ty ∧
          schreierSiftSucceeds (Q.siftLevels Q.orbitTables (i.val + 1)) (ty⁻¹ * s * tx) = true) := by
  simp [check, List.all_eq_true, schreierPermEq_eq_true_iff,
    finite_schreier_row_check, and_assoc]

end RawSchreierDatum

@[expose] def ValidSchreier {n : ℕ} (Q : RawSchreierDatum n) : Prop := Q.check = true

instance instDecidableValidSchreier {n : ℕ} (Q : RawSchreierDatum n) :
    Decidable (ValidSchreier Q) :=
  inferInstanceAs (Decidable (Q.check = true))

theorem validSchreier_iff {n : ℕ} (Q : RawSchreierDatum n) :
    ValidSchreier Q ↔
      (∀ j : Fin Q.originalCount,
        Q.strong.get (Fin.castLE Q.originalCount_le j) = Q.original.get j) ∧
      (∀ (j : Fin Q.strongCount) (hj : Q.originalCount ≤ j.val),
        Q.strong.get j = Q.derivationValue j hj) ∧
      (∀ s ∈ Q.levelGenerators Q.baseCount, s = 1) ∧
      (∀ (i : Fin Q.baseCount) (x : Fin n) (tx : Equiv.Perm (Fin n)),
        (Q.orbitSearch i).transversal? x = some tx →
        ∀ s ∈ Q.levelSteps i.val, ∃ ty : Equiv.Perm (Fin n),
          (Q.orbitSearch i).transversal? (s x) = some ty ∧
          schreierSiftSucceeds (Q.siftLevels Q.orbitTables (i.val + 1)) (ty⁻¹ * s * tx) = true) := by
  simpa only [ValidSchreier, RawSchreierDatum.orbitTables_get] using Q.check_eq_true_iff

end CFSG.Certificates

end

namespace CFSG.Certificates.ChainArrays
open SchreierOrbitState
variable {n : ℕ}

public theorem schreierSiftSucceeds_cons_some (b : Fin n) (q : SchreierOrbitState n)
    (levels : List (Fin n × SchreierOrbitState n)) (h t : Equiv.Perm (Fin n))
    (ht : q.transversal? (h b) = some t) :
    schreierSiftSucceeds ((b, q) :: levels) h = schreierSiftSucceeds levels (t⁻¹ * h) := by
  unfold schreierSiftSucceeds
  rw [schreierSiftResidual_available b q levels h t ht]

end CFSG.Certificates.ChainArrays

namespace CFSG.KD.J1Dc

public theorem _root_.CFSG.Monster.B.TwoA.Census.getElem!_toArray_eq_getD (X : List (Array ℕ)) (l : ℕ) : X.toArray[l]! = X.getD l #[] := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]
  rfl

end CFSG.KD.J1Dc

namespace CFSG.KC.O8

public theorem size_foldl_set (t : Array ℕ) (l : List ℕ) (r : Array ℕ) :
    (List.foldl (fun b a => b.setIfInBounds t[a]! a) r l).size = r.size := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, ih, Array.size_setIfInBounds]

end CFSG.KC.O8

namespace CFSG.KC.SHatClosed

end CFSG.KC.SHatClosed

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Twin1711.Om2

public theorem pr2_getElem!_push_lt {α : Type} [Inhabited α] {xs : Array α} {x : α} {i : ℕ}
    (h : i < xs.size) : (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_pos (xs.push x) i (by simp only [Array.size_push]; omega), getElem!_pos xs i h,
    Array.getElem_push_lt h]

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Twin1711.Om2

namespace CFSG.KLC.E8

public theorem _root_.CFSG.KLC.E8.arr_ext8 {A B : Array ℕ} {n : ℕ} (hA : A.size = n) (hB : B.size = n)
    (h : ∀ i < n, A[i]! = B[i]!) : A = B := by
  apply Array.ext (by omega)
  intro i h1 h2
  have := h i (by omega)
  rwa [getElem!_pos A i h1, getElem!_pos B i h2] at this

end CFSG.KLC.E8

namespace CertificateChecks.KernelS63.P4237

public theorem any_congr' {n : ℕ} {f g : ℕ → Bool} (h : ∀ k < n, f k = g k) :
    (List.range n).any f = (List.range n).any g := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, e⟩
    exact ⟨k, hk, (h k (List.mem_range.1 hk)) ▸ e⟩
  · rintro ⟨k, hk, e⟩
    exact ⟨k, hk, (h k (List.mem_range.1 hk)).symm ▸ e⟩

end CertificateChecks.KernelS63.P4237

namespace CFSG.KS.CBF

end CFSG.KS.CBF

namespace CFSG.Certificates.Kernel.PkCV
variable {α : Type*} {β : Type*} {R : α → β → Prop}

public theorem f2_append {L L' : List α} {Lp Lp' : List β} (h : List.Forall₂ R L Lp)
    (h' : List.Forall₂ R L' Lp') : List.Forall₂ R (L ++ L') (Lp ++ Lp') := by
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact .cons hab ih

end CFSG.Certificates.Kernel.PkCV

namespace CFSG.KC.O8

end CFSG.KC.O8

namespace CFSG

public theorem getElem!_pair_zero {α : Type*} [Inhabited α] (x y : α) : #[x, y][0]! = x := rfl

end CFSG

namespace CFSG.Sporadic.FischerOddCore.SearchSpec

public theorem get!_set!_eq {α : Type} [Inhabited α] (a : Array α) (k r : ℕ) (v : α) (hr : r < a.size) :
    (a.set! k v)[r]! = if k = r then v else a[r]! := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos (a.setIfInBounds k v) r (by simpa using hr),
    Array.getElem_setIfInBounds hr, getElem!_pos a r hr]

end CFSG.Sporadic.FischerOddCore.SearchSpec

namespace CFSG

public theorem getElem!_pair_one {α : Type*} [Inhabited α] (x y : α) : #[x, y][1]! = y := rfl

end CFSG

namespace CFSG

public theorem bne_nbeq (k i : ℕ) : (k != i) = !Nat.beq k i := by
  cases h : Nat.beq k i
  · have : k ≠ i := Nat.ne_of_beq_eq_false h
    simp [this]
  · have : k = i := Nat.eq_of_beq_eq_true h
    subst this
    simp

end CFSG

namespace CFSG.Monster.B.TwoA.Sp8.WordRel

public theorem _root_.CFSG.getD_mem_listT {α : Type*} {l : List α} {d : α} {j : ℕ}
    (hj : j < l.length) : l.getD j d ∈ l := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

end CFSG.Monster.B.TwoA.Sp8.WordRel

namespace CFSG.Monster.B.CTIB
variable {G : Type*} [Group G]

public theorem commute_of_mul_self {d a : G} (hd : d * d = 1) (ha : a * a = 1)
    (hda : d * a * (d * a) = 1) : Commute d a := by
  have h1 : d * a = (d * a)⁻¹ := eq_inv_of_mul_eq_one_left hda
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_left ha, inv_eq_of_mul_eq_one_left hd] at h1
  exact h1

end CFSG.Monster.B.CTIB

namespace CFSG.ComponentClassification.M12Cover

public theorem all_range {n : ℕ} {q : ℕ → Bool} (h : (List.range n).all q = true) {i : ℕ}
    (hi : i < n) : q i = true :=
  List.all_eq_true.1 h i (List.mem_range.2 hi)

end CFSG.ComponentClassification.M12Cover

namespace CFSG.Certificates.Kernel.L5H

public theorem all_congr_mem {α : Type*} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

end CFSG.Certificates.Kernel.L5H

namespace CFSG.EvenSporadicStandard.HSStd.FiveY
variable {X : Type*} [Group X]

public theorem conj_comm_iff (g x c : X) :
    c * (g * x * g⁻¹) = g * x * g⁻¹ * c ↔ (g⁻¹ * c * g) * x = x * (g⁻¹ * c * g) := by
  constructor
  · intro h
    have := congrArg (fun z => g⁻¹ * z * g) h
    simpa [mul_assoc] using this
  · intro h
    have := congrArg (fun z => g * z * g⁻¹) h
    simpa [mul_assoc] using this

end CFSG.EvenSporadicStandard.HSStd.FiveY

namespace CFSG.Sporadic.Schreier.Tits

public theorem getElem!_ofFn_of_lt {α : Type*} [Inhabited α] {m : ℕ} (f : Fin m → α) {i : ℕ}
    (hi : i < m) : (Array.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by simpa using hi), Array.getElem_ofFn]

end CFSG.Sporadic.Schreier.Tits

namespace CertificateChecks.KernelOm2

public theorem get_map {a : Array (Array Nat)} {f : Array Nat → Array Nat} {i : Nat} (h : i < a.size) :
    (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos (a.map f) i (by simpa using h), getElem!_pos a i h, Array.getElem_map]

end CertificateChecks.KernelOm2

namespace CFSG.KLC.E8

public theorem bit01 (m k : ℕ) : Nat.land (Nat.shiftRight m k) 1 = 0 ∨ Nat.land (Nat.shiftRight m k) 1 = 1 := by
  have e : Nat.land (Nat.shiftRight m k) 1 = (m >>> k) % 2 := Nat.and_one_is_mod _
  rw [e]
  exact Nat.mod_two_eq_zero_or_one _

end CFSG.KLC.E8

namespace CFSG.ComponentClassification.RankTwoSporadic.RootCensus

public theorem getElem!_map_range {α : Type*} [Inhabited α] (f : ℕ → α) {m l : ℕ} (hl : l < m) :
    ((Array.range m).map f)[l]! = f l := by
  rw [getElem!_pos _ l (by simpa using hl), Array.getElem_map, Array.getElem_range]

end CFSG.ComponentClassification.RankTwoSporadic.RootCensus

namespace CFSG.KC.MergeR

public theorem forIn_yield {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (g : β → α → β) (hf : ∀ a b, f a b = pure (.yield (g b a))) :
    forIn l init f = pure (l.foldl g init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, hf]
    exact ih _

end CFSG.KC.MergeR

namespace CFSG.ComponentClassification.GSThmB.SpMult

public theorem lift_mk_append {m : ℕ} {E : Type*} [Group E] (f : Fin m → E)
    (u v : List (Fin m × Bool)) :
    FreeGroup.lift f (FreeGroup.mk (u ++ v)) =
      FreeGroup.lift f (FreeGroup.mk u) * FreeGroup.lift f (FreeGroup.mk v) := by
  rw [← FreeGroup.mul_mk, map_mul]

end CFSG.ComponentClassification.GSThmB.SpMult

namespace CertificateChecks.KernelSporSch.TitsAction

public theorem map_get {A : Array Nat} {f : Nat → Nat} {i : Nat} (hi : i < A.size) :
    (A.map f)[i]! = f A[i]! := by
  rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, getElem!_pos A i hi]

end CertificateChecks.KernelSporSch.TitsAction

namespace CFSG.ComponentClassification.SolMax.SwapP2.ExactFin

public theorem getElem!_mem_toList (S : Array (Array ℕ)) {i : ℕ} (hi : i < S.size) : S[i]! ∈ S.toList := by
  rw [getElem!_pos S i hi]
  exact Array.mem_toList_iff.2 (Array.getElem_mem hi)

end CFSG.ComponentClassification.SolMax.SwapP2.ExactFin

namespace CFSG.Monster.GMS.R433Cover
variable {G : Type*} [Group G]

public theorem commute_of_sq {x y : G} (hx : x * x = 1) (hy : y * y = 1) (h : (x * y) ^ 2 = 1) :
    x * y = y * x := by
  have h1 : x * y * (x * y) = 1 := by rw [← sq]; exact h
  rw [eq_inv_of_mul_eq_one_left h1, mul_inv_rev, inv_eq_of_mul_eq_one_right hx,
    inv_eq_of_mul_eq_one_right hy]

end CFSG.Monster.GMS.R433Cover

namespace CFSG.KD.HS589207.Final

public theorem contains_iff {l : List Nat} {a : Nat} : l.contains a = true ↔ a ∈ l := by simp

end CFSG.KD.HS589207.Final
