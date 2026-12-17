module
public import Init.Core
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas


/-!
# Supplementary lemmas for `Init.Prelude`

Lemmas about notions from `Init.Prelude` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem allLt_zero {P : Nat → Prop} : ∀ k < 0, P k := fun _ h => absurd h (Nat.not_lt_zero _)

theorem and'_eq (a b : Bool) : _root_.Bool.and a b = (a && b) := by
  cases a <;> rfl

theorem and_bAnd (a b : Bool) : (a && b) = Bool.rec (motive := fun _ => Bool) false b a := by
  cases a <;> rfl

theorem bIf_cases {c t e : Bool} (h : Bool.rec (motive := fun _ => Bool) e t c = true) :
    (c = true ∧ t = true) ∨ (c = false ∧ e = true) := by
  cases c <;> simp_all

theorem bIf_eqF (c t e : Bool) : Bool.rec (motive := fun _ => Bool) e t c = cond c t e := by
  cases c <;> rfl

theorem bIf_f {c t e : Bool} (h : Bool.rec (motive := fun _ => Bool) e t c = true)
    (hc : c = false) : e = true := by
  subst hc
  exact h

theorem bIf_of {c t e : Bool} (h : Bool.rec (motive := fun _ => Bool) e t c = true)
    (hc : c = true) : t = true := by
  subst hc
  exact h

theorem bIf_trueK (t e : Bool) : Bool.rec (motive := fun _ => Bool) e t true = t := rfl

theorem bOr_intro {a b : Bool} (h : a = true ∨ b = true) :
    Bool.rec (motive := fun _ => Bool) b true a = true := by
  cases a
  · exact h.resolve_left Bool.false_ne_true
  · rfl

theorem beq_comm' (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  apply Bool.eq_iff_iff.2
  rw [Nat.beq_eq, Nat.beq_eq]
  exact eq_comm

theorem beq_f {a b : Nat} (h : ¬ a = b) : Nat.beq a b = false :=
  Bool.eq_false_iff.2 (by simpa [Nat.beq_eq] using h)

theorem beq_symm_false {P Q : Nat} (h : Nat.beq P Q = false) : Nat.beq Q P = false := by
  rw [Bool.eq_false_iff] at h ⊢
  intro e
  exact h (by rw [Nat.eq_of_beq_eq_true e, Nat.beq_refl])

theorem beq_t {a b : Nat} (h : a = b) : Nat.beq a b = true := by simpa [Nat.beq_eq] using h

theorem ble_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

theorem boolRec_eqS (c t e : Bool) :
    Bool.rec (motive := fun _ => Bool) e t c = (c && t || !c && e) := by
  cases c <;> simp

theorem brecB_eq (f t : Bool) (b : Bool) :
    Bool.rec (motive := fun _ => Bool) f t b = cond b t f := by
  cases b <;> rfl

theorem brec_and (x b : Bool) : (Bool.rec (motive := fun _ => Bool) false x b) = (b && x) := by
  cases b <;> rfl

theorem brec_false {α : Sort _} (f t : α) : Bool.rec (motive := fun _ => α) f t false = f := rfl

theorem brec_or (x b : Bool) : (Bool.rec (motive := fun _ => Bool) x true b) = (b || x) := by
  cases b <;> rfl

theorem brec_true {α : Sort _} (f t : α) : Bool.rec (motive := fun _ => α) f t true = t := rfl

theorem by_chunk {P : Nat → Prop} (hc : ∀ i, i < 18 → ∀ k, 32 * i ≤ k → k < 32 * i + 32 → P k) :
    ∀ k, k < 576 → P k :=
  fun k hk => hc (k / 32) (by omega) k (by omega) (by omega)

theorem cen_and {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

theorem cen_beq (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

theorem chkR_brec {e t c : Bool} (h : Bool.rec (motive := fun _ => Bool) e t c = true) :
    (c = true ∧ t = true) ∨ (c = false ∧ e = true) := by
  cases c <;> simp_all

theorem chunk_div {e q : Nat} (hq : q < 32) : (32 * e + q) / 32 = e := by omega

theorem chunk_mod {e q : Nat} (hq : q < 32) : (32 * e + q) % 32 = q := by omega

theorem decLeN (a b : Nat) : decide (a ≤ b) = Nat.ble a b := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]

theorem flatMap_single_map {α β : Type} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

theorem flatten_singletons : ∀ (l : List Nat), (l.map fun x => [x]).flatten = l
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.flatten_cons, flatten_singletons l]
    rfl

theorem fo_mono {n : Nat} {fo : Nat → Nat} (h : ∀ y, 1 ≤ y → y + 1 < n → fo y < fo (y + 1)) :
    ∀ y z, 1 ≤ y → y < z → z < n → fo y < fo z := by
  intro y z hy hyz hz
  induction z with
  | zero => omega
  | succ z ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hyz with h1 | h1
    · exact Nat.lt_trans (ih h1 (by omega)) (h z (by omega) hz)
    · subst h1
      exact h y hy hz

theorem fp3DM {k d q m : Nat} (hk : k = q * d + m) (hm : m < d) :
    k / d = q ∧ k % d = m := by
  have hd : 0 < d := by omega
  exact (Nat.div_mod_unique hd).2 ⟨by rw [hk, Nat.mul_comm]; omega, hm⟩

theorem grid_inj {W a b c d : Nat} (hc : c < W) (hd : d < W) (h : a * W + c = b * W + d) :
    a = b ∧ c = d := by
  have hW : 0 < W := by omega
  have h1 : (c + a * W) / W = (d + b * W) / W := by rw [Nat.add_comm c, Nat.add_comm d, h]
  rw [Nat.add_mul_div_right _ _ hW, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hc,
    Nat.div_eq_of_lt hd, Nat.zero_add, Nat.zero_add] at h1
  subst h1
  exact ⟨rfl, Nat.add_left_cancel h⟩

theorem imp_of_or {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  rw [ha] at h
  exact h

theorem listRec_map {α β : Type} (f : α → β) : ∀ l : List α,
    List.rec (motive := fun _ => List β) [] (fun x _ ih => f x :: ih) l = l.map f
  | [] => rfl
  | x :: l => by
    change f x :: List.rec (motive := fun _ => List β) [] (fun x _ ih => f x :: ih) l = _
    rw [listRec_map f l, List.map_cons]

theorem lkg_rec (z : Nat) (s : Nat → Nat → Nat) (n : Nat) :
    Nat.rec (motive := fun _ => Nat) z s (n + 1) = s n (Nat.rec (motive := fun _ => Nat) z s n) :=
  rfl

theorem lt_mul_of_lt {d i j : Nat} (hi : i < d) (hj : j < d) : d * i + j < d * d := by
  have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at this
  omega

theorem mmBIfF (c e : Bool) : Bool.rec (motive := fun _ => Bool) e false c = (!c && e) := by
  cases c <;> rfl

theorem mr_rec_succ {α : Sort _} (z : α) (s : Nat → α → α) (n : Nat) :
    Nat.rec (motive := fun _ => α) z s (n + 1) = s n (Nat.rec (motive := fun _ => α) z s n) := rfl

theorem nIf_beq (a b t e : Nat) :
    Bool.rec (motive := fun _ => Nat) e t (Nat.beq a b) = if a = b then t else e := by
  cases hb : Nat.beq a b
  · rw [ite_eq_right (Nat.ne_of_beq_eq_false hb)]
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true hb)]

theorem nIf_false {c : Bool} {t e : Nat} (h : c = false) : Bool.rec (motive := fun _ => Nat) e t c = e := by
  subst h
  rfl

theorem nIf_true {c : Bool} {t e : Nat} (h : c = true) : Bool.rec (motive := fun _ => Nat) e t c = t := by
  subst h
  rfl

theorem natrecW (b : Nat → Bool) : ∀ D,
    Nat.rec (motive := fun _ => Bool) true (fun j ih => b j && ih) D = true → ∀ j < D, b j = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | D + 1, h, j, hj => by
    change (b D && Nat.rec (motive := fun _ => Bool) true (fun j ih => b j && ih) D) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_ge j D with hjD | hjD
    · exact natrecW b D h.2 j hjD
    · obtain rfl : j = D := by omega
      exact h.1

theorem nbeq_eq (a b : Nat) : Nat.beq a b = (a == b) := rfl

theorem not'_eq (a : Bool) : not a = !a := by cases a <;> rfl

theorem notb_or {b c : Bool} (h : b = true → c = true) : (!b || c) = true := by
  cases b <;> simp_all

theorem oBandI {a b : Bool} (ha : a = true) (hb : b = true) : (Bool.rec false b a : Bool) = true := by
  subst ha
  exact hb

theorem ofAndT {a : Bool} (h : (a && true) = true) : a = true := by
  rwa [Bool.and_true] at h

theorem of_shift {f g : Nat → Bool} {o c : Nat} (hf : ∀ i, f i = g (Nat.add o i))
    (h : ∀ i < c, f i = true) {i : Nat} (h1 : o ≤ i) (h2 : i < o + c) : g i = true := by
  have e : Nat.add o (i - o) = i := by simp only [Nat.add_eq]; omega
  have := h (i - o) (by omega)
  rw [hf, e] at this
  exact this

theorem or'_eq (a b : Bool) : _root_.Bool.or a b = (a || b) := by cases a <;> cases b <;> rfl

theorem q125bIfF {c t e : Bool} (h : c = false) : Bool.rec (motive := fun _ => Bool) e t c = e := by
  subst h
  rfl

theorem q125bIfT {c t e : Bool} (h : c = true) : Bool.rec (motive := fun _ => Bool) e t c = t := by
  subst h
  rfl

theorem recAnd (g : Nat → Bool) : ∀ k,
    Nat.rec (motive := fun _ => Bool) true (fun l ih => Bool.rec false ih (g l)) k = true →
      ∀ l < k, g l = true
  | 0, _, l, hl => absurd hl (Nat.not_lt_zero l)
  | k + 1, h, l, hl => by
    change Bool.rec false (Nat.rec (motive := fun _ => Bool) true
      (fun l ih => Bool.rec false ih (g l)) k) (g k) = true at h
    cases hg : g k
    · rw [hg] at h
      exact absurd h Bool.false_ne_true
    · rw [hg] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · exact recAnd g k h l hl
      · exact hg

theorem recAnd_of (f : Nat → Bool) : ∀ n, (∀ i < n, f i = true) →
    Nat.rec (motive := fun _ => Bool) true
      (fun i ih => Bool.rec (motive := fun _ => Bool) false ih (f i)) n = true
  | 0, _ => rfl
  | n + 1, h => by
    change Bool.rec (motive := fun _ => Bool) false _ (f n) = true
    rw [h n (by omega)]
    exact recAnd_of f n (fun i hi => h i (by omega))

theorem recB_all (P : Nat → Bool) : ∀ n : Nat,
    Nat.rec (motive := fun _ => Bool) true (fun t ih => Bool.and ih (P t)) n = true →
      ∀ t < n, P t = true
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | n + 1, h, t, ht => by
    have h' : Bool.and (Nat.rec (motive := fun _ => Bool) true (fun t ih => Bool.and ih (P t)) n)
        (P n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
    · exact recB_all P n h'.1 t ht
    · rw [ht]
      exact h'.2

theorem rec_false {c x y : Bool} (h : Bool.rec (motive := fun _ => Bool) x y c = true)
    (hc : c = false) : x = true := by
  subst hc
  exact h

theorem rec_ifN (c : Bool) (t e : Nat) : (Bool.rec (motive := fun _ => Nat) e t c) = cond c t e := by
  cases c <;> rfl

theorem rec_mapT (f : Nat → Nat) : ∀ l : List Nat,
    List.rec (motive := fun _ => List Nat) [] (fun p _ ih => List.cons (f p) ih) l = l.map f
  | [] => rfl
  | x :: t => by
    change f x :: List.rec (motive := fun _ => List Nat) [] (fun p _ ih => List.cons (f p) ih) t = _
    rw [rec_mapT f t, List.map_cons]

theorem rec_true {c x y : Bool} (h : Bool.rec (motive := fun _ => Bool) x y c = true)
    (hc : c = true) : y = true := by
  subst hc
  exact h

theorem scanK_brec_false (t e : Bool) : Bool.rec (motive := fun _ => Bool) e t false = e := rfl

theorem sk_and4 {a b c d : Bool} (h : Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false d c) b) a =
      true) : a = true ∧ b = true ∧ c = true ∧ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem slj_idx {d r t k : Nat} (ht : t < r) (hk : k < d) : d * t + k < d * r := by
  have : d * (t + 1) ≤ d * r := Nat.mul_le_mul_left d ht
  rw [Nat.mul_succ] at this
  omega

theorem spk_imp {c t : Bool} (h : Bool.rec (motive := fun _ => Bool) true t c = true) :
    (!c || t) = true := by
  cases c
  · rfl
  · exact h

theorem spread_rec_succ {α : Type} (z : α) (s : Nat → α → α) (n : Nat) :
    (Nat.rec (motive := fun _ => α) z s (n + 1) : α) = s n (Nat.rec (motive := fun _ => α) z s n) :=
  rfl

theorem strict_inj {n : Nat} {P : Nat → Nat} (h : ∀ i, i + 1 < n → P i < P (i + 1)) :
    ∀ x < n, ∀ y < n, P x = P y → x = y := by
  have hlt : ∀ i k, i + k + 1 < n → P i < P (i + k + 1) := by
    intro i k
    induction k with
    | zero => exact h i
    | succ k ih => exact fun hk => Nat.lt_trans (ih (by omega)) (h _ (by omega))
  intro x hx y hy e
  rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
  · have e : x + (y - x - 1) + 1 = y := by omega
    have := hlt x (y - x - 1) (by omega)
    rw [e] at this
    omega
  · exact hxy
  · have e : y + (x - y - 1) + 1 = x := by omega
    have := hlt y (x - y - 1) (by omega)
    rw [e] at this
    omega

section

theorem and_of {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h

theorem bcontra {b : Bool} (hb : b = false) (h : b = true) : False := by
  rw [hb] at h
  cases h

theorem beq_join {A B V : Nat} (h1 : Nat.beq A V = true) (h2 : Nat.beq B V = true) :
    Nat.beq A B = true := by
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
  exact Nat.beq_refl V

theorem beq_one_nIf (c : Bool) : Nat.beq 1 (Bool.rec (motive := fun _ => Nat) 0 1 c) = c := by
  cases c <;> rfl

theorem bif_not (c : Bool) : cond c false true = !c := by cases c <;> rfl

theorem brec_presG {Q : Nat → Prop} {x y : Nat} (c : Bool) (hx : Q x) (hy : Q y) :
    Q (Bool.rec (motive := fun _ => Nat) x y c) := by
  cases c
  · exact hx
  · exact hy

theorem ctr_strict {P S : Nat → Nat} {N : Nat}
    (h : ∀ k, k + 1 < N → P (S k) < P (S (k + 1))) : ∀ a b, a < b → b < N → P (S a) < P (S b) := by
  intro a b hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with hab | rfl
    · exact Nat.lt_trans (ih hab (by omega)) (h b hb)
    · exact h a hb

theorem false_ne {P : Prop} (h : false = true) : P := absurd h (by decide)

theorem holderSev_nIf_lt {c : Bool} {t e n : Nat} (ht : t < n) (he : e < n) :
    Bool.rec (motive := fun _ => Nat) e t c < n := by
  cases c
  · exact he
  · exact ht

theorem idx_div {kG j k : Nat} (hk : k < kG) : (kG * j + k) / kG = j := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]

theorem lanes_dm133 {i j : Nat} (hj : j < 133) : (133 * i + j) / 133 = i ∧ (133 * i + j) % 133 = j :=
  ⟨by omega, by omega⟩

/-- Mapping over a list transported along an equality of element types maps the transported
function. -/
theorem map_cast_list {α β γ : Type} (h : α = β) (l : List α) (f : β → γ) :
    (cast (congrArg List h) l).map f = l.map fun a => f (cast h a) := by
  cases h
  rfl

theorem mono_lt {f : Nat → Nat} {n : Nat}
    (hs : ∀ i, i + 1 < n → f i < f (i + 1)) :
    ∀ {i j : Nat}, i < j → j < n → f i < f j
  | _, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | i, j + 1, h, hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact Nat.lt_trans (mono_lt hs h (by omega)) (hs j hj)
    · exact hs i hj

theorem mono_of_inc {N : Nat} {TP : Nat → Nat} (hinc : ∀ i, i + 1 < N → TP i < TP (i + 1)) :
    ∀ j i, i < j → j < N → TP i < TP j
  | 0, i, h, _ => by omega
  | j + 1, i, h, hj => by
    by_cases e : i = j
    · subst e; exact hinc i hj
    · exact Nat.lt_trans (mono_of_inc hinc j i (by omega) (by omega)) (hinc j hj)

theorem nIf_beq_eq_ite (a i : Nat) :
    Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 1) (Nat.beq a i) =
      if a = i then 1 else 0 := by
  by_cases h : a = i
  · subst h
    rw [Nat.beq_refl, ite_eq_left_iff.2 (fun h => absurd rfl h)]
  · have : Nat.beq a i = false := by
      cases e : Nat.beq a i
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) h
    rw [this, ite_eq_right_iff.2 (fun h' => absurd h' h)]

theorem nIf_eq (c : Bool) (t e : Nat) : Bool.rec (motive := fun _ => Nat) e t c = if c then t else e := by
  cases c <;> rfl

theorem not_true_or (b : Bool) : (!true || b) = b := by cases b <;> rfl

theorem nrec_presG {Q : Nat → Prop} {x : Nat} {s : Nat → Nat → Nat} (hx : Q x)
    (hs : ∀ i a, Q a → Q (s i a)) : ∀ m, Q (Nat.rec (motive := fun _ => Nat) x s m)
  | 0 => hx
  | m + 1 => hs m _ (nrec_presG hx hs m)

theorem of_decide_inst {p : Prop} {i : Decidable p} (h : @decide p i = true) : p :=
  @of_decide_eq_true p i h

theorem of_off {P f : Nat → Bool} {o c : Nat} (hf : ∀ i, f i = P (Nat.add o i))
    (h : ∀ i < c, f i = true) {i : Nat} (h1 : o ≤ i) (h2 : i < o + c) : P i = true := by
  have e : Nat.add o (i - o) = i := by simp only [Nat.add_eq]; omega
  have := h (i - o) (by omega)
  rw [hf, e] at this
  exact this

theorem one_nIf (c : Bool) :
    Nat.beq (nat_lit 1) (Bool.rec (motive := fun _ => Nat) (nat_lit 0) (nat_lit 1) c) = c := by
  cases c <;> rfl

theorem size_pair {α : Type} (x y : α) : (#[x, y]).size = 2 := rfl

theorem spread_rec_inv {α : Type} (z : α) (F : Nat → α → α) (P : Nat → α → Prop) (h0 : P 0 z)
    (hs : ∀ n a, P n a → P (n + 1) (F n a)) : ∀ n, P n (Nat.rec (motive := fun _ => α) z F n) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => exact hs n _ ih

theorem wit_beq_one_zero : Nat.beq 1 0 = false := rfl

end

end CFSG

end

namespace CFSG.KC.J3Tk

public theorem nLEf {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  rcases Nat.lt_or_ge b a with h' | h'
  · exact h'
  · have : Nat.ble a b = true := Nat.ble_eq_true_of_le h'
    rw [h] at this
    exact absurd this Bool.false_ne_true

end CFSG.KC.J3Tk

namespace CFSG.KS.SporSch

public theorem mod_mulAddG {kG j k : Nat} (hk : k < kG) : (kG * j + k) % kG = k := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

end CFSG.KS.SporSch
