module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Combinatorics.Colex
public import Init.Classical
public import Init.Core
public import Init.Data.AC
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Range
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.IsFormallyReal

/-!
# Supplementary lemmas for `Mathlib.Algebra.BigOperators.Group.Finset.Defs`

Lemmas about notions from `Mathlib.Algebra.BigOperators.Group.Finset.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem cast_prod_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (s : Finset ℕ) (g : ℕ → ℕ) :
    ((∏ i ∈ s, (q ^ g i - 1) : ℕ) : ℤ) = ∏ i ∈ s, ((q : ℤ) ^ g i - 1) := by
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq)]
  push_cast
  rfl

theorem count_sum_blocks (h : Nat → Nat) : ∀ n,
    ∑ w ∈ Finset.range n, ∑ t ∈ Finset.range 64, h (64 * w + t) = ∑ y ∈ Finset.range (64 * n), h y
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, count_sum_blocks h n, Nat.mul_succ, Finset.sum_range_add]

theorem eq_zero_of_sum_mul_self_eq_zero {I : Type*} {S : Finset I} {v : I → ℤ}
    (h : ∑ i ∈ S, v i * v i = 0) {i : I} (hi : i ∈ S) : v i = 0 :=
  mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp h
    i hi)

theorem fold_sum (g : ℕ → ℕ) : ∀ n, Nat.fold n (fun j _ acc => acc + g j) 0 =
    ∑ j ∈ Finset.range n, g j
  | 0 => by rw [Nat.fold_zero, Finset.sum_range_zero]
  | n + 1 => by
    rw [Nat.fold_succ, Finset.sum_range_succ, ← fold_sum g n]

theorem foldl_range_add (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun s j => s + f j) 0 = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl

theorem foldr_add_range (c : Nat → Nat) :
    ∀ n s : Nat, (List.range n).foldr (fun k s => s + c k) s = s + ∑ k ∈ Finset.range n, c k
  | 0, s => by simp
  | n + 1, s => by
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, foldr_add_range c n,
      Finset.sum_range_succ]
    ring

theorem foldr_sum (g : ℕ → ℕ) : ∀ c a,
    (List.range c).foldr (fun k s => Nat.add s (g k)) a = a + ∑ k ∈ Finset.range c, g k
  | 0, a => by simp
  | c + 1, a => by
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, foldr_sum g c,
      Finset.sum_range_succ]
    change a + g c + _ = _
    omega

lemma geom_sum_mul_nat {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑ i ∈ Finset.range n, m ^ i) * (m - 1) = m ^ n - 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hdiv : m - 1 ∣ m ^ n - 1 := by
      simpa using Nat.pow_sub_one_dvd_pow_sub_one m (m := 1) (k := n) (by simp)
    rw [Nat.geomSum_eq (by omega : 2 ≤ m) n, Nat.div_mul_cancel hdiv]

theorem geom_two_pow (x t : ℕ) (hx : 1 ≤ x) : (x - 1) * (∑ j ∈ Finset.range t, x ^ j) + 1 = x ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ]
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    simp
    ring

theorem length_filter_range (p : ℕ → Bool) : ∀ n,
    ((List.range n).filter p).length = ∑ j ∈ Finset.range n, if p j = true then 1 else 0
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, length_filter_range p n,
      Finset.sum_range_succ]
    cases h : p n <;> simp [h]

theorem natRec_sum (f : ℕ → ℕ) : ∀ k : ℕ,
    Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + f j) k = ∑ j ∈ Finset.range k, f j
  | 0 => rfl
  | k + 1 => by
    rw [Finset.sum_range_succ, ← natRec_sum f k]

theorem prodZpowSum {G ι : Type*} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

theorem prod_map_toList12 {α : Type*} [Inhabited α] (L : Array α) (f : α → ℕ) :
    (L.toList.map f).prod = ∏ j ∈ Finset.range L.size, f L[j]! := by
  rw [Finset.prod_range fun j => f L[j]!, ← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, Array.getElem_toList, List.getElem_ofFn]
    rw [getElem!_pos L n (by simpa using h1)]

theorem prod_zpow_eq {G : Type*} [CommGroup G] (g : G) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, g ^ f i = g ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

theorem recSum (f : ℕ → ℕ) : ∀ n,
    Nat.rec (motive := fun _ => ℕ) (nat_lit 0) (fun m acc => Nat.add acc (f m)) n =
      ∑ m ∈ Finset.range n, f m
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, ← recSum f n]
    rfl

theorem rec_sum (f : ℕ → ℕ) : ∀ m, (Nat.rec (motive := fun _ => ℕ) 0
    (fun i acc => Nat.add acc (f i)) m : ℕ) = ∑ t ∈ Finset.range m, f t
  | 0 => rfl
  | m + 1 => by
    rw [Finset.sum_range_succ, ← rec_sum f m]
    rfl

theorem sub_one_mul_geom {Q : ℕ} (hQ : 1 ≤ Q) (p : ℕ) :
    (Q - 1) * (∑ i ∈ Finset.range p, Q ^ i) = Q ^ p - 1 := by
  have h : ((Q : ℤ) - 1) * (∑ i ∈ Finset.range p, (Q : ℤ) ^ i) = (Q : ℤ) ^ p - 1 := by
    rw [mul_comm, geom_sum_mul]
  have hQp : 1 ≤ Q ^ p := Nat.one_le_pow _ _ hQ
  zify [hQ, hQp]
  exact h

theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

theorem sum_pairs (f : ℕ → ℕ) : ∀ n,
    ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) = ∑ j ∈ Finset.range (2 * n), f j
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_pairs f n, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_assoc]

theorem sum_range_list {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ r ∈ Finset.range n, f r = ((List.range n).map f).sum :=
  rfl

theorem sum_range_shift (f : ℕ → ℤ) (d : ℕ) (h : f d = f 0) :
    ∑ i ∈ Finset.range d, f (i + 1) = ∑ i ∈ Finset.range d, f i := by
  have h1 := Finset.sum_range_succ f d
  have h2 := Finset.sum_range_succ' f d
  linarith

theorem sum_range_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sum_slices (f : ℕ → ℕ) (n : ℕ) : ∀ m,
    ∑ x ∈ Finset.range (n * m), f x = ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range n, f (n * k + i)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_slices f n m, Finset.sum_range_succ]

theorem sum_two_pow_lt {n : ℕ} {C : Finset ℕ} (hC : C ⊆ Finset.range n)
    (hne : C ≠ Finset.range n) : ∑ j ∈ C, 2 ^ j < 2 ^ n - 1 := by
  obtain ⟨i, hi, hiC⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hC, hne⟩)
  have h1 : ∑ j ∈ C, 2 ^ j ≤ ∑ j ∈ (Finset.range n).erase i, 2 ^ j :=
    Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_erase.mpr
      ⟨fun h => hiC (h ▸ hj), hC hj⟩)
  have h2 := Finset.sum_erase_add (Finset.range n) (fun j => 2 ^ j) hi
  have h3 : ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := by
    rw [Nat.geomSum_eq (le_refl 2)]
    simp
  have h4 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  omega

theorem testBit_sum_of_mem {J' : Finset ℕ} {j : ℕ} (hj : j ∈ J') :
    (∑ i ∈ J', 2 ^ i).testBit j = true := by
  have h := Finset.toFinset_bitIndices_sum_two_pow J'
  have : j ∈ (∑ i ∈ J', 2 ^ i).bitIndices.toFinset := by rw [h]; exact hj
  rw [List.mem_toFinset, Nat.mem_bitIndices] at this
  exact this

theorem zpow_finsetSum_frame {G ι : Type*} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add, ih]

theorem zpow_finset_sum {G : Type*} [CommGroup G] (a : G) {ι : Type*} (s : Finset ι)
    (f : ι → ℤ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  refine Finset.induction_on s (by simp) fun x s hx ih => ?_
  rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]

theorem zpow_sum_finset {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι) (f : ι → ℤ) (a : G) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add, ih]

section

open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

theorem exists_unit_of_sum_mul_self_eq_one {R : Finset ι} {b : ι → ℤ}
    (h : ∑ φ ∈ R, b φ * b φ = 1) :
    ∃ η ∈ R, (b η = 1 ∨ b η = -1) ∧ ∀ φ ∈ R, φ ≠ η → b φ = 0 := by
  obtain ⟨η, hηR, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h]; norm_num :
    ∑ φ ∈ R, b φ * b φ ≠ 0)
  have hsplit := Finset.add_sum_erase R (fun φ => b φ * b φ) hηR
  have hrest : 0 ≤ ∑ φ ∈ R.erase η, b φ * b φ := Finset.sum_nonneg fun φ _ => mul_self_nonneg _
  have hη1 : 1 ≤ b η * b η := by
    have hb : b η ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    rcases lt_or_gt_of_ne hb with h' | h' <;> nlinarith
  have hηeq : b η * b η = 1 := by linarith
  have hzero : ∑ φ ∈ R.erase η, b φ * b φ = 0 := by linarith
  refine ⟨η, hηR, ?_, fun φ hφ hφη => ?_⟩
  · have h1 : b η ≤ 1 := by nlinarith
    have h2 : -1 ≤ b η := by nlinarith
    have hb : b η ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    omega
  · exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun φ _ =>
      mul_self_nonneg (b φ)).mp hzero φ (Finset.mem_erase.mpr ⟨hφη, hφ⟩))

end

section

theorem digits_eq_of_sum_eq {C C' : Finset ℕ} (h : ∑ j ∈ C, 2 ^ j = ∑ j ∈ C', 2 ^ j) :
    C = C' := by
  have h1 := congrArg (fun k => k.bitIndices.toFinset) h
  simpa only [Finset.toFinset_bitIndices_sum_two_pow] using h1

theorem e6TwoLangComp_prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G] (s : Finset ι)
    (f : ι → ℤ) (x : G) : ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

theorem eF1_list_prod_pow
                                      {Γ : Type*} [Monoid Γ] (z : Γ) (N n : ℕ) :
    ((List.range n).map fun i => z ^ N ^ i).prod = z ^ (∑ i ∈ Finset.range n, N ^ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.sum_range_succ, pow_add]
    simp

theorem foldl_add_range (f : ℕ → ℕ) (n a : ℕ) :
    (List.range n).foldl (fun acc j => acc + f j) a = a + ∑ j ∈ Finset.range n, f j := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
    simp [add_assoc]

theorem int_sq_sum_eq_zero_all_zero_pf39
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℤ)
    (hsum : Finset.sum s (fun i => z i * z i) = 0) :
    ∀ i, i ∈ s → z i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro i hi
      simp at hi
  | @insert a s ha ih =>
      intro i hi
      have hnonneg_a : 0 ≤ z a * z a := by
        simpa [pow_two] using (sq_nonneg (z a))
      have hnonneg_s : 0 ≤ Finset.sum s (fun j => z j * z j) := by
        exact Finset.sum_nonneg (by
          intro j _hj
          simpa [pow_two] using (sq_nonneg (z j)))
      have hsplit : z a * z a + Finset.sum s (fun j => z j * z j) = 0 := by
        simpa [Finset.sum_insert ha, add_assoc, add_left_comm, add_comm] using hsum
      have hsq_a : z a * z a = 0 := by
        nlinarith
      have hsq_s : Finset.sum s (fun j => z j * z j) = 0 := by
        nlinarith
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact sq_eq_zero_iff.mp (by simpa [pow_two] using hsq_a)
      · exact ih hsq_s i hi'

theorem int_sum_even_of_fixedPointFree_involution
    {I : Type*} [DecidableEq I]
    (s : Finset I) (zVal : I → ℤ) (c : I → I)
    (hmem : ∀ i, i ∈ s → c i ∈ s)
    (hinv : ∀ i, i ∈ s → c (c i) = i)
    (hneq : ∀ i, i ∈ s → c i ≠ i)
    (hz : ∀ i, i ∈ s → zVal (c i) = zVal i) :
    ∃ z : ℤ, s.sum zVal = 2 * z := by
  classical
  have hsumMod : ((s.sum zVal : ℤ) : ZMod 2) = 0 := by
    have hcast : ((s.sum zVal : ℤ) : ZMod 2) =
        ∑ x ∈ s, ((zVal x : ℤ) : ZMod 2) := by
      simp
    rw [hcast, ← Finset.sum_attach]
    refine Finset.sum_involution
      (s := Finset.univ)
      (f := fun x : {x // x ∈ s} => ((zVal x : ℤ) : ZMod 2))
      (g := fun x _ => ⟨c x, hmem x x.2⟩) ?_ ?_ ?_ ?_
    · intro x _
      change ((zVal (x : I) : ℤ) : ZMod 2) +
          ((zVal (c (x : I)) : ℤ) : ZMod 2) = 0
      rw [hz x x.2]
      exact CharTwo.add_self_eq_zero _
    · intro x _ _ hfix
      exact hneq x x.2 (congrArg Subtype.val hfix)
    · intro x _
      simp
    · intro x _
      ext
      exact hinv x x.2
  have hEven : Even (s.sum zVal : ℤ) :=
    (ZMod.intCast_eq_zero_iff_even).1 hsumMod
  rcases hEven with ⟨z, hz⟩
  exact ⟨z, by omega⟩

theorem j4n_foldr_range {f : Nat → Nat → Nat} {g : Nat → Nat}
    (hf : ∀ i s, f i s = s + g i) : ∀ n s : Nat,
    (List.range n).foldr f s = s + ∑ i ∈ Finset.range n, g i
  | 0, s => by simp
  | n + 1, s => by
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil,
      j4n_foldr_range hf n (f n s), hf, Finset.sum_range_succ]
    omega

theorem kgLangS1ALinCoreAux_prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G]
    (s : Finset ι) (y : G) (e : ι → ℤ) :
    s.prod (fun i => y ^ e i) = y ^ s.sum e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add]

lemma lqKindA_sum_subtype {M : Type*} [AddCommMonoid M] (c : List ℕ) (f : ℕ → M) :
    (∑ x ∈ c.toFinset, f x) = ∑ x : {x // x ∈ c}, f x.1 := by
  rw [← Finset.sum_coe_sort c.toFinset f]
  let e : {x // x ∈ c.toFinset} ≃ {x // x ∈ c} :=
    { toFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
      invFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl }
  exact Fintype.sum_equiv e (fun x => f x.1) (fun x => f x.1) (fun x => rfl)

theorem mul_pow_of_commutator_central {G : Type*} [Group G]
    {x y z : G} (hyx : y * x = x * y * z) (hzx : z * x = x * z) (hzy : z * y = y * z) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * z ^ (∑ i ∈ Finset.range n, i) := by
  have hz : ∀ m : ℕ, y ^ m * x = x * y ^ m * z ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc y ^ (m + 1) * x = y * (y ^ m * x) := by rw [pow_succ', mul_assoc]
        _ = y * (x * y ^ m * z ^ m) := by rw [ih]
        _ = (y * x) * y ^ m * z ^ m := by group
        _ = x * y * z * y ^ m * z ^ m := by rw [hyx]
        _ = x * y * (z * y ^ m) * z ^ m := by group
        _ = x * y * (y ^ m * z) * z ^ m := by
            rw [(Commute.pow_right (show Commute z y from hzy) m).eq]
        _ = x * y ^ (m + 1) * z ^ (m + 1) := by rw [pow_succ', pow_succ']; group
  induction n with
  | zero => simp
  | succ n ih =>
    set t := ∑ i ∈ Finset.range n, i with ht
    have hzxt : Commute (z ^ t) x := Commute.pow_left hzx _
    have hzyt : Commute (z ^ (n + t)) y := Commute.pow_left hzy _
    rw [Finset.sum_range_succ, ← ht]
    calc (x * y) ^ (n + 1) = (x * y) ^ n * (x * y) := pow_succ _ _
      _ = x ^ n * y ^ n * z ^ t * (x * y) := by rw [ih]
      _ = x ^ n * y ^ n * (z ^ t * x) * y := by group
      _ = x ^ n * y ^ n * (x * z ^ t) * y := by rw [hzxt.eq]
      _ = x ^ n * (y ^ n * x) * z ^ t * y := by group
      _ = x ^ n * (x * y ^ n * z ^ n) * z ^ t * y := by rw [hz n]
      _ = x ^ (n + 1) * y ^ n * z ^ (n + t) * y := by rw [pow_succ, pow_add]; group
      _ = x ^ (n + 1) * y ^ n * (z ^ (n + t) * y) := by group
      _ = x ^ (n + 1) * y ^ n * (y * z ^ (n + t)) := by rw [hzyt.eq]
      _ = x ^ (n + 1) * y ^ (n + 1) * z ^ (t + n) := by rw [pow_succ, add_comm n t]; group

theorem prod_map_range {S : Type*} [CommMonoid S] (g : ℕ → S) (n : ℕ) :
    ((List.range n).map g).prod = ∏ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
      Finset.prod_range_succ]; simp

theorem prod_range_two_mul {M : Type*} [CommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∏ j ∈ Finset.range (2 * n), g j = ∏ i ∈ Finset.range n, (g (2 * i) * g (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, mul_assoc]

theorem prod_sub_one_le (Q : ℕ) (s : Finset ℕ) (e : ℕ → ℕ) :
    ∏ i ∈ s, (Q ^ e i - 1) ≤ Q ^ ∑ i ∈ s, e i := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun _ _ => Nat.sub_le _ _

theorem prod_zpow_sum_ab {C : Type} [CommGroup C] {ι : Type*}
    (s : Finset ι) (a : C) (c : ι → ℤ) :
    ∏ j ∈ s, a ^ c j = a ^ ∑ j ∈ s, c j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add, ih]

theorem sk_rec_add (a : ℕ) (f : ℕ → ℕ) : ∀ n : ℕ,
    Nat.rec (motive := fun _ => ℕ) a (fun i acc => Nat.add acc (f i)) n =
      a + ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, ← Nat.add_assoc, ← sk_rec_add a f n]
    rfl

theorem slj_bound {d : ℕ} {u v : ℕ → ℕ} (hu : ∀ k < d, u k < 5) (hv : ∀ k < d, v k < 5) :
    ∑ k ∈ Finset.range d, u k * v k ≤ 16 * d := by
  calc _ ≤ ∑ _k ∈ Finset.range d, 16 := Finset.sum_le_sum fun k hk => by
          have h1 := hu k (Finset.mem_range.1 hk)
          have h2 := hv k (Finset.mem_range.1 hk)
          have h3 : u k * v k ≤ 4 * 4 := Nat.mul_le_mul (by omega) (by omega)
          omega
    _ = 16 * d := by simp [Nat.mul_comm]

theorem sum_pow_two_eq_pred {n : ℕ} {T : Finset ℕ} (hT : ∀ b ∈ T, b < n) :
    (∑ b ∈ T, 2 ^ b = 2 ^ n - 1) ↔ T = Finset.range n := by
  have hrange : ∑ b ∈ Finset.range n, 2 ^ b = 2 ^ n - 1 := by
    have := Nat.geomSum_eq (le_refl 2) n
    simpa using this
  constructor
  · intro h
    refine Finset.geomSum_injective (le_refl 2) ?_
    show (∑ b ∈ T, 2 ^ b) = ∑ b ∈ Finset.range n, 2 ^ b
    rw [h, hrange]
  · rintro rfl
    exact hrange

open Finset in
theorem sum_range_mul_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n a b : ℕ}
    (h : n = b * a) : ∑ j ∈ range n, f j = ∑ i ∈ range a, ∑ j ∈ range b, f (b * i + j) := by
  subst h
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

section

open scoped Pointwise symmDiff
variable {Ω : Type*} {A : Type*} [Fintype Ω] [DecidableEq Ω] [CommGroup A] {t : Ω → A}

omit [Fintype Ω] in
theorem prod_symmDiff_eq (ht : ∀ a, t a * t a = 1) (I J : Finset Ω) :
    ∏ a ∈ I ∆ J, t a = (∏ a ∈ I, t a) * ∏ a ∈ J, t a := by
  have h1 := Finset.prod_inter_mul_prod_sdiff I J t
  have h2 := Finset.prod_inter_mul_prod_sdiff J I t
  rw [Finset.inter_comm J I] at h2
  have h3 : ∏ a ∈ I ∆ J, t a = (∏ a ∈ I \ J, t a) * ∏ a ∈ J \ I, t a := by
    rw [Finset.symmDiff_def]
    exact Finset.prod_union disjoint_sdiff_sdiff
  have h4 : (∏ a ∈ I ∩ J, t a) * ∏ a ∈ I ∩ J, t a = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => ht a
  rw [h3, ← h1, ← h2]
  calc (∏ a ∈ I \ J, t a) * ∏ a ∈ J \ I, t a
      = ((∏ a ∈ I ∩ J, t a) * ∏ a ∈ I ∩ J, t a) * ((∏ a ∈ I \ J, t a) * ∏ a ∈ J \ I, t a) := by
        rw [h4, one_mul]
    _ = _ := by ac_rfl

end

end

end CFSG
