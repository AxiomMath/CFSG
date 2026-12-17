module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Set.Nat
public import Init.Classical
public import Init.Core
public import Init.Data.Array.Basic
public import Init.Data.Array.Count
public import Init.Data.Bool
public import Init.Data.List.Basic
public import Init.Data.List.Count
public import Init.Data.List.Lemmas
public import Init.Data.List.Range
public import Init.GetElem
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Data.Set.Card`

Lemmas about notions from `Mathlib.Data.Set.Card` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_le_ncard_of_forall_mem {Q : Type*} [Finite Q] {S : Set Q} (h : ∀ q, q ∈ S) :
    Nat.card Q ≤ S.ncard := by
  rw [← Set.ncard_univ]
  exact Set.ncard_le_ncard fun q _ => h q

theorem exists_ne_neg_of_two_lt_ncard {α : Type*} [Neg α] {Ψ : Set α} (h : 2 < Ψ.ncard) :
    ∃ x ∈ Ψ, ∃ y ∈ Ψ, y ≠ x ∧ y ≠ -x := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Ψ.ncard ≠ 0)
  by_contra hcon
  push Not at hcon
  have hsub : Ψ ⊆ {x, -x} := fun y hy => by
    by_cases h1 : y = x
    · exact Or.inl h1
    · exact Or.inr (hcon x hx y hy h1)
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({x, -x} : Set α).ncard ≤ 2 := (Set.ncard_insert_le x {-x}).trans (by simp)
  omega

theorem exists_third_of_ncard_three {α : Type*} {s : Set α} (hs : s.ncard = 3) {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ c ∈ s, c ≠ a ∧ c ≠ b ∧ ∀ x ∈ s, x = a ∨ x = b ∨ x = c := by
  have hsub : ({a, b} : Set α) ⊆ s := by
    intro x hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have h1 : (s \ {a, b}).ncard = 1 := by
    rw [Set.ncard_sdiff hsub, hs, Set.ncard_pair hab]
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp h1
  have hcm : c ∈ s \ {a, b} := by rw [hc]; rfl
  refine ⟨c, hcm.1, fun h => hcm.2 (Or.inl h), fun h => hcm.2 (Or.inr h), fun x hx => ?_⟩
  by_cases hxab : x ∈ ({a, b} : Set α)
  · rcases hxab with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · have : x ∈ s \ {a, b} := ⟨hx, hxab⟩
    rw [hc] at this
    exact Or.inr (Or.inr this)

theorem le_ncard_of_inj {α : Type*} {s : Set α} {n : ℕ} (f : ℕ → α) (hf : ∀ i < n, f i ∈ s)
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j) (hs : s.Finite) : n ≤ s.ncard := by
  have hsub : f '' Set.Iio n ⊆ s := by
    rintro _ ⟨i, hi, rfl⟩
    exact hf i hi
  have hinj' : Set.InjOn f (Set.Iio n) := fun i hi j hj e => hinj i hi j hj e
  have hc : (f '' Set.Iio n).ncard = n := by
    rw [hinj'.ncard_image, Set.ncard_Iio_nat]
  calc n = (f '' Set.Iio n).ncard := hc.symm
    _ ≤ s.ncard := Set.ncard_le_ncard hsub hs

theorem ncard_filter_range (p : ℕ → Bool) (n : ℕ) :
    {i | i < n ∧ p i = true}.ncard = ((List.range n).filter p).length := by
  classical
  have hset : {i | i < n ∧ p i = true} = ↑(((List.range n).filter p).toFinset) := by
    ext i
    simp
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]

theorem ncard_fin_mem {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    {i : Fin n | i.val ∈ l}.ncard = l.length := by
  rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun i _ => i.val)
  · intro i hi
    simpa using hi
  · intro i j _ _ h
    exact Fin.ext h
  · intro x hx
    rw [Finset.mem_coe, List.mem_toFinset] at hx
    exact ⟨⟨x, hlt x hx⟩, hx, rfl⟩

theorem ncard_four {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Set α).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hcd]
  · simp [hbc, hbd]
  · simp [hab, hac, had]

theorem ncard_four_le {G : Type*} (a b c d : G) : ({a, b, c, d} : Set G).ncard ≤ 4 := by
  classical
  have : ({a, b, c, d} : Set G) = ↑({a, b, c, d} : Finset G) := by simp
  rw [this, Set.ncard_coe_finset]
  exact Finset.card_le_four

theorem ncard_mul_eq_ncard_mul {α β : Type*} [Finite α] [Finite β] (r : α → β → Prop)
    {s : Set α} {t : Set β} {m n : ℕ} (hm : ∀ a ∈ s, {b | b ∈ t ∧ r a b}.ncard = m)
    (hn : ∀ b ∈ t, {a | a ∈ s ∧ r a b}.ncard = n) : s.ncard * m = t.ncard * n := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Set.ncard_eq_toFinset_card' s, Set.ncard_eq_toFinset_card' t]
  refine Finset.card_mul_eq_card_mul r (fun a ha => ?_) (fun b hb => ?_)
  · rw [← hm a (Set.mem_toFinset.1 ha), Set.ncard_eq_toFinset_card']
    congr 1
    ext b
    simp [Finset.mem_bipartiteAbove]
  · rw [← hn b (Set.mem_toFinset.1 hb), Set.ncard_eq_toFinset_card']
    congr 1
    ext a
    simp [Finset.mem_bipartiteBelow]

theorem ncard_pair_le {α : Type*} (a b : α) : ({a, b} : Set α).ncard ≤ 2 :=
  (Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton])

theorem ncard_pairs {α β : Type*} [Finite α] [Finite β] (s : Set α) (F : α → Set β) (c : ℕ)
    (hF : ∀ a ∈ s, (F a).ncard = c) :
    {p : α × β | p.1 ∈ s ∧ p.2 ∈ F p.1}.ncard = s.ncard * c := by
  classical
  have : Fintype ↥s := Fintype.ofFinite _
  let e : ↥{p : α × β | p.1 ∈ s ∧ p.2 ∈ F p.1} ≃ Σ a : ↥s, ↥(F a) :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩
      invFun := fun q => ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  have hc : ∀ a : ↥s, Nat.card ↥(F a) = c := fun a => by
    rw [Nat.card_coe_set_eq]
    exact hF a a.2
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
  simp only [hc, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

theorem ncard_range_eq_of_iff {α β γ : Type*} (f : α → β) (g : α → γ)
    (h : ∀ a b, f a = f b ↔ g a = g b) : (Set.range f).ncard = (Set.range g).ncard := by
  refine Set.ncard_congr (s := Set.range f) (t := Set.range g)
    (fun y hy => g (Classical.choose hy)) ?_ ?_ ?_
  · intro y hy
    exact ⟨Classical.choose hy, rfl⟩
  · intro y z hy hz hEq
    have hf : f (Classical.choose hy) = f (Classical.choose hz) := (h _ _).2 hEq
    rw [← Classical.choose_spec hy, hf, Classical.choose_spec hz]
  · intro b hb
    obtain ⟨a, rfl⟩ := hb
    refine ⟨f a, ⟨a, rfl⟩, ?_⟩
    exact (h _ _).1 (Classical.choose_spec (show f a ∈ Set.range f from ⟨a, rfl⟩))

theorem ne_of_ncard_four {α : Type*} {a b c d : α} (h : ({a, b, c, d} : Set α).ncard = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hle : ∀ s : Set α, ∀ x : α, (insert x s).ncard ≤ s.ncard + 1 :=
    fun s x => Set.ncard_insert_le x s
  have h3 : ({c, d} : Set α).ncard ≤ 2 := by
    have := hle {d} c
    rw [Set.ncard_singleton] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
  · rw [Set.insert_eq_of_mem (by simp)] at h
    have := hle {c, d} a
    omega
  · rw [show ({a, b, a, d} : Set α) = {b, a, d} by ext; simp] at h
    have := hle {a, d} b
    have := hle {d} a
    rw [Set.ncard_singleton] at this
    omega
  · rw [show ({a, b, c, a} : Set α) = {b, c, a} by ext; simp] at h
    have := hle {c, a} b
    have := hle {a} c
    rw [Set.ncard_singleton] at this
    omega
  · rw [show ({a, b, b, d} : Set α) = {a, b, d} by ext; simp] at h
    have := hle {b, d} a
    have := hle {d} b
    rw [Set.ncard_singleton] at this
    omega
  · rw [show ({a, b, c, b} : Set α) = {a, b, c} by ext; simp; tauto] at h
    have := hle {b, c} a
    have := hle {c} b
    rw [Set.ncard_singleton] at this
    omega
  · rw [show ({a, b, c, c} : Set α) = {a, b, c} by ext; simp] at h
    have := hle {b, c} a
    have := hle {c} b
    rw [Set.ncard_singleton] at this
    omega

section

open Subgroup
variable {G : Type*} [Group G]

theorem exists_conj_fixed [Finite G] {T : Set G} {e : G} (he : e ^ 3 = 1)
    (hT : ∀ x ∈ T, e * x * e⁻¹ ∈ T) (h3 : ¬ 3 ∣ T.ncard) : ∃ x ∈ T, e * x * e⁻¹ = x := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fintype T := Fintype.ofFinite T
  let f : Function.End T := fun x => ⟨e * x * e⁻¹, hT x x.2⟩
  have he3 : e * e * e = 1 := by rw [← he, pow_three, mul_assoc]
  have hf3 : f ^ 3 ^ 1 = 1 := by
    funext x
    apply Subtype.ext
    change e * (e * (e * (x : G) * e⁻¹) * e⁻¹) * e⁻¹ = x
    calc e * (e * (e * (x : G) * e⁻¹) * e⁻¹) * e⁻¹ = (e * e * e) * x * (e * e * e)⁻¹ := by
          group
      _ = x := by rw [he3]; group
  have hmod := Equiv.Perm.card_fixedPoints_modEq (α := T) hf3
  have hcard : Fintype.card T = T.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [hcard] at hmod
  have hpos : 0 < Fintype.card (Function.fixedPoints f) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (Function.fixedPoints f)) with h0 | h0
    · rw [h0] at hmod
      exact absurd (Nat.modEq_zero_iff_dvd.mp hmod) h3
    · exact h0
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

end

section

variable {G : Type*} [Group G]

omit [Group G] in
theorem ncard_triple {a b c : G} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set G).ncard = 3 :=
  Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩

end

section

variable {I : Type*}

theorem encard_singleton_le_two (i : I) : ({i} : Set I).encard ≤ 2 := by
  rw [Set.encard_singleton]
  norm_num

end

section

variable {ι : Type*}

theorem pair_encard_le_two (i j : ι) : ({i, j} : Set ι).encard ≤ 2 := by
  refine (Set.encard_insert_le _ _).trans ?_
  rw [Set.encard_singleton]
  norm_num

end

section

theorem ct_univ_bool : (Set.univ : Set Bool).ncard = 2 := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]

lemma eq_pair_of_ncard_eq_two {α : Type*} {s : Set α} {a : α}
    (hs : s.ncard = 2) (ha : a ∈ s) : ∃ b, b ≠ a ∧ s = {a, b} := by
  rw [Set.ncard_eq_two] at hs
  obtain ⟨x, y, hxy, rfl⟩ := hs
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with h | h
  · rw [h]; exact ⟨y, hxy.symm, rfl⟩
  · rw [h]; exact ⟨x, hxy, Set.pair_comm x y⟩

theorem mem_of_nodup_of_ncard_le {n : ℕ} {S : Set (Equiv.Perm (Fin n))}
    {L : List (Equiv.Perm (Fin n))} (hL : L.Nodup) (hS : ∀ x ∈ L, x ∈ S)
    (hlen : S.ncard ≤ L.length) : ∀ y ∈ S, y ∈ L := by
  classical
  have hsub : (L.toFinset : Set (Equiv.Perm (Fin n))) ⊆ S := fun x hx =>
    hS x (List.mem_toFinset.mp hx)
  have hcard : S.ncard ≤ (L.toFinset : Set (Equiv.Perm (Fin n))).ncard := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hL]
    exact hlen
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)
  intro y hy
  have : y ∈ (L.toFinset : Set (Equiv.Perm (Fin n))) := by rw [heq]; exact hy
  exact List.mem_toFinset.mp this

theorem ncard_eq_length_of_nodup {α : Type*} {S : Set α} {L : List α} (hL : L.Nodup)
    (h : ∀ x, x ∈ S ↔ x ∈ L) : S.ncard = L.length := by
  classical
  have : S = (L.toFinset : Set α) := by
    ext x
    rw [h x, Finset.mem_coe, List.mem_toFinset]
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hL]

theorem ncard_le_three {α : Type*} (a b c : α) : ({a, b, c} : Set α).ncard ≤ 3 := by
  refine (Set.ncard_insert_le _ _).trans ?_
  refine (Nat.succ_le_succ (Set.ncard_insert_le _ _)).trans ?_
  rw [Set.ncard_singleton]

theorem ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x | P x}.ncard = (Finset.univ.filter P).card := by
  rw [Set.ncard_eq_toFinset_card']
  simp

theorem s1611e3_nine_eq_pair_of_ncard_two {α : Type*} {s : Set α} {a b : α}
    (hs : s.ncard = 2) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : s = {a, b} := by
  obtain ⟨Y₁, Y₂, -, hYset⟩ := Set.ncard_eq_two.1 hs
  rw [hYset] at ha hb ⊢
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · rw [ha, ← hb]
  · rw [← ha, ← hb, Set.pair_comm]
  · exact absurd (ha.trans hb.symm) hab

theorem size_filter_ncard {α : Type*} [Inhabited α] (T : Array α) (p : α → Bool) :
    (T.filter p).size = ({i : ℕ | i < T.size ∧ p T[i]! = true} : Set ℕ).ncard := by
  have hmap : (List.range T.size).map (fun k => T[k]!) = T.toList := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [getElem!_pos T i (by simpa using h1)]
      simp
  have hset : ({i : ℕ | i < T.size ∧ p T[i]! = true} : Set ℕ) =
      ↑((Finset.range T.size).filter fun d => p T[d]! = true) := by
    ext d
    simp
  rw [← Array.countP_eq_size_filter, ← Array.countP_toList, List.countP_eq_length_filter, ← hmap,
    List.filter_map, List.length_map, hset, Set.ncard_coe_finset]
  simp only [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  simp

section

variable {V : Type*} [CommGroup V] [Finite V]

omit [CommGroup V] [Finite V] in
theorem eq_or_eq_of_ncard_two {s : Set V} (hs : s.ncard = 2) {x y p : V} (hx : x ∈ s)
    (hy : y ∈ s) (hxy : x ≠ y) (hp : p ∈ s) : p = x ∨ p = y := by
  obtain ⟨q, r, hqr, rfl⟩ := Set.ncard_eq_two.mp hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hp
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hp with rfl | rfl <;> simp_all

end

end

end CFSG
