module

public import CFSG.Sporadic.SuzRecog.ModelGroupsChecks
public import CFSG.Certificates.NativeSchreierCard
public import CFSG.Certificates.NativeSchreierLowerBound
import CFSG.Certificates.Kernel.Spor.RawTreeDefs
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.Sporadic.SuzRecog.ModelGroups

open Subgroup CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native CFSG.Certificates
  CFSG.Certificates.Native CFSG.Sporadic.SuzRecog.ModelGroupsCheck

section Generic

variable {G : Type*} [Group G]

theorem card_le_mul_of_cover [Finite G] {H K : Subgroup G} {m : ℕ} (c : Fin m → G)
    (hc : ∀ h ∈ H, ∃ i, (c i)⁻¹ * h ∈ K) : Nat.card H ≤ m * Nat.card K := by
  choose f hf using fun h : H => hc h h.2
  let F : H → Fin m × K := fun h => (f h, ⟨(c (f h))⁻¹ * h, hf h⟩)
  have hF : Function.Injective F := by
    intro x y hxy
    have h1 : f x = f y := congrArg Prod.fst hxy
    have h2 : (c (f x))⁻¹ * (x : G) = (c (f y))⁻¹ * y := congrArg (fun p => (p.2 : G)) hxy
    rw [h1] at h2
    exact Subtype.ext (mul_left_cancel h2)
  calc Nat.card H ≤ Nat.card (Fin m × K) := Nat.card_le_card_of_injective F hF
    _ = m * Nat.card K := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]

theorem card_eq_two_mul [Finite G] {H K : Subgroup G} (hKH : K ≤ H) {a : G} (ha : a ∈ H)
    (hx : ∀ b ∈ H, b ∈ K ↔ a * b ∉ K) : Nat.card H = 2 * Nat.card K := by
  have ha' : a ∉ K := by
    have := (hx 1 (one_mem _)).1 (one_mem _)
    rwa [mul_one] at this
  apply le_antisymm
  · refine card_le_mul_of_cover ![1, a⁻¹] fun h hh => ?_
    by_cases hk : h ∈ K
    · exact ⟨0, by simpa using hk⟩
    · refine ⟨1, ?_⟩
      by_contra hc
      exact hk ((hx h hh).2 (by simpa using hc))
  · refine mul_card_le_of_inv_mul_mem hKH ![1, a⁻¹] (fun i => ?_) (fun i j hij => ?_)
    · fin_cases i
      · exact one_mem _
      · exact inv_mem ha
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (by simpa using hij) ha'
      · exact absurd (by simpa using hij) ha'
      · rfl

theorem mem_zpowers_of_orderOf_eq_three {x y : G} (hx : orderOf x = 3) :
    y ∈ zpowers x ↔ y = 1 ∨ y = x ∨ y = x * x := by
  classical
  have hfin : IsOfFinOrder x := orderOf_pos_iff.1 (by rw [hx]; norm_num)
  rw [hfin.mem_zpowers_iff_mem_range_orderOf, hx, Finset.mem_image]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [Finset.mem_range] at hn
    interval_cases n
    · exact Or.inl (pow_zero x)
    · exact Or.inr (Or.inl (pow_one x))
    · exact Or.inr (Or.inr (pow_two x))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp, pow_zero _⟩
    · exact ⟨1, by simp, pow_one _⟩
    · exact ⟨2, by simp, pow_two _⟩

end Generic

theorem rep_conjA {g a : Array ℕ} {G A : Equiv.Perm (Fin 1782)} (hg : Rep 1782 g G)
    (ha : Rep 1782 a A) : Rep 1782 (conjA g a) (G * A * G⁻¹) := by
  rw [mul_assoc]
  exact rep_compA hg (rep_compA ha (KS.Raw.rep_invCand hg))

theorem commA_iff {g h : Array ℕ} {G H : Equiv.Perm (Fin 1782)} (hg : Rep 1782 g G)
    (hh : Rep 1782 h H) : commA g h = true ↔ G * H = H * G :=
  eqA_iff (rep_compA hg hh) (rep_compA hh hg)

theorem inZ_iff {r x : Array ℕ} {R X : Equiv.Perm (Fin 1782)} (hr : Rep 1782 r R)
    (hx : Rep 1782 x X) : inZ r x = true ↔ X = R ∨ X = R * R := by
  rw [inZ, Bool.or_eq_true, eqA_iff hx hr, eqA_iff hx (rep_compA hr hr)]

theorem rep_of_eqA {t u : Array ℕ} {G : Equiv.Perm (Fin 1782)} (he : eqA 1782 t u = true)
    (hu : Rep 1782 u G) : Rep 1782 t G := fun x => by
  have := allLt_spec he x.2
  rw [beq_iff_eq] at this
  rw [this, hu x]

theorem getElem!_ofFn_arr {m : ℕ} (f : Fin m → Array ℕ) {i : ℕ} (hi : i < m) :
    (Array.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by simpa using hi), Array.getElem_ofFn]

theorem range_four {α : Type*} (a b c d : α) : Set.range ![a, b, c, d] = {a, b, c, d} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

theorem le_card_closure_of_chainLowOK {S : Array (Array ℕ)} {k : ℕ} {base : List ℕ}
    {W : Array (List ℤ)} {orbits : List ℕ} (hk : k ≤ S.size) (hb : base.Nodup)
    (hlt : ∀ b ∈ base, b < 1782) (h : chainLowOK S k base W orbits = true)
    (gs : Fin k → Equiv.Perm (Fin 1782)) (hgs : ∀ i : Fin k, Rep 1782 S[(i : ℕ)]! (gs i)) :
    orbits.prod ≤ Nat.card (closure (Set.range gs)) := by
  simp only [chainLowOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hc, horb⟩ := h
  let bs : List (Fin 1782) := base.pmap (fun b hb => ⟨b, hb⟩) hlt
  have hbs : (bs.map Fin.val).toArray = base.toArray := by
    congr 1
    simp [bs, List.map_pmap]
  have hbn : bs.Nodup := List.Nodup.pmap (fun _ _ _ _ e => congrArg Fin.val e) hb
  rw [← hbs] at hc horb
  have hcard := rawOrbitSizes_prod_le_card
    (chainArrays_ofArrays (n := 1782) (hn := by norm_num) (k := k) (hk := hk) (hb := hbn)
      (W := W) (chainCheckFacts hc).strong_inv) hc
  rw [horb] at hcard
  have hrep : ∀ i : Fin k, permOfArr 1782 S[(i : ℕ)]! = gs i := fun i =>
    Rep.unique (rep_permOfArr ((chainCheckFacts hc).strong_inv i (by omega))).1 (hgs i)
  have hsub : closure (Set.range gs) = (RawSchreierDatum.ofArrays 1782 (by norm_num) S k hk bs hbn
      W).originalSubgroup := by
    rw [RawSchreierDatum.originalSubgroup]
    congr 1
    ext g
    simp only [Set.mem_range, Set.mem_ofPred_eq, RawSchreierDatum.mem_ofArrays_original]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, hrep i⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, (hrep ⟨i, hi⟩).symm⟩
  rw [hsub]
  exact hcard

end CFSG.Sporadic.SuzRecog.ModelGroups
