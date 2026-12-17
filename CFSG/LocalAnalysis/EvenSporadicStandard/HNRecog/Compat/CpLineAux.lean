module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Graph
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Vert
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section4

open Section3

variable {G : Type} [Group G]

private instance elem2Nontrivial : Nontrivial (Elem2 2) where
  exists_pair_ne := ⟨1, Multiplicative.ofAdd (fun _ : Fin 2 => (1 : ZMod 2)), by
    intro h
    have h' := congrFun (congrArg Multiplicative.toAdd h) 0
    exact (zero_ne_one (α := ZMod 2)) h'⟩

private instance elem2KleinFour : IsKleinFour (Elem2 2) where
  card_four := natCard_elem2_two
  exponent_two := by
    rw [Monoid.exponent_eq_prime_iff (p := 2) (by norm_num)]
    intro g hg
    exact orderOf_eq_prime (by rw [pow_two]; exact Section3.elem2_sq g) hg

theorem cp_isKleinFour_elem2 : IsKleinFour (Elem2 2) := inferInstance

private theorem closure_three_eq_pair {X : Type*} [Group X] {u v : X} (hu : u * u = 1)
    (hv : v * v = 1) (huv : u * v = v * u) :
    Subgroup.closure ({u, v, u * v} : Set X) = Subgroup.closure ({u, v} : Set X) := by
  have humem : u ∈ ({u, v} : Set X) := by simp
  have hvmem : v ∈ ({u, v} : Set X) := by simp
  have humem' : u ∈ ({u, v, u * v} : Set X) := by simp
  have hvmem' : v ∈ ({u, v, u * v} : Set X) := by simp
  apply le_antisymm
  · intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact Subgroup.subset_closure humem
      · exact Subgroup.subset_closure hvmem
      · exact (Subgroup.closure ({u, v} : Set X)).mul_mem
          (Subgroup.subset_closure humem) (Subgroup.subset_closure hvmem)
    | one => exact (Subgroup.closure ({u, v} : Set X)).one_mem
    | mul a b _ _ ha hb => exact (Subgroup.closure ({u, v} : Set X)).mul_mem ha hb
    | inv a _ ha => exact (Subgroup.closure ({u, v} : Set X)).inv_mem ha
  · intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact Subgroup.subset_closure humem'
      · exact Subgroup.subset_closure hvmem'
    | one => exact (Subgroup.closure ({u, v, u * v} : Set X)).one_mem
    | mul a b _ _ ha hb => exact (Subgroup.closure ({u, v, u * v} : Set X)).mul_mem ha hb
    | inv a _ ha => exact (Subgroup.closure ({u, v, u * v} : Set X)).inv_mem ha

private theorem isKleinFour_closure_three_comm {X : Type*} [Group X] {u v : X}
    (hu : u * u = 1) (hv : v * v = 1) (huv : u * v = v * u)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) (hne : u ≠ v) :
    IsKleinFour (Subgroup.closure ({u, v, u * v} : Set X)) := by
  have hEq := closure_three_eq_pair hu hv huv
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact Monster.B.GSide.natCard_closure_pair hu hv huv hu1 hv1 hne
  · have hsquare : ∀ x : ↥(Subgroup.closure ({u, v, u * v} : Set X)), x * x = 1 := by
      intro x
      have hx : (x : X) ∈ Subgroup.closure ({u, v} : Set X) := by
        rw [← hEq]
        exact x.2
      rw [mem_closure_pair_of_invol hu hv huv] at hx
      apply Subtype.ext
      change (x : X) * (x : X) = 1
      rcases hx with h | h | h | h
      · rw [h, one_mul]
      · rw [h]; exact hu
      · rw [h]; exact hv
      · rw [h]
        calc u * v * (u * v) = u * (v * u) * v := by group
          _ = u * (u * v) * v := by rw [← huv]
          _ = u * u * (v * v) := by group
          _ = 1 := by rw [hu, hv, mul_one]
    apply Nat.dvd_antisymm
    · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      intro x
      rw [pow_two]
      exact hsquare x
    · let U : ↥(Subgroup.closure ({u, v, u * v} : Set X)) :=
        ⟨u, Subgroup.subset_closure (by simp)⟩
      have hU1 : U ≠ 1 := by
        intro h
        exact hu1 (by simpa [U] using congrArg Subtype.val h)
      have hUord : orderOf U = 2 :=
        orderOf_eq_prime (by rw [pow_two]; exact hsquare U) hU1
      have := Monoid.order_dvd_exponent U
      rwa [hUord] at this

theorem cp_isLine_of_comm {c u v : G} (hc : c ≠ 1) (hcu : IsConj c u) (hcv : IsConj c v)
    (hcuv : IsConj c (u * v)) (hu : u * u = 1) (hv : v * v = 1) (huv : u * v = v * u)
    (hne : u ≠ v) : IsLine c {u, v, u * v} := by
  have hu1 : u ≠ 1 := fun h => hc (isConj_one_left.mp (h ▸ hcu))
  have hv1 : v ≠ 1 := fun h => hc (isConj_one_left.mp (h ▸ hcv))
  have huv_ne_u : u * v ≠ u := by
    intro h
    refine hv1 ?_
    calc v = u⁻¹ * (u * v) := (inv_mul_cancel_left u v).symm
      _ = u⁻¹ * u := by rw [h]
      _ = 1 := inv_mul_cancel u
  have huv_ne_v : u * v ≠ v := by
    intro h
    refine hu1 ?_
    calc u = (u * v) * v⁻¹ := (mul_inv_cancel_right u v).symm
      _ = v * v⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel v
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hcu
    · exact hcv
    · exact hcuv
  · rw [Set.ncard_eq_three]
    exact ⟨u, v, u * v, hne, huv_ne_u.symm, huv_ne_v.symm, rfl⟩
  · have : IsKleinFour (Subgroup.closure ({u, v, u * v} : Set G)) :=
      isKleinFour_closure_three_comm hu hv huv hu1 hv1 hne
    exact IsKleinFour.nonempty_mulEquiv

end CFSG.EvenSporadicStandard.HNRecog.Section4
