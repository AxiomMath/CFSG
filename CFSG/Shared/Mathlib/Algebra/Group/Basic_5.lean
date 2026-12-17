module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Defs
import CFSG.Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Finsupp

namespace CFSG.RankThree.PartTwo.Census.Exceptional

public theorem eq_one_of_mem_closure {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → G) (e₀ : G)
    (y : ι → G) (hee : ∀ i j, Commute (e i) (e j)) (he3 : ∀ i, e i ^ 3 = 1)
    (hy : ∀ i j, i ≠ j → Commute (y i) (e j)) (hy₀ : ∀ i, Commute (y i) e₀)
    (hyi : ∀ i, ¬ Commute (y i) (e i)) (h : e₀ ∈ Subgroup.closure (Set.range e)) : e₀ = 1 := by
  set H := Subgroup.closure (Set.range e)
  have hpair : (Set.range e).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact hee i j
  have hHc : IsMulCommutative H := Subgroup.isMulCommutative_closure hpair
  have hcomm : ∀ a b : H, a * b = b * a := fun a b => mul_comm' a b
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := hcomm }
  let e' : ι → H := fun i => ⟨e i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hgen : Subgroup.closure (Set.range e') = ⊤ := by
    rw [eq_top_iff, ← Subgroup.closure_closure_coe_preimage (k := Set.range e)]
    refine Subgroup.closure_mono ?_
    rintro x ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  obtain ⟨a, ha⟩ := Subgroup.exists_of_mem_closure_range e' ⟨e₀, h⟩
    (hgen ▸ Subgroup.mem_top _)
  have hfac : ∀ i, e' i ^ a i = 1 := by
    intro i
    set C : Subgroup H := (Subgroup.centralizer ({y i} : Set G)).subgroupOf H
    have hC : ∀ j, j ≠ i → e' j ^ a j ∈ C := fun j hj => by
      refine C.zpow_mem ?_ _
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
      exact ((hy i j (Ne.symm hj)).eq).symm
    have hC0 : (⟨e₀, h⟩ : H) ∈ C := by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
      exact (hy₀ i).eq.symm
    have hprod : (∏ j ∈ Finset.univ.erase i, e' j ^ a j) ∈ C :=
      Subgroup.prod_mem C fun j hj => hC j (Finset.ne_of_mem_erase hj)
    have hsplit := Finset.mul_prod_erase Finset.univ (fun j => e' j ^ a j) (Finset.mem_univ i)
    have hi : e' i ^ a i ∈ C := by
      have e1 : e' i ^ a i = (⟨e₀, h⟩ : H) * (∏ j ∈ Finset.univ.erase i, e' j ^ a j)⁻¹ := by
        rw [ha, ← hsplit, mul_inv_cancel_right]
      rw [e1]
      exact C.mul_mem hC0 (C.inv_mem hprod)
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff] at hi
    by_cases h3 : (3 : ℤ) ∣ a i
    · exact Subtype.ext (by
        rw [Subgroup.coe_zpow, Subgroup.coe_one]
        exact zpow_eq_one_of_three_dvd (he3 i) h3)
    · exfalso
      refine hyi i (commute_of_commute_zpow (he3 i) h3 ?_)
      have : (((e' i ^ a i : H)) : G) = e i ^ a i := Subgroup.coe_zpow _ _ _
      rw [← this]
      exact hi.symm
  have : (⟨e₀, h⟩ : H) = 1 := by
    rw [ha]
    exact Finset.prod_eq_one fun i _ => hfac i
  exact congrArg Subtype.val this

end CFSG.RankThree.PartTwo.Census.Exceptional
