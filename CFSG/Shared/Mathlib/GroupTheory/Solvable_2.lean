module

public import Mathlib.GroupTheory.Solvable

namespace CFSG.LocalAnalysis.RankThreeUC
open Subgroup

public lemma exists_abelian_normal {X : Type*} [Group X] [Group.IsSolvable X] [Nontrivial X] :
    ∃ A : Subgroup X, A.Normal ∧ A ≠ ⊥ ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
  classical
  have hex : ∃ n, Subgroup.derivedSeries X n = ⊥ := Group.IsSolvable.solvable
  obtain ⟨n, hn, hmin⟩ : ∃ n, Subgroup.derivedSeries X n = ⊥ ∧
      ∀ k < n, Subgroup.derivedSeries X k ≠ ⊥ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rintro rfl
    exact top_ne_bot hn
  refine ⟨Subgroup.derivedSeries X m, Subgroup.derivedSeries_normal X m,
    hmin m (Nat.lt_succ_self m), ?_⟩
  intro x hx y hy
  have hxy : _ ∈ Subgroup.derivedSeries X (m + 1) := commutator_mem_commutator hx hy
  rw [hn, mem_bot] at hxy
  exact commutatorElement_eq_one_iff_mul_comm.mp hxy

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.LieType.SteinbergBR
variable {G : Type*} {H : Type*} [Group G] [Group H]

public theorem isSolvable_map (f : G →* H) (K : Subgroup G) [Group.IsSolvable K] :
    Group.IsSolvable (K.map f) :=
  Group.isSolvable_of_surjective (f.subgroupMap_surjective K)

end CFSG.LieType.SteinbergBR

namespace CFSG.AGLEmbeddingD2.Tits.GN516.Perf

public theorem eq_bot_of_perfect_of_isSolvable {H : Type*} [Group H] [Group.IsSolvable H]
    {P : Subgroup H} (hP : ⁅P, P⁆ = P) : P = ⊥ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Subgroup.derivedSeries H n = ⊥ := Group.IsSolvable.solvable
  have key : ∀ k : ℕ, P ≤ Subgroup.derivedSeries H k := by
    intro k
    induction k with
    | zero =>
      rw [Subgroup.derivedSeries_zero]
      exact le_top
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ]
      calc P = ⁅P, P⁆ := hP.symm
        _ ≤ ⁅Subgroup.derivedSeries H k, Subgroup.derivedSeries H k⁆ :=
            Subgroup.commutator_mono ih ih
  have hPn := key n
  rw [hn] at hPn
  exact le_bot_iff.mp hPn

end CFSG.AGLEmbeddingD2.Tits.GN516.Perf

namespace CFSG

public theorem not_isSolvable_of_isSimpleGroup {H : Type*} [Group H] [IsSimpleGroup H]
    (hnc : ¬ IsMulCommutative H) : ¬ Group.IsSolvable H := fun hs =>
  hnc (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hs))

end CFSG
