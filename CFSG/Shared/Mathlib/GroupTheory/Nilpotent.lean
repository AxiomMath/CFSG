module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.Defs

namespace CFSG.StandardType.E6Dep

public lemma zmod_neg_eq_add : ∀ x : ZMod 3, -x = x + x := by
  decide +kernel

end CFSG.StandardType.E6Dep

namespace CFSG.Walter.Huppert
open scoped Pointwise commutatorElement
variable {X : Type*} [Group X] [Finite X] {p : ℕ} [hp : Fact p.Prime]

public theorem exists_mem_normalizer_not_mem {Q P : Subgroup X} (hP : IsPGroup p P) (hQP : Q ≤ P)
    (hne : Q ≠ P) : ∃ t ∈ P, t ∈ Subgroup.normalizer (Q : Set X) ∧ t ∉ Q := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hlt : Q.subgroupOf P < ⊤ := by
    refine lt_of_le_of_ne le_top fun h => hne ?_
    exact le_antisymm hQP (Subgroup.subgroupOf_eq_top.mp h)
  have hgrow := Group.normalizerCondition_of_isNilpotent (G := P) _ hlt
  obtain ⟨t, htN, htQ⟩ := exists_mem_notMem_of_lt hgrow
  rw [← Subgroup.subgroupOf_normalizer_eq hQP, Subgroup.mem_subgroupOf] at htN
  exact ⟨t, t.2, htN, fun h => htQ (Subgroup.mem_subgroupOf.mpr h)⟩

end CFSG.Walter.Huppert

namespace CFSG

public theorem neg_zmod2 (a : ZMod 2) : -a = a := by
  revert a
  decide

end CFSG

namespace CFSG

public lemma zmod_neg_one_mul : ∀ a : ZMod 3, (-1 : ZMod 3) * a = -a := by decide

end CFSG

namespace CFSG

public theorem neg_one_ne_one_zmod_three : (-1 : ZMod 3) ≠ 1 := by decide

end CFSG

namespace CFSG

public theorem zmod_three_cases : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = -1 := by decide

end CFSG

namespace CFSG

public lemma ggQ2x_neg_eq_self_zero : ∀ a : ZMod 3, -a = a → a = 0 := by decide

end CFSG

namespace CFSG.StandardType

public lemma ggQ2xT_neg_two_mul (a : ZMod 3) : -(2 * a) = a := by
  revert a; decide +kernel

end CFSG.StandardType

namespace CFSG.RankThree.PartTwo.Late
variable {G : Type*} [Group G] [Finite G]

public theorem exists_mem_normalizer_not_mem_of_lt {p : ℕ} [Fact p.Prime] {P Q : Subgroup G}
    (hQ : IsPGroup p Q) (hPQ : P < Q) :
    ∃ x ∈ Q, x ∉ P ∧ x ∈ Subgroup.normalizer (P : Set G) := by
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hlt : P.subgroupOf Q < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hPQ.not_ge fun x hx => ?_
    have hx' : (⟨x, hx⟩ : Q) ∈ P.subgroupOf Q := by
      rw [htop]
      trivial
    exact Subgroup.mem_subgroupOf.mp hx'
  obtain ⟨y, hyN, hyP⟩ :=
    exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent (G := Q) _ hlt)
  refine ⟨y, y.2, fun h => hyP (Subgroup.mem_subgroupOf.mpr h), ?_⟩
  have hy : y ∈ (Subgroup.normalizer (P : Set G)).subgroupOf Q := by
    rw [Subgroup.subgroupOf_normalizer_eq hPQ.le]
    exact hyN
  exact Subgroup.mem_subgroupOf.mp hy

end CFSG.RankThree.PartTwo.Late

namespace CFSG.StandardType

public lemma c2sp_sq_pm (x : ZMod 3) (h : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases h with h | h <;> rw [h] <;> decide

end CFSG.StandardType

namespace CFSG

public lemma omm_sign_eq (z : ZMod 3) (hz : z ≠ 0) : z = 1 ∨ z = -1 := by
  decide +revert

end CFSG

namespace CFSG

public theorem eq_one_or_of_ne_zero {a : ZMod 3} (ha : a ≠ 0) : a = 1 ∨ a = -1 := by
  revert a
  decide

end CFSG

namespace CFSG

public theorem zmod_sq_eq_one : ∀ x : ZMod 3, x * x = 1 → x = 1 ∨ x = -1 := by decide

end CFSG

namespace CFSG.LargeExtraspecial
open Subgroup
variable {G : Type*} [Group G]

public theorem exists_mem_normalizer_not_mem_of_lt [Finite G] {P S₀ : Subgroup G}
    (hP : IsPGroup 2 P) (hlt : S₀ < P) :
    ∃ x ∈ P, x ∉ S₀ ∧ x ∈ normalizer (S₀ : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent P := hP.isNilpotent
  have hlt' : S₀.subgroupOf P < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hlt.not_ge fun x hx => ?_
    have hx' : (⟨x, hx⟩ : P) ∈ S₀.subgroupOf P := by
      rw [htop]
      trivial
    exact mem_subgroupOf.mp hx'
  obtain ⟨y, hyN, hyP⟩ :=
    exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent (G := P) _ hlt')
  refine ⟨y, y.2, fun h => hyP (mem_subgroupOf.mpr h), ?_⟩
  have hy : y ∈ (normalizer (S₀ : Set G)).subgroupOf P := by
    rw [subgroupOf_normalizer_eq hlt.le]
    exact hyN
  exact mem_subgroupOf.mp hy

end CFSG.LargeExtraspecial

namespace CFSG.StandardType.FF81.RootFusionLin

public theorem mat_neg_eq {d : ℕ} (X : Matrix (Fin d) (Fin d) (ZMod 2)) : -X = X := by
  ext i j; exact CharTwo.neg_eq (X i j)

end CFSG.StandardType.FF81.RootFusionLin
