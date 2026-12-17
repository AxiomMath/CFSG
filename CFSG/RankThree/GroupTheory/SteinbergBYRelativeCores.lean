module

public import CFSG.RankThree.GroupTheory.SteinbergBYAlphaTransport
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.RankThree.GroupTheory.SteinbergBY

open CFSG CFSG.RankThree.GroupTheory

variable {G : Type*} [Group G]

theorem inSubgroup_pCore_le (p : ℕ) (X : Subgroup G) : inSubgroup (pCore p) X ≤ X :=
  Subgroup.map_subtype_le _

theorem normalizer_le_normalizer_inSubgroup_pCore (p : ℕ) (X : Subgroup G) :
    Subgroup.normalizer (X : Set G) ≤ Subgroup.normalizer (inSubgroup (pCore p) X : Set G) :=
  fun _ hg => mem_normalizer_of_map_conj_eq' (by
    rw [map_inSubgroup_pCore, map_conj_eq_of_mem_normalizer' hg])

theorem inf_inSubgroup_pCore_le {p : ℕ} {X Y : Subgroup G} (hYX : Y ≤ X) :
    Y ⊓ inSubgroup (pCore p) X ≤ inSubgroup (pCore p) Y :=
  le_inSubgroup_pCore ((LocalAnalysis.GorensteinLyons.isPGroup_inSubgroup_pCore p X).to_le inf_le_right) inf_le_left
    fun _ hy => mem_normalizer_inf_of_mem (Subgroup.le_normalizer hy)
      (LocalAnalysis.GorensteinLyons.le_normalizer_inSubgroup_pCore p X (hYX hy))

theorem inSubgroup_pCore_mono {p : ℕ} {X Y : Subgroup G} (hYX : Y ≤ X)
    (hXY : X ≤ Subgroup.normalizer (Y : Set G)) :
    inSubgroup (pCore p) Y ≤ inSubgroup (pCore p) X :=
  le_inSubgroup_pCore (LocalAnalysis.GorensteinLyons.isPGroup_inSubgroup_pCore p Y) ((inSubgroup_pCore_le p Y).trans hYX)
    (hXY.trans (normalizer_le_normalizer_inSubgroup_pCore p Y))

theorem inSubgroup_pCore_eq_inf {p : ℕ} {X Y : Subgroup G} (hYX : Y ≤ X)
    (hXY : X ≤ Subgroup.normalizer (Y : Set G)) :
    inSubgroup (pCore p) Y = Y ⊓ inSubgroup (pCore p) X :=
  le_antisymm (le_inf (inSubgroup_pCore_le p Y) (inSubgroup_pCore_mono hYX hXY))
    (inf_inSubgroup_pCore_le hYX)

theorem inSubgroup_pCore_top (p : ℕ) : inSubgroup (pCore p) (⊤ : Subgroup G) = pCore p G := by
  rw [inSubgroup, ← pCore_map_iso p (Subgroup.topEquiv (G := G))]
  rfl

theorem map_subtype_inSubgroup_pCore_centralizer (p : ℕ) (C : Subgroup G) (b : C) :
    (inSubgroup (pCore p) (Subgroup.centralizer ({b} : Set C))).map C.subtype =
      inSubgroup (pCore p) (C ⊓ Subgroup.centralizer ({(b : G)} : Set G)) := by
  rw [map_inSubgroup_pCore_of_injective p C.subtype C.subtype_injective,
    map_subtype_centralizer]

end CFSG.RankThree.GroupTheory.SteinbergBY

end

namespace CFSG.LocalAnalysis.EvenBN.U5.Data
open Subgroup
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_le_normalizer_centerIn (D : Subgroup G) :
    normalizer (D : Set G) ≤ normalizer (CFSG.centerIn D : Set G) := fun _ hg =>
  mem_normalizer_inf_of_mem hg (normalizer_le_centralizer_normalizer D hg)

end CFSG.LocalAnalysis.EvenBN.U5.Data

namespace CFSG.RankThree.PartTwo.Sec11.Item1115Bypass

public theorem isPGroup_closure_pair {M : Type*} [Group M] {σ τ : M} (hστ : σ * τ = τ * σ)
    (hσ3 : σ ^ 3 = 1) (hτ3 : τ ^ 3 = 1) : IsPGroup 3 (Subgroup.closure ({σ, τ} : Set M)) := by
  intro g
  obtain ⟨m, n, hg⟩ := exists_zpow_mul_zpow_of_mem_closure_pair hστ g.2
  refine ⟨1, Subtype.ext ?_⟩
  have hc : Commute (σ ^ m) (τ ^ n) := Commute.zpow_zpow hστ m n
  have h1 : (σ ^ m) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hσ3, one_zpow]
  have h2 : (τ ^ n) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hτ3, one_zpow]
  rw [Subgroup.coe_pow, pow_one, hg, hc.mul_pow, h1, h2, mul_one, Subgroup.coe_one]

end CFSG.RankThree.PartTwo.Sec11.Item1115Bypass
