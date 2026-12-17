module

public import CFSG.HardMathSupport.Timmesfeld.Proving.CentreComponentPGroup
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public section

namespace CFSG.HardMathSupport.Solomon.Proving

open CFSG.Open

variable {Y : Type} [Group Y]

theorem conj_mem_centralizer_singleton {x g n : Y} (hx3 : x ^ 3 = 1)
    (hg : g ∈ Subgroup.normalizer ((Subgroup.zpowers x : Subgroup Y) : Set Y))
    (hn : n ∈ Subgroup.centralizer ({x} : Set Y)) :
    g * n * g⁻¹ ∈ Subgroup.centralizer ({x} : Set Y) := by
  have hxn : x * n = n * x := Subgroup.mem_centralizer_iff.mp hn x (Set.mem_singleton x)
  have hy : g * x * g⁻¹ ∈ Subgroup.zpowers x :=
    (Subgroup.mem_normalizer_iff.mp hg x).mp (Subgroup.mem_zpowers x)
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  rw [Set.mem_singleton_iff.mp hh]
  by_cases hy1 : g * x * g⁻¹ = 1
  · have hx1 : x = 1 := by
      calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
        _ = 1 := by rw [hy1]; group
    rw [hx1]
    simp
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_mem_zpowers_ne_one hx3 hy hy1)
    have hcomm : (g * x * g⁻¹) * (g * n * g⁻¹) = (g * n * g⁻¹) * (g * x * g⁻¹) := by
      calc g * x * g⁻¹ * (g * n * g⁻¹) = g * (x * n) * g⁻¹ := by group
        _ = g * (n * x) * g⁻¹ := by rw [hxn]
        _ = g * n * g⁻¹ * (g * x * g⁻¹) := by group
    have hd : Commute (g * n * g⁻¹) (g * x * g⁻¹) := hcomm.symm
    have hdx : Commute (g * n * g⁻¹) x := by
      rw [← hk]
      exact hd.zpow_right k
    exact hdx.eq.symm

theorem centralizer_subgroupOf_normalizer_normal {x : Y} (hx3 : x ^ 3 = 1) :
    ((Subgroup.centralizer ({x} : Set Y)).subgroupOf
      (Subgroup.normalizer ((Subgroup.zpowers x : Subgroup Y) : Set Y))).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact conj_mem_centralizer_singleton hx3 g.2 hn⟩

theorem glapPrimeCoreOf_centralizer_le_normalizer [Finite Y] {p : ℕ} (hp : p.Prime)
    {x : Y} (hx3 : x ^ 3 = 1) :
    GLAPPrimeCoreOf p (Subgroup.centralizer ({x} : Set Y)) ≤
      GLAPPrimeCoreOf p (Subgroup.normalizer ((Subgroup.zpowers x : Subgroup Y) : Set Y)) :=
  CFSG.HardMathSupport.Timmesfeld.Proving.GLAPPrimeCoreOf_le_of_normal_sub hp
    (OddStandard.SmallF3.HarrisU33.S4B.centralizer_le_normalizer_zpowers (ρ := x)) (centralizer_subgroupOf_normalizer_normal hx3)

end CFSG.HardMathSupport.Solomon.Proving

end
