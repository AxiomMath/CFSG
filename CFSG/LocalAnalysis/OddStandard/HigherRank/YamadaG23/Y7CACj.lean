module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.G2Three.FrameDefs
public import CFSG.GroupTheory.LocalCores.Components

public section

namespace CFSG.OddStandard.HigherRank.YamadaG23

open Subgroup CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement

variable {Γ : Type} [Group Γ]

theorem y7c_mem_conjSub {g x : Γ} {Y : Subgroup Γ} : x ∈ conjSub g Y ↔ g⁻¹ * x * g ∈ Y := by
  unfold conjSub
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h
    exact ⟨g⁻¹ * x * g, h, by simp [MulAut.conj_apply, mul_assoc]⟩

theorem y7c_mul_mem_conjSub {g y : Γ} {Y : Subgroup Γ} (hy : y ∈ Y) :
    g * y * g⁻¹ ∈ conjSub g Y := by
  rw [y7c_mem_conjSub]
  simpa [mul_assoc] using hy

theorem y7c_conjSub_le {g : Γ} {H K : Subgroup Γ} (h : H ≤ K) : conjSub g H ≤ conjSub g K := by
  unfold conjSub
  exact Subgroup.map_mono h

theorem y7c_conjSub_eq_of_normal {Y : Subgroup Γ} [Y.Normal] (g : Γ) : conjSub g Y = Y := by
  ext x
  rw [y7c_mem_conjSub]
  constructor
  · intro h
    simpa [mul_assoc] using Subgroup.Normal.conj_mem' ‹Y.Normal› _ h g⁻¹
  · intro h
    simpa [mul_assoc] using Subgroup.Normal.conj_mem' ‹Y.Normal› _ h g

theorem y7c_isComponent_conjSub {K : Subgroup Γ} (hK : CFSG.IsComponent K) (g : Γ) :
    CFSG.IsComponent (conjSub g K) := by
  unfold conjSub
  exact CFSG.LocalCores.isComponent_map_mulEquiv (MulAut.conj g) hK

end CFSG.OddStandard.HigherRank.YamadaG23
