module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5S888PH0
import CFSG.Mathlib.Algebra.Group.Basic

public section

open Subgroup

namespace CFSG.OddStandard.SmallF3.Omega

variable {H X : Type} [Group H] [Group X] {z : H} {K : Fin 4 → Subgroup H}

private lemma s888_sq_mem_zpowers (hq : Sec5B517Quad K z) {i : Fin 4} {u : H}
    (hu : u ∈ K i) (h4 : u ^ 4 = 1) : u * u ∈ zpowers z := by
  rcases hq.sq_of_pow4 hu h4 with h | h
  · rw [h]
    exact (zpowers z).one_mem
  · rw [h]
    exact Subgroup.mem_zpowers z

theorem planeV_comm (hq : Sec5B517Quad K z) (α : H →* X) (hker : α.ker = zpowers z) :
    ∀ a ∈ planeV hq α, ∀ b ∈ planeV hq α, a * b = b * a := by
  intro a ha b hb
  rw [planeV, Subgroup.mem_map] at ha hb
  obtain ⟨q, hqmem, hqa⟩ := ha
  obtain ⟨r, hrmem, hrb⟩ := hb
  rw [← hqa, ← hrb]
  obtain ⟨k, hk, rfl⟩ := (Sec5B517Q8.mem_iff hq).mp hqmem
  obtain ⟨l, hl, rfl⟩ := (Sec5B517Q8.mem_iff hq).mp hrmem
  have hki : ∀ i, k i ∈ K i := fun i => (hk i).1
  have hli : ∀ i, l i ∈ K i := fun i => (hl i).1
  have hker_mem : Sec5B517Prod k * Sec5B517Prod l * (Sec5B517Prod k)⁻¹ *
      (Sec5B517Prod l)⁻¹ ∈ α.ker := by
    rw [hker, s888_prod_commutator hq hki hli]
    simp only [Sec5B517Prod]
    exact (zpowers z).mul_mem ((zpowers z).mul_mem ((zpowers z).mul_mem
      (s888_comm_mem_zpowers hq (hki 0) (hk 0).2 (hli 0) (hl 0).2)
      (s888_comm_mem_zpowers hq (hki 1) (hk 1).2 (hli 1) (hl 1).2))
      (s888_comm_mem_zpowers hq (hki 2) (hk 2).2 (hli 2) (hl 2).2))
      (s888_comm_mem_zpowers hq (hki 3) (hk 3).2 (hli 3) (hl 3).2)
  rw [comm_iff_commutator_eq_one]
  have hα : α (Sec5B517Prod k * Sec5B517Prod l * (Sec5B517Prod k)⁻¹ *
      (Sec5B517Prod l)⁻¹) = 1 := (MonoidHom.mem_ker).mpr hker_mem
  simpa only [map_mul, map_inv] using hα

theorem planeV_sq (hq : Sec5B517Quad K z) (α : H →* X) (hker : α.ker = zpowers z) :
    ∀ a ∈ planeV hq α, a * a = 1 := by
  intro a ha
  rw [planeV, Subgroup.mem_map] at ha
  obtain ⟨q, hqmem, hqa⟩ := ha
  rw [← hqa]
  obtain ⟨k, hk, rfl⟩ := (Sec5B517Q8.mem_iff hq).mp hqmem
  have hki : ∀ i, k i ∈ K i := fun i => (hk i).1
  have hker_mem : Sec5B517Prod k * Sec5B517Prod k ∈ α.ker := by
    rw [hker, sec5b517_prod_mul hq hki hki]
    simp only [Sec5B517Prod]
    exact (zpowers z).mul_mem ((zpowers z).mul_mem ((zpowers z).mul_mem
      (s888_sq_mem_zpowers hq (hki 0) (hk 0).2)
      (s888_sq_mem_zpowers hq (hki 1) (hk 1).2))
      (s888_sq_mem_zpowers hq (hki 2) (hk 2).2))
      (s888_sq_mem_zpowers hq (hki 3) (hk 3).2)
  have hα : α (Sec5B517Prod k * Sec5B517Prod k) = 1 := (MonoidHom.mem_ker).mpr hker_mem
  simpa only [map_mul] using hα

theorem planeV_decomp (hq : Sec5B517Quad K z) (α : H →* X) :
    ∀ v ∈ planeV hq α, ∃ w : Fin 4 → X, (∀ i, w i ∈ planeW hq α i) ∧
      v = w 0 * w 1 * w 2 * w 3 := by
  intro v hv
  rw [planeV, Subgroup.mem_map] at hv
  obtain ⟨q, hqmem, hqv⟩ := hv
  obtain ⟨k, hk, rfl⟩ := (Sec5B517Q8.mem_iff hq).mp hqmem
  refine ⟨fun i => α (k i), ?_, ?_⟩
  · intro i
    rw [planeW, Subgroup.mem_map]
    exact ⟨k i, ⟨Sec5B517Q8.mem_of_mem hq (hk i).1 (hk i).2, (hk i).1⟩, rfl⟩
  · rw [← hqv, Sec5B517Prod]
    simp only [map_mul]

end CFSG.OddStandard.SmallF3.Omega
