
module


public import CFSG.Sporadic.Th.Max3.RelationsBase1

@[expose] public section

namespace CFSG.Sporadic.Th.Max3

open CFSG.Sporadic.Th.Native CFSG.ComponentClassification.PresentationLocal
open scoped commutatorElement

namespace AltQuot

theorem nfN_mem_Q (s : ℕ) (e : Fin 8 → ℕ) : nfN s e ∈ Q :=
  Q.mul_mem (Subgroup.pow_mem _ z_mem_Q _)
    (Subgroup.list_prod_mem _ fun g hg => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
      exact Subgroup.pow_mem _ (q_mem_Q i) _)

theorem nfAt_mem_Q (k : Fin 512) : nfAt k ∈ Q := nfN_mem_Q _ _

end AltQuot

namespace AltQuot

abbrev MQ : Type := ↥M ⧸ Q.subgroupOf M

noncomputable def proj (hQ : (Q.subgroupOf M).Normal) :
    ↥M →* MQ := QuotientGroup.mk' (Q.subgroupOf M)

theorem proj_surjective (hQ : (Q.subgroupOf M).Normal) :
    Function.Surjective (proj hQ) := QuotientGroup.mk'_surjective _

theorem proj_eq_one_iff (hQ : (Q.subgroupOf M).Normal)
    {g : ↥M} : proj hQ g = 1 ↔ (g : J) ∈ Q := QuotientGroup.eq_one_iff g

theorem proj_eq_proj_iff (hQ : (Q.subgroupOf M).Normal)
    {g h : ↥M} : proj hQ g = proj hQ h ↔ (g : J)⁻¹ * h ∈ Q := QuotientGroup.eq

theorem proj_mem_of_generators (hQ : (Q.subgroupOf M).Normal)
    {H : Subgroup MQ} (hx : proj hQ ⟨x, x_mem_M⟩ ∈ H)
    (hy : proj hQ ⟨y, y_mem_M⟩ ∈ H) (g : J) (hg : g ∈ M) :
    proj hQ ⟨g, hg⟩ ∈ H := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact hx
    · exact hy
  | one =>
    have e : proj hQ ⟨1, M.one_mem⟩ = 1 := map_one (proj hQ)
    rw [e]
    exact H.one_mem
  | mul g h hg hh ihg ihh =>
    have e : proj hQ ⟨g * h, M.mul_mem hg hh⟩ =
        proj hQ ⟨g, hg⟩ * proj hQ ⟨h, hh⟩ := by
      rw [← map_mul]
      rfl
    rw [e]
    exact H.mul_mem ihg ihh
  | inv g hg ih =>
    have e : proj hQ ⟨g⁻¹, M.inv_mem hg⟩ = (proj hQ ⟨g, hg⟩)⁻¹ := by
      rw [← map_inv]
      rfl
    rw [e]
    exact H.inv_mem ih

end AltQuot

open AltQuot

namespace AltQuot

end AltQuot

end CFSG.Sporadic.Th.Max3
