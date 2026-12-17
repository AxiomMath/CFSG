module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Harada.Eichler

public section

namespace CFSG.EvenSporadicStandard.HNRecog.HaradaLA

open Subgroup

@[expose] def EichU (w : V6) : Subgroup (Equiv.Perm V6) where
  carrier := {g | ∃ u : V6, bil u w = 0 ∧ ∀ x, g x = eichF w u x}
  mul_mem' := by
    rintro g h ⟨u, hu, hg⟩ ⟨u', hu', hh⟩
    refine ⟨u + u', by rw [bil_add_left, hu, hu', add_zero], fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hh, hg, eichF_comp hu hu']
  one_mem' := ⟨0, bil_zero_left w, fun x => (eichF_zero w x).symm⟩
  inv_mem' := by
    rintro g ⟨u, hu, hg⟩
    refine ⟨u, hu, fun x => ?_⟩
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hg]
    exact (eichF_self hu x).symm

theorem mem_EichU {w : V6} {g : Equiv.Perm V6} :
    g ∈ EichU w ↔ ∃ u : V6, bil u w = 0 ∧ ∀ x, g x = eichF w u x := Iff.rfl

@[expose] def eichPerm (w u : V6) (hu : bil u w = 0) : Equiv.Perm V6 where
  toFun := eichF w u
  invFun := eichF w u
  left_inv := fun x => eichF_self hu x
  right_inv := fun x => eichF_self hu x

theorem eichPerm_apply {w u : V6} (hu : bil u w = 0) (x : V6) : eichPerm w u hu x = eichF w u x :=
  rfl

theorem eichPerm_mem_EichU {w u : V6} (hu : bil u w = 0) : eichPerm w u hu ∈ EichU w :=
  ⟨u, hu, fun _ => rfl⟩

end CFSG.EvenSporadicStandard.HNRecog.HaradaLA
