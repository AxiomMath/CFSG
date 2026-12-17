module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10Defs
public import CFSG.CharacterTheory.Semidihedral.Principal.DihedralSubgroupShapes
public import CFSG.CharacterTheory.Semidihedral.ElementStructure
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup

private theorem dih_case {E : Type} [Group E] [Finite E] {D : Subgroup E} {m : ℕ} (hm : 1 ≤ m)
    (hD : Nonempty (↥D ≃* DihedralGroup (2 ^ m)))
    {Θ : Set E} (hΘD : Θ ⊆ D) (hΘ2 : ∀ s ∈ Θ, orderOf s = 2) {t z : E}
    (ht : t ∈ Θ) (htz : t * z ∈ Θ) (hz : z * z = 1) (hz1 : z ≠ 1) :
    IsDih2 (Subgroup.closure Θ) := by
  classical
  set C : Subgroup E := Subgroup.closure Θ
  have hCD : C ≤ D := (Subgroup.closure_le D).mpr hΘD
  have hS : Nonempty (DihedralGroup (2 ^ ((m + 1) - 1)) ≃* ↥D) := by
    obtain ⟨e⟩ := hD
    rw [show m + 1 - 1 = m from Nat.add_sub_cancel m 1]
    exact ⟨e.symm⟩
  have hshapes := CFSG.Semidihedral.Principal.dihedral_subgroup_shapes (S := ↥D)
    (n := m + 1) (by omega) hS
  rcases hshapes.1 (C.subgroupOf D) with hcyc | ⟨m', hm'2, -, ⟨eT⟩⟩
  · exfalso
    have : IsCyclic C := (Subgroup.subgroupOfEquivOfLe hCD).isCyclic.mp hcyc
    have htC : t ∈ C := Subgroup.subset_closure ht
    have htzC : t * z ∈ C := Subgroup.subset_closure htz
    have hzC : z ∈ C := by
      have hmul : t⁻¹ * (t * z) ∈ C := C.mul_mem (C.inv_mem htC) htzC
      simpa using hmul
    have hto : orderOf (⟨t, htC⟩ : C) = 2 := by
      rw [Subgroup.orderOf_mk, hΘ2 t ht]
    have hzo : orderOf (⟨z, hzC⟩ : C) = 2 := by
      rw [Subgroup.orderOf_mk]
      exact orderOf_eq_prime (by rwa [pow_two] : z ^ 2 = 1) hz1
    have htz_eq : (⟨t, htC⟩ : C) = ⟨z, hzC⟩ := eq_of_orderOf_eq_two_of_cyclic hto hzo
    have htz1 : t * z ≠ 1 := by
      intro h1
      have h2 := hΘ2 (t * z) htz
      rw [h1, orderOf_one] at h2
      exact absurd h2 (by norm_num)
    have htnez : t ≠ z := by
      intro h
      exact htz1 (by rw [h, hz])
    exact htnez (congrArg Subtype.val htz_eq)
  · exact ⟨m' - 1, by omega, ⟨(Subgroup.subgroupOfEquivOfLe hCD).symm.trans eT⟩⟩

theorem sec11L1110_isDih2_closure {E : Type} [Group E] [Finite E] {D : Subgroup E}
    (hD : IsDihSd D) {Θ : Set E} (hΘD : Θ ⊆ D) (hΘ2 : ∀ s ∈ Θ, orderOf s = 2) {t z : E}
    (ht : t ∈ Θ) (htz : t * z ∈ Θ) (hz : z * z = 1) (hz1 : z ≠ 1) (_hcomm : t * z = z * t) :
    IsDih2 (Subgroup.closure Θ) := by
  rcases hD with ⟨m, hm, hD⟩ | ⟨n, hn, ⟨e⟩⟩
  · exact dih_case hm hD hΘD hΘ2 ht htz hz hz1
  ·
    let f : CFSG.Open.SemidihedralGroup n →* E := D.subtype.comp e.symm.toMonoidHom
    have hf : Function.Injective f := by
      intro a b hab
      exact e.symm.injective (Subtype.val_injective hab)
    let D' : Subgroup E := (CFSG.Semidihedral.dihedralSubgroup n).map f
    have hD' : Nonempty (↥D' ≃* DihedralGroup (2 ^ (n - 2))) :=
      ⟨(Subgroup.equivMapOfInjective (CFSG.Semidihedral.dihedralSubgroup n) f hf).symm.trans
        (CFSG.Semidihedral.dihedralEquiv n hn).symm⟩
    have hΘD' : Θ ⊆ D' := by
      intro s hs
      refine ⟨e ⟨s, hΘD hs⟩, ?_, ?_⟩
      · exact CFSG.Semidihedral.involution_mem_dihedralSubgroup n (by omega) _
          (by rw [MulEquiv.orderOf_eq, Subgroup.orderOf_mk, hΘ2 s hs])
      · show f (e ⟨s, hΘD hs⟩) = s
        simp [f]
    exact dih_case (m := n - 2) (by omega) hD' hΘD' hΘ2 ht htz hz hz1

end CFSG.OddStandard.SmallF3.Omega
