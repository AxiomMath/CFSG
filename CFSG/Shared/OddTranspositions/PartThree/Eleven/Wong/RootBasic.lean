module

public import CFSG.OddTranspositions.PartThree.Eleven.Wong.RootData
import CFSG.OddTranspositions.PartThree.Eleven.Wong.RootBasic

namespace CFSG.OddTranspositions.PartThree.Wong.RootData
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] (D : RootData G)

public theorem u_mem_normalizer_R : D.u ∈ normalizer (D.R : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  change (D.P1 ⊔ D.P2).map (MulAut.conj D.u).toMonoidHom = D.P1 ⊔ D.P2
  rw [Subgroup.map_sup]
  have h1 : D.P1.map (MulAut.conj D.u).toMonoidHom = D.P2 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, rfl⟩ := hy
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, D.u_inv]
      have h := D.u_conj_q1 a
      rw [D.u_inv] at h
      rw [h]
      exact ⟨a, rfl⟩
    · intro hx
      obtain ⟨a, rfl⟩ := hx
      refine ⟨D.q1 a, ⟨a, rfl⟩, ?_⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, D.u_inv]
      have h := D.u_conj_q1 a
      rw [D.u_inv] at h
      exact h
  have h2 : D.P2.map (MulAut.conj D.u).toMonoidHom = D.P1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, rfl⟩ := hy
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, D.u_inv]
      have h := D.u_conj_q2 a
      rw [D.u_inv] at h
      rw [h]
      exact ⟨a, rfl⟩
    · intro hx
      obtain ⟨a, rfl⟩ := hx
      refine ⟨D.q2 a, ⟨a, rfl⟩, ?_⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, D.u_inv]
      have h := D.u_conj_q2 a
      rw [D.u_inv] at h
      exact h
  rw [h1, h2, sup_comm]

end CFSG.OddTranspositions.PartThree.Wong.RootData
