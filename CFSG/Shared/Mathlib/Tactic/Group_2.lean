module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

namespace CFSG.StandardType.TwoLocalAt
open scoped commutatorElement

public lemma commutatorElement_mul_center_right {G : Type*} [Group G] {x y w : G}
    (hw : w ∈ Subgroup.center G) : ⁅x, y * w⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  have hc : ⁅x, w⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hw x)
  rw [hc, mul_one]
  group

end CFSG.StandardType.TwoLocalAt

namespace CFSG.StandardType.TwoLocalAt
open scoped commutatorElement

public lemma commutatorElement_mul_center_left {G : Type*} [Group G] {x y z : G}
    (hz : z ∈ Subgroup.center G) : ⁅x * z, y⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul]
  have hc : ⁅z, y⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz y).symm
  rw [hc, mul_one]
  group

end CFSG.StandardType.TwoLocalAt

namespace CFSG.Monster.Tri
variable {G : Type*} [Group G]

public theorem _root_.CFSG.mul_self_of_isConj {a g : G} (ha : a * a = 1) (h : IsConj a g) :
    g * g = 1 := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  calc c * a * c⁻¹ * (c * a * c⁻¹) = c * (a * a) * c⁻¹ := by group
    _ = 1 := by rw [ha]; group

end CFSG.Monster.Tri

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem ker_conj {X : Type*} [Group X] :
    MonoidHom.ker (MulAut.conj : X →* MulAut X) = Subgroup.center X := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h x
    have hx := congrFun (congrArg DFunLike.coe h) x
    simp only [MulAut.conj_apply, MulAut.one_apply] at hx
    have : g * x = x * g := by
      have := congrArg (fun t : X => t * g) hx
      simpa [mul_assoc] using this
    exact this.symm
  · intro h
    ext x
    rw [MulAut.conj_apply, MulAut.one_apply]
    have := h x
    rw [← this]
    group

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.HardMathSupport.Solomon.Coordinator.Fi24PumpProof

public theorem conj_comm_iff {G : Type*} [Group G] (c a b : G) :
    (c * a * c⁻¹) * (c * b * c⁻¹) = (c * b * c⁻¹) * (c * a * c⁻¹) ↔ a * b = b * a := by
  constructor
  · intro hh
    have h1 : c * (a * b) * c⁻¹ = c * (b * a) * c⁻¹ := by
      calc c * (a * b) * c⁻¹ = (c * a * c⁻¹) * (c * b * c⁻¹) := by group
        _ = (c * b * c⁻¹) * (c * a * c⁻¹) := hh
        _ = c * (b * a) * c⁻¹ := by group
    exact mul_left_cancel (mul_right_cancel h1)
  · intro hh
    calc (c * a * c⁻¹) * (c * b * c⁻¹) = c * (a * b) * c⁻¹ := by group
      _ = c * (b * a) * c⁻¹ := by rw [hh]
      _ = (c * b * c⁻¹) * (c * a * c⁻¹) := by group

end CFSG.HardMathSupport.Solomon.Coordinator.Fi24PumpProof

namespace CFSG.RankThree.PartTwo.Sec19.SimsC198

public theorem commutator_mul_commute {G : Type*} [Group G] {a b z w : G}
    (hzb : z * b = b * z) (hzw : z * w = w * z) (hwa : w * a⁻¹ = a⁻¹ * w) :
    a * z * (b * w) * (a * z)⁻¹ * (b * w)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  calc a * z * (b * w) * (a * z)⁻¹ * (b * w)⁻¹
      = a * (z * b) * w * z⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by group
    _ = a * (b * z) * w * z⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by rw [hzb]
    _ = a * b * (z * w * z⁻¹) * a⁻¹ * w⁻¹ * b⁻¹ := by group
    _ = a * b * w * a⁻¹ * w⁻¹ * b⁻¹ := by rw [hzw, mul_inv_cancel_right]
    _ = a * b * (w * a⁻¹) * w⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * w) * w⁻¹ * b⁻¹ := by rw [hwa]
    _ = a * b * a⁻¹ * b⁻¹ := by group

end CFSG.RankThree.PartTwo.Sec19.SimsC198

namespace CFSG.Quasithin.F112R.St84
open scoped commutatorElement
variable {G : Type*} [Group G]

public lemma commutatorElement_mul_left_eq {x y z : G} (h : Commute x ⁅y, z⁆) :
    ⁅x * y, z⁆ = ⁅y, z⁆ * ⁅x, z⁆ := by
  calc ⁅x * y, z⁆ = x * ⁅y, z⁆ * x⁻¹ * ⁅x, z⁆ := by group
    _ = ⁅y, z⁆ * ⁅x, z⁆ := by rw [h.mul_inv_cancel]

end CFSG.Quasithin.F112R.St84

namespace CFSG.Quasithin.F112R.St84
open scoped commutatorElement
variable {G : Type*} [Group G]

public lemma commutatorElement_mul_right_eq {x y z : G} (h : Commute y ⁅x, z⁆) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  calc ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by group
    _ = ⁅x, y⁆ * ⁅x, z⁆ := by rw [h.mul_inv_cancel]

end CFSG.Quasithin.F112R.St84

namespace CFSG.AGLEmbedding.ParabHub

public theorem mem_normalizer_of_subgroupOf {G : Type*} [Group G] {A C : Subgroup G}
    (hAC : A ≤ C) {y : C}
    (hy : y ∈ Subgroup.normalizer ((A.subgroupOf C : Subgroup C) : Set C)) :
    (y : G) ∈ Subgroup.normalizer (A : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact (Subgroup.mem_normalizer_iff.mp hy ⟨x, hAC hx⟩).mp
      (show (⟨x, hAC hx⟩ : C) ∈ A.subgroupOf C from hx)
  · intro hx
    have hxC : x ∈ C := by
      have e : x = (y : G)⁻¹ * ((y : G) * x * (y : G)⁻¹) * y := by group
      rw [e]
      exact C.mul_mem (C.mul_mem (C.inv_mem y.2) (hAC hx)) y.2
    exact (Subgroup.mem_normalizer_iff.mp hy ⟨x, hxC⟩).mpr hx

end CFSG.AGLEmbedding.ParabHub
