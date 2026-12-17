module

import CFSG.RankThree.PartOne.S10.PlaneSemidirect
public import CFSG.Assembly.Defs
public import CFSG.Foundations.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Lattice_2

public section

namespace CFSG.RankThree.PartOne

open CFSG
open scoped commutatorElement Pointwise

namespace PlaneCommuting

variable {S : Type*} [Group S]

theorem commutatorElement_mul_mul {X Y : Subgroup S} (h : ∀ x ∈ X, ∀ y ∈ Y, x * y = y * x)
    (a c : X) (b d : Y) :
    ⁅(a : S) * b, (c : S) * d⁆ = ⁅(a : S), (c : S)⁆ * ⁅(b : S), (d : S)⁆ := by
  let φ : X × Y →* S := X.subtype.noncommCoprod Y.subtype (fun x y => h x x.2 y y.2)
  have hφ : ∀ (x : X) (y : Y), φ (x, y) = (x : S) * y := fun x y =>
    MonoidHom.noncommCoprod_apply _ _ _ _
  have h1 := map_commutatorElement φ (a, b) (c, d)
  have e1 : (⁅((a, b) : X × Y), (c, d)⁆) = (⁅a, c⁆, ⁅b, d⁆) := by
    ext <;> simp [commutatorElement_def]
  rw [e1, hφ, hφ, hφ] at h1
  simpa [commutatorElement_def] using h1.symm


variable {P : Type*} [Group P] [Finite P]


variable {S : Type*} [Group S]

theorem isExtraspecialPGroup_sup [Finite S] {X Y Z : Subgroup S} (hS : IsPGroup 2 S)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x * y = y * x) (hZ : Nat.card Z = 2) (hZX : Z ≤ X)
    (hXcomm : ⁅X, X⁆ = Z) (hYcomm : ⁅Y, Y⁆ = Z) (hXsq : ∀ x ∈ X, x ^ 2 ∈ Z)
    (hYsq : ∀ y ∈ Y, y ^ 2 ∈ Z) (hXcent : ∀ z ∈ Z, ∀ y ∈ X, z * y = y * z)
    (hXcl : ∀ x ∈ X, (∀ y ∈ X, x * y = y * x) → x ∈ Z)
    (hYcl : ∀ x ∈ Y, (∀ y ∈ Y, x * y = y * x) → x ∈ Z) (hXne : ∃ x ∈ X, x ∉ Z) :
    IsExtraspecialPGroup 2 ↥(X ⊔ Y) := by
  have hZP : Z ≤ X ⊔ Y := hZX.trans le_sup_left
  refine Quasithin.RonanF95.isExtraspecial_of_pairing (Z := Z.subgroupOf (X ⊔ Y)) (hS.to_subgroup _) ?_ ?_ ?_ ?_
    ?_ ?_
  · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZP).toEquiv]
    exact hZ
  · intro z hz
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨a, ha, b, hb, hg⟩ := HardMathSupport.Solomon.Coordinator.i224_mem_sup_of_comm hXY g.2
    have hz' : (z : S) ∈ Z := hz
    refine Subtype.ext ?_
    change (g : S) * z = z * g
    rw [hg]
    calc a * b * (z : S) = a * (b * z) := mul_assoc _ _ _
      _ = a * (z * b) := by rw [← hXY (z : S) (hZX hz') b hb]
      _ = a * z * b := (mul_assoc _ _ _).symm
      _ = z * a * b := by rw [← hXcent (z : S) hz' a ha]
      _ = z * (a * b) := mul_assoc _ _ _
  · intro x y
    obtain ⟨a, ha, b, hb, hx⟩ := HardMathSupport.Solomon.Coordinator.i224_mem_sup_of_comm hXY x.2
    obtain ⟨c, hc, d, hd, hy⟩ := HardMathSupport.Solomon.Coordinator.i224_mem_sup_of_comm hXY y.2
    rw [Subgroup.mem_subgroupOf]
    have e : ((⁅x, y⁆ : ↥(X ⊔ Y)) : S) = ⁅a, c⁆ * ⁅b, d⁆ := by
      have h1 := commutatorElement_mul_mul hXY ⟨a, ha⟩ ⟨c, hc⟩ ⟨b, hb⟩ ⟨d, hd⟩
      simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv] at h1 ⊢
      rw [hx, hy]
      exact h1
    rw [e]
    exact Z.mul_mem (hXcomm ▸ Subgroup.commutator_mem_commutator ha hc)
      (hYcomm ▸ Subgroup.commutator_mem_commutator hb hd)
  · intro x
    obtain ⟨a, ha, b, hb, hx⟩ := HardMathSupport.Solomon.Coordinator.i224_mem_sup_of_comm hXY x.2
    rw [Subgroup.mem_subgroupOf]
    change (x : S) ^ 2 ∈ Z
    rw [hx, (show Commute a b from hXY a ha b hb).mul_pow]
    exact Z.mul_mem (hXsq a ha) (hYsq b hb)
  · intro x hx
    obtain ⟨a, ha, b, hb, hxab⟩ := HardMathSupport.Solomon.Coordinator.i224_mem_sup_of_comm hXY x.2
    rw [Subgroup.mem_subgroupOf]
    have haZ : a ∈ Z := by
      refine hXcl a ha fun y hy => ?_
      have h1 := congrArg Subtype.val (hx ⟨y, Subgroup.mem_sup_left hy⟩)
      change (x : S) * y = y * x at h1
      rw [hxab] at h1
      have h2 : a * y * b = y * a * b := by
        calc a * y * b = a * (y * b) := mul_assoc _ _ _
          _ = a * (b * y) := by rw [hXY y hy b hb]
          _ = a * b * y := (mul_assoc _ _ _).symm
          _ = y * (a * b) := h1
          _ = y * a * b := (mul_assoc _ _ _).symm
      exact mul_right_cancel h2
    have hbZ : b ∈ Z := by
      refine hYcl b hb fun w hw => ?_
      have h1 := congrArg Subtype.val (hx ⟨w, Subgroup.mem_sup_right hw⟩)
      change (x : S) * w = w * x at h1
      rw [hxab] at h1
      have h2 : a * (b * w) = a * (w * b) := by
        calc a * (b * w) = a * b * w := (mul_assoc _ _ _).symm
          _ = w * (a * b) := h1
          _ = (w * a) * b := (mul_assoc _ _ _).symm
          _ = (a * w) * b := by rw [← hXY a ha w hw]
          _ = a * (w * b) := mul_assoc _ _ _
      exact mul_left_cancel h2
    change (x : S) ∈ Z
    rw [hxab]
    exact Z.mul_mem haZ hbZ
  · obtain ⟨x, hx, hxZ⟩ := hXne
    refine ⟨⟨x, Subgroup.mem_sup_left hx⟩, fun h => hxZ ?_⟩
    exact Subgroup.mem_subgroupOf.mp h

end PlaneCommuting

end CFSG.RankThree.PartOne
