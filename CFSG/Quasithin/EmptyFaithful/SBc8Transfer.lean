module

public import Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.Quasithin

namespace SBc8

section Averaging

end Averaging

section Covering

theorem exists_mul_centralizer_of_cocycle {G : Type} [Group G] [Finite G] {L P W : Subgroup G}
    {d : G} (hLW : L ≤ Subgroup.normalizer (W : Set G))
    (hWc : ∀ x ∈ W, ∀ y ∈ W, x * y = y * x) (hW2 : IsPGroup 2 ↥W)
    (hPL : P ≤ L) (hodd : ¬ 2 ∣ P.relIndex L)
    (hdW : ∀ w ∈ W, d * w * d⁻¹ = w)
    (hd : ∀ l ∈ L, l * d * l⁻¹ * d⁻¹ ∈ W)
    (hP : ∀ p ∈ P, p * d * p⁻¹ * d⁻¹ = 1) :
    ∃ m ∈ W, ∀ l ∈ L, l * (d * m⁻¹) * l⁻¹ = d * m⁻¹ := by
  have _ := hPL
  have hconjW : ∀ l ∈ L, ∀ w ∈ W, l * w * l⁻¹ ∈ W := fun l hl w hw =>
    (Subgroup.mem_set_normalizer_iff.mp (hLW hl) w).mp hw
  obtain ⟨m, hm⟩ := exists_coboundary_of_odd_index (X := ↥L) (A := ↥W) (P := P.subgroupOf L)
    (fun a b => Subtype.ext (hWc a a.2 b b.2)) hW2
    (fun l => MonoidHom.mk' (fun w : ↥W => (⟨(l : G) * w * (l : G)⁻¹, hconjW l l.2 w w.2⟩ : ↥W))
      (fun a b => Subtype.ext (by simp [mul_assoc]))) hodd
    (fun l => ⟨(l : G) * d * (l : G)⁻¹ * d⁻¹, hd l l.2⟩)
    (fun x y => Subtype.ext (by simp; group))
    (fun p hp => Subtype.ext (hP p (Subgroup.mem_subgroupOf.mp hp)))
  refine ⟨m, m.2, fun l hl => ?_⟩
  have key : l * d * l⁻¹ * d⁻¹ = l * m * l⁻¹ * (m : G)⁻¹ := congrArg Subtype.val (hm ⟨l, hl⟩)
  have hw : l * m * l⁻¹ ∈ W := hconjW l hl m m.2
  have hdw : d * (l * m * l⁻¹)⁻¹ = (l * m * l⁻¹)⁻¹ * d :=
    mul_inv_eq_iff_eq_mul.mp (hdW _ (W.inv_mem hw))
  have hdm : d * (m : G)⁻¹ = (m : G)⁻¹ * d := mul_inv_eq_iff_eq_mul.mp (hdW _ (W.inv_mem m.2))
  have hwm : l * m * l⁻¹ * (m : G)⁻¹ = (m : G)⁻¹ * (l * m * l⁻¹) :=
    hWc _ hw _ (W.inv_mem m.2)
  calc l * (d * (m : G)⁻¹) * l⁻¹
      = (l * d * l⁻¹ * d⁻¹) * (d * (l * m * l⁻¹)⁻¹) := by group
    _ = (l * m * l⁻¹ * (m : G)⁻¹) * ((l * m * l⁻¹)⁻¹ * d) := by rw [key, hdw]
    _ = ((m : G)⁻¹ * (l * m * l⁻¹)) * ((l * m * l⁻¹)⁻¹ * d) := by rw [hwm]
    _ = (m : G)⁻¹ * d := by group
    _ = d * (m : G)⁻¹ := hdm.symm

end Covering

end SBc8

end CFSG.Quasithin
