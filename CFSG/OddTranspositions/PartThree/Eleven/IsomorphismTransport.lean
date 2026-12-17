module

public import Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.Algebra.Group.End

public section

namespace CFSG.OddTranspositions.PartThree

namespace IsoTransport

lemma conj_symm_image {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) (B' : Set Y)
    (g : X) :
    e.symm '' ((fun y => e g * y * (e g)⁻¹) '' B') =
      (fun y => g * y * g⁻¹) '' (e.symm '' B') := by
  rw [Set.image_image, Set.image_image]
  apply Set.image_congr
  intro y _
  simp [map_mul]

lemma aut_image {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) (φ' : Y ≃* Y)
    (Θ : Set X) :
    ((e.trans φ').trans e.symm) '' Θ = e.symm '' (φ' '' (e '' Θ)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨φ' (e x), ⟨e x, ⟨x, hx, rfl⟩, rfl⟩, by simp⟩
  · rintro ⟨z, ⟨w, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp⟩

end IsoTransport

end CFSG.OddTranspositions.PartThree
