module

public import CFSG.Foundations.Basic
public import CFSG.Open.LocalVocabulary

public section

namespace CFSG.Asc75

open CFSG CFSG.Open

variable {G : Type*} [Group G]

theorem conjugate_mul (X : Subgroup G) (a b : G) :
    conjugate X (a * b) = conjugate (conjugate X a) b := by
  ext x
  rw [GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv, GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv, GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv]
  rw [show a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ by group]

theorem conjugate_inv_conjugate (X : Subgroup G) (g : G) : conjugate (conjugate X g) g⁻¹ = X := by
  rw [← conjugate_mul, mul_inv_cancel, ComponentClassification.LiteratureLocal.conjugate_one']

theorem card_conjugate [Finite G] (X : Subgroup G) (g : G) :
    Nat.card (conjugate X g) = Nat.card X := by
  unfold conjugate
  exact (Nat.card_congr (Subgroup.equivMapOfInjective X (MulAut.conj g⁻¹).toMonoidHom
    (MulAut.conj g⁻¹).injective).toEquiv).symm

end CFSG.Asc75
