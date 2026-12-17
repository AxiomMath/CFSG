module

public import Mathlib
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.TensorProduct.Finite
import CFSG.Mathlib.GroupTheory.Abelianization.Defs
public import CFSG.Mathlib.GroupTheory.Commutator.Basic
public import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic_2

public section

namespace CFSG.OrderReductions.ClassTwoPairing

attribute [local instance] commutatorElement

local instance centerCommGroup (group : Type*) [Group group] : CommGroup ↥(Subgroup.center group) :=
  { (inferInstance : Group ↥(Subgroup.center group)) with
    mul_comm := fun first second => Subtype.ext (Subgroup.mem_center_iff.mp second.property first.val) }

@[expose] def centralCommutator {group : Type*} [Group group]
    (central : commutator group ≤ Subgroup.center group) (first second : group) : Subgroup.center group :=
  ⟨⁅first, second⁆, central_of_class central first second⟩

@[expose] def centralCommutatorRightHom {group : Type*} [Group group]
    (central : commutator group ≤ Subgroup.center group) (first : group) : group →* Subgroup.center group where
  toFun := centralCommutator central first
  map_one' := Subtype.ext (commutatorElement_one_right first)
  map_mul' second third := Subtype.ext (commutatorElement_mul_right_of_commutator_le_center_local central first second third)

@[expose] def centralCommutatorHom {group : Type*} [Group group]
    (central : commutator group ≤ Subgroup.center group) : group →* group →* Subgroup.center group where
  toFun := centralCommutatorRightHom central
  map_one' := by
    ext element
    change ⁅(1 : group), element⁆ = 1
    exact commutatorElement_one_left element
  map_mul' first second := by
    ext element
    change ⁅first * second, element⁆ = ⁅first, element⁆ * ⁅second, element⁆
    exact commutatorElement_mul_left_of_commutator_le_center_local central first second element

@[expose] noncomputable def commutatorPairing {group : Type*} [Group group]
    (central : commutator group ≤ Subgroup.center group) :
    Group.Abelianization group →* Group.Abelianization group →* Subgroup.center group :=
  Group.Abelianization.lift
    { toFun := fun element => Group.Abelianization.lift (centralCommutatorRightHom central element)
      map_one' := by
        apply Group.Abelianization.hom_ext
        ext element
        rw [MonoidHom.comp_apply, Group.Abelianization.lift_apply_of]
        change ⁅(1 : group), element⁆ = 1
        exact commutatorElement_one_left element
      map_mul' first second := by
        apply Group.Abelianization.hom_ext
        ext element
        simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, Group.Abelianization.lift_apply_of]
        change ⁅first * second, element⁆ = ⁅first, element⁆ * ⁅second, element⁆
        exact commutatorElement_mul_left_of_commutator_le_center_local central first second element }

theorem commutatorPairing_of {group : Type*} [Group group]
    (central : commutator group ≤ Subgroup.center group) (first second : group) :
    commutatorPairing central (Group.Abelianization.of first) (Group.Abelianization.of second) = centralCommutator central first second := by
  unfold commutatorPairing
  rw [Group.Abelianization.lift_apply_of]
  change Group.Abelianization.lift (centralCommutatorRightHom central first) (Group.Abelianization.of second) = _
  rw [Group.Abelianization.lift_apply_of]
  rfl

theorem commutatorPairing_alternating {group : Type*} [Group group]
    (central : commutator group ≤ Subgroup.center group) (element : Group.Abelianization group) :
    commutatorPairing central element element = 1 := by
  obtain ⟨original, equal⟩ := abelianization_of_surjective element
  rw [← equal, commutatorPairing_of]
  exact Subtype.ext (commutatorElement_self original)

theorem commutatorPairing_invariant {group : Type*} [Group group]
    (central : commutator group ≤ Subgroup.center group) (automorphism : MulAut group)
    (fixed_commutator : ∀ element : group, element ∈ commutator group → automorphism element = element)
    (first second : Group.Abelianization group) :
    commutatorPairing central (Group.Abelianization.map automorphism.toMonoidHom first)
      (Group.Abelianization.map automorphism.toMonoidHom second) = commutatorPairing central first second := by
  obtain ⟨original_first, first_eq⟩ := abelianization_of_surjective first
  obtain ⟨original_second, second_eq⟩ := abelianization_of_surjective second
  rw [← first_eq, ← second_eq, Group.Abelianization.map_of, Group.Abelianization.map_of,
    commutatorPairing_of, commutatorPairing_of]
  apply Subtype.ext
  change ⁅automorphism original_first, automorphism original_second⁆ = ⁅original_first, original_second⁆
  rw [← map_commutatorElement]
  apply fixed_commutator
  rw [commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

@[expose] noncomputable def additiveCommutatorPairing {group : Type*} [Group group]
    (central : commutator group ≤ Subgroup.center group) :
    Additive (Group.Abelianization group) →+ Additive (Group.Abelianization group) →+ Additive (Subgroup.center group) where
  toFun element := MonoidHom.toAdditive (commutatorPairing central (Additive.toMul element))
  map_zero' := by
    apply AddMonoidHom.ext
    intro element
    change commutatorPairing central 1 (Additive.toMul element) = 1
    rw [map_one]
    rfl
  map_add' first second := by
    apply AddMonoidHom.ext
    intro element
    change commutatorPairing central (Additive.toMul first * Additive.toMul second) (Additive.toMul element) =
      commutatorPairing central (Additive.toMul first) (Additive.toMul element) *
        commutatorPairing central (Additive.toMul second) (Additive.toMul element)
    rw [map_mul, MonoidHom.mul_apply]

theorem additiveCommutatorPairing_alternating {group : Type*} [Group group]
    (central : commutator group ≤ Subgroup.center group) (element : Additive (Group.Abelianization group)) :
    additiveCommutatorPairing central element element = 0 :=
  commutatorPairing_alternating central (Additive.toMul element)

@[expose] def abelianizationAutomorphism {group : Type*} [Group group] (automorphism : MulAut group) :
    MulAut (Group.Abelianization group) where
  toFun := Group.Abelianization.map automorphism.toMonoidHom
  invFun := Group.Abelianization.map automorphism.symm.toMonoidHom
  left_inv element := by
    obtain ⟨original, equal⟩ := abelianization_of_surjective element
    rw [← equal, Group.Abelianization.map_of, Group.Abelianization.map_of]
    change Group.Abelianization.of (automorphism.symm (automorphism original)) = Group.Abelianization.of original
    rw [automorphism.symm_apply_apply]
  right_inv element := by
    obtain ⟨original, equal⟩ := abelianization_of_surjective element
    rw [← equal, Group.Abelianization.map_of, Group.Abelianization.map_of]
    change Group.Abelianization.of (automorphism (automorphism.symm original)) = Group.Abelianization.of original
    rw [automorphism.apply_symm_apply]
  map_mul' := map_mul _

theorem additiveCommutatorPairing_invariant {group : Type*} [Group group]
    (central : commutator group ≤ Subgroup.center group) (automorphism : MulAut group)
    (fixed_commutator : ∀ element : group, element ∈ commutator group → automorphism element = element)
    (first second : Additive (Group.Abelianization group)) :
    additiveCommutatorPairing central ((abelianizationAutomorphism automorphism).toAdditive first)
      ((abelianizationAutomorphism automorphism).toAdditive second) = additiveCommutatorPairing central first second :=
  commutatorPairing_invariant central automorphism fixed_commutator (Additive.toMul first) (Additive.toMul second)

end CFSG.OrderReductions.ClassTwoPairing
