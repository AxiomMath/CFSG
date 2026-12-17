module

public import CFSG.LargeExtraspecial.GLRLinPair
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.FieldTheory.Finite.Basic

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.LargeExtraspecial.GLR

open Subgroup Module QuadraticMap

variable {G : Type*} [Group G] [Finite G] {S : Setting G}

namespace Pair

variable {X : Subgroup S.O} {A B : Submodule (ZMod 2) S.Qt}

@[expose] noncomputable def resA (h : Pair S X A B) (x : X) : A ≃ₗ[ZMod 2] A :=
  LinearEquiv.ofSubmodules ((x : S.O) : S.Qt ≃ₗ[ZMod 2] S.Qt) A A (h.map_A_eq x.2)

theorem resA_apply (h : Pair S X A B) (x : X) (a : A) :
    ((h.resA x a : A) : S.Qt) = ((x : S.O) : S.Qt ≃ₗ[ZMod 2] S.Qt) a := rfl

theorem resA_bijective (h : Pair S X A B) : Function.Bijective h.resA := by
  have hinj : Function.Injective h.resA := by
    intro x y hxy
    refine Subtype.ext (h.ext_of_eqOn x.2 y.2 fun a ha => ?_)
    have := congrArg (fun g : A ≃ₗ[ZMod 2] A => ((g ⟨a, ha⟩ : A) : S.Qt)) hxy
    simpa [resA_apply] using this
  have : Finite (A ≃ₗ[ZMod 2] A) :=
    Finite.of_injective (fun e : A ≃ₗ[ZMod 2] A => (e : A → A))
      (fun _ _ he => LinearEquiv.ext (congrFun he))
  refine hinj.bijective_of_nat_card_le ?_
  rw [card_linearEquiv h.finrank_A, h.card]

theorem exists_eqOn (h : Pair S X A B) (f : A ≃ₗ[ZMod 2] A) :
    ∃ x ∈ X, ∀ a : A, (x : S.Qt ≃ₗ[ZMod 2] S.Qt) a = f a := by
  obtain ⟨x, hx⟩ := h.resA_bijective.2 f
  refine ⟨x, x.2, fun a => ?_⟩
  rw [← h.resA_apply, hx]

theorem exists_transvection (h : Pair S X A B) {u c : S.Qt} (hu : u ∈ A) (huc : polar S.q u c = 0) :
    ∃ x ∈ X, ∀ a ∈ A, (x : S.Qt ≃ₗ[ZMod 2] S.Qt) a = a + polar S.q a c • u := by
  let f : A →ₗ[ZMod 2] A :=
    LinearMap.id + LinearMap.smulRight ((S.q.polarBilin.flip c).domRestrict A) ⟨u, hu⟩
  have hf : ∀ a : A, ((f a : A) : S.Qt) = a + polar S.q a c • u := fun _ => rfl
  have hinv : Function.Involutive f := by
    intro a
    apply Subtype.ext
    rw [hf, hf, polar_add_left, polar_smul_left, huc, smul_zero, add_zero, add_assoc,
      two_vec, add_zero]
  obtain ⟨x, hx, hxa⟩ := h.exists_eqOn (LinearEquiv.ofInvolutive f hinv)
  exact ⟨x, hx, fun a ha => (hxa ⟨a, ha⟩).trans (hf ⟨a, ha⟩)⟩

end Pair

end CFSG.LargeExtraspecial.GLR
