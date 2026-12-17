module

public import Mathlib.GroupTheory.Coxeter.Basic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Tactic.Group

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Coxeter.Basic`

Lemmas about notions from `Mathlib.GroupTheory.Coxeter.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem ggOrthA_exists_groupEquiv_of_eq {B : Type} {M N : CoxeterMatrix B} (h : M = N) :
    ∃ φ : M.Group ≃* N.Group, ∀ i, φ (M.simple i) = N.simple i := by
  subst h
  exact ⟨MulEquiv.refl _, fun _ => rfl⟩

section

theorem bfCoxeter_groupEquiv_of_eq {ι : Type*} {M M' : CoxeterMatrix ι} (h : M = M') :
    ∃ φ : M.Group ≃* M'.Group, ∀ i, φ (M.simple i) = M'.simple i := by
  subst h
  exact ⟨MulEquiv.refl _, fun _ => rfl⟩

theorem conj_simple_sq {ι : Type} (M : CoxeterMatrix ι) (w : M.Group) (i : ι) :
    (w * M.simple i * w⁻¹) ^ 2 = 1 := by
  rw [conj_pow, show M.simple i ^ 2 = 1 from M.toCoxeterSystem.simple_sq i, mul_one,
    mul_inv_cancel]

theorem e7Lift_cast_simple {ι : Type*} {M N : CoxeterMatrix ι} (h : M = N) (i : ι) :
    (Eq.ndrec (motive := fun (N' : CoxeterMatrix ι) => M.Group ≃* N'.Group)
      (MulEquiv.refl M.Group) h) (M.simple i) = N.simple i := by
  subst h
  rfl

theorem ggPres_conj_inv {G : Type} [Group G] {Bs : Subgroup G} {A : Subgroup (MulAut ↥Bs)}
    {ι : Type} {M : CoxeterMatrix ι} (e : M.Group ≃* ↥A) (w t : M.Group) :
    (↑(e w⁻¹) : MulAut ↥Bs) * ↑(e (w * t * w⁻¹)) * (↑(e w⁻¹))⁻¹ = (↑(e t) : MulAut ↥Bs) := by
  rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul]
  congr 1
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  group

section

variable {G : Type} [Group G] [Finite G] {Bs : Subgroup G}

omit [Finite G] in
theorem closure_range_simple_eq {ι : Type} {M : CoxeterMatrix ι}
    {A : Subgroup (MulAut ↥Bs)} {e : M.Group ≃* ↥A} :
    Subgroup.closure (Set.range fun i : ι => ((e (M.simple i) : ↥A) : MulAut ↥Bs)) = A := by
  let f : M.Group →* MulAut ↥Bs := A.subtype.comp e.toMonoidHom
  have hf : f.range = A := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.surjective, Subgroup.map_top,
      Subgroup.range_subtype]
  have hgen : Subgroup.closure (Set.range M.simple) = ⊤ :=
    M.toCoxeterSystem.subgroupClosure_range_simple
  calc Subgroup.closure (Set.range fun i : ι => ((e (M.simple i) : ↥A) : MulAut ↥Bs))
      = Subgroup.closure (f '' Set.range M.simple) := by
        congr 1
        ext φ
        simp [f]
    _ = Subgroup.map f (Subgroup.closure (Set.range M.simple)) := by
        rw [MonoidHom.map_closure]
    _ = f.range := by rw [hgen, Subgroup.map_top]
    _ = A := hf

end

end

end CFSG
