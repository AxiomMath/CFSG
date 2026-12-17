module

public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.LinearMap.End`

Lemmas about notions from `Mathlib.Algebra.Module.LinearMap.End` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem list_prod_units_act_scalar {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ι : Type*} (l : List ι) (g : ι → (Module.End R M)ˣ) (s : ι → R) (v : M)
    (hg : ∀ i, ((g i : Module.End R M)) v = s i • v) :
    (((l.map g).prod : (Module.End R M)ˣ) : Module.End R M) v = (l.map s).prod • v := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Units.val_mul, mul_apply_eq_comp, ih, map_smul, hg i,
      List.map_cons, List.prod_cons, smul_smul, mul_comm]

theorem units_conj_comm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (g : (Module.End R M)ˣ) (a b : Module.End R M) :
    (g : Module.End R M) * (a * b - b * a) * ((g⁻¹ : (Module.End R M)ˣ) : Module.End R M) =
      (g : Module.End R M) * a * ((g⁻¹ : (Module.End R M)ˣ) : Module.End R M) *
          ((g : Module.End R M) * b * ((g⁻¹ : (Module.End R M)ˣ) : Module.End R M)) -
        (g : Module.End R M) * b * ((g⁻¹ : (Module.End R M)ˣ) : Module.End R M) *
          ((g : Module.End R M) * a * ((g⁻¹ : (Module.End R M)ˣ) : Module.End R M)) := by
  simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]

end CFSG
