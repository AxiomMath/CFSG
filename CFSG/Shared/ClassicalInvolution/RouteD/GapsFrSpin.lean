module

public import CFSG.ClassicalInvolution.RouteD.GapsFrSpin
import CFSG.ClassicalInvolution.RouteD.GapsFrLie

namespace CFSG.ClassicalInvolution.RouteD.Gaps
open QuadraticMap
open CFSG.LieType.Universal.Spin
open scoped MatrixGroups
variable {K : Type} {V : Type} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {m : ℕ}

public theorem rootSL2_preserves_span (F₀ : HypFrame Q m) {a b : ℕ} (ha : a < m) (hb : b < m)
    (hab : a ≠ b) {y : spinGroup Q} (hy : y ∈ rootSL2 F₀ a b ha hb hab true false) :
    (∀ v ∈ Submodule.span K {F₀.vec ⟨a, ha⟩ true, F₀.vec ⟨b, hb⟩ true},
      spinAction Q y v ∈ Submodule.span K {F₀.vec ⟨a, ha⟩ true, F₀.vec ⟨b, hb⟩ true}) ∧
    (∀ v ∈ Submodule.span K {F₀.vec ⟨a, ha⟩ true, F₀.vec ⟨b, hb⟩ true},
      spinAction Q y⁻¹ v ∈ Submodule.span K {F₀.vec ⟨a, ha⟩ true, F₀.vec ⟨b, hb⟩ true}) := by
  have hij : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Fin.val h)
  set U := Submodule.span K {F₀.vec ⟨a, ha⟩ true, F₀.vec ⟨b, hb⟩ true} with hU
  let Pres : Subgroup (spinGroup Q) :=
    { carrier := {y | (∀ v ∈ U, spinAction Q y v ∈ U) ∧ (∀ v ∈ U, spinAction Q y⁻¹ v ∈ U)}
      mul_mem' := fun {x y} hx hy => by
        refine ⟨fun v hv => ?_, fun v hv => ?_⟩
        · rw [map_mul, mul_apply_eq_comp]
          exact hx.1 _ (hy.1 v hv)
        · rw [mul_inv_rev, map_mul, mul_apply_eq_comp]
          exact hy.2 _ (hx.2 v hv)
      one_mem' := ⟨fun v hv => by simpa using hv, fun v hv => by simpa using hv⟩
      inv_mem' := fun {x} hx => ⟨hx.2, fun v hv => by simpa using hx.1 v hv⟩ }
  have he : F₀.vec ⟨a, ha⟩ true ∈ U := Submodule.subset_span (by simp)
  have he' : F₀.vec ⟨b, hb⟩ true ∈ U := Submodule.subset_span (by simp)
  have hroot1 : ∀ (c : K), ∀ v ∈ U,
      spinAction Q (F₀.longRoot hij true false (.ofAdd c)) v ∈ U := by
    intro c v hv
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hv
    rw [HypFrame.spinAction_longRoot]
    simp only [polar_add_left, polar_smul_left, smul_eq_mul, HypFrame.polar_vec_vec, hij,
      Ne.symm hij, false_and, ite_false]
    simp
    exact add_mem hv (Submodule.smul_mem _ _ he)
  have hroot2 : ∀ (c : K), ∀ v ∈ U,
      spinAction Q (F₀.longRoot hij.symm true false (.ofAdd c)) v ∈ U := by
    intro c v hv
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hv
    rw [HypFrame.spinAction_longRoot]
    simp only [polar_add_left, polar_smul_left, smul_eq_mul, HypFrame.polar_vec_vec, hij,
      Ne.symm hij, false_and, ite_false]
    simp
    exact add_mem hv (Submodule.smul_mem _ _ he')
  have hrange : rootSL2 F₀ a b ha hb hab true false ≤ Pres := by
    unfold rootSL2
    rw [longSL2_range_eq_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective x
      refine ⟨hroot1 c, fun v hv => ?_⟩
      rw [← map_inv, ← ofAdd_neg]
      exact hroot1 (-c) v hv
    · rintro _ ⟨x, rfl⟩
      obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective x
      refine ⟨hroot2 c, fun v hv => ?_⟩
      rw [← map_inv, ← ofAdd_neg]
      exact hroot2 (-c) v hv
  exact hrange hy

end CFSG.ClassicalInvolution.RouteD.Gaps
