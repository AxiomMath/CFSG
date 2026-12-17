module

public import CFSG.LocalAnalysis.StandardType.GGQTwoLin
import CFSG.Mathlib.Algebra.CharP.Invertible

namespace CFSG.StandardType

public theorem ggQ2gc_alpha_xV {p : ℕ} [Fact p.Prime] (hp : p = 3) (D : GGQ2Lin p) (e : D.ι)
    (xV : D.V)
    (hfix : ∀ v : D.V, (∀ g ∈ D.parab {k | k ≠ e}, g v = v) ↔
      v ∈ Submodule.span (ZMod p) {xV}) :
    ∀ j : {k // k ≠ e}, D.root j xV = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have : CharP (ZMod p) 3 := by
      rw [← hp]
      infer_instance
    exact two_ne_zero_of_charP_three
  intro j
  have hxV : xV ∈ Submodule.span (ZMod p) {xV} := Submodule.mem_span_singleton_self xV
  have hmem : D.simpleRefl j ∈ D.parab {k | k ≠ e} :=
    Subgroup.subset_closure ⟨j.1, j.2, rfl⟩
  have hfixj : D.simpleRefl j xV = xV := (hfix xV).mpr hxV _ hmem
  have happ : D.simpleRefl j xV = xV - D.root j xV • D.coroot j :=
    Module.reflection_apply (h := D.root_coroot_self j) xV
  have hsmul : D.root j xV • D.coroot j = 0 := by
    rw [happ] at hfixj
    exact sub_eq_self.mp hfixj
  rcases smul_eq_zero.mp hsmul with h | h
  · exact h
  · exfalso
    exact h2ne (by
      calc (2 : ZMod p) = D.root j (D.coroot j) := (D.root_coroot_self j).symm
        _ = D.root j 0 := by rw [h]
        _ = 0 := map_zero (D.root j))

end CFSG.StandardType
