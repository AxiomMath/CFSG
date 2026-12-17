module

public import Mathlib.GroupTheory.Subgroup.Center

namespace CFSG.LocalAnalysis.WeakClosure81.OddCentral
open Subgroup

public theorem comm_center {G : Type*} [Group G] {q : G} (hq : q ∈ center G) (g : G) :
    g * q = q * g :=
  (mem_center_iff.mp hq g)

end CFSG.LocalAnalysis.WeakClosure81.OddCentral

namespace CFSG.HardMathSupport.Dickson.ElementCaseBp

public theorem conj_eq_one_iff_mem_center {K : Type*} [Group K] (k : K) :
    MulAut.conj k = 1 ↔ k ∈ Subgroup.center K := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h g
    have hg : k * g * k⁻¹ = g := by
      have h' := congrArg (fun φ : MulAut K => φ g) h
      simp only [MulAut.conj_apply, MulAut.one_apply] at h'
      exact h'
    exact (mul_inv_eq_iff_eq_mul.mp hg).symm
  · intro h
    ext y
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [← h y, mul_inv_cancel_right]

end CFSG.HardMathSupport.Dickson.ElementCaseBp

namespace CFSG.Quasithin.SteinbergBQ

public theorem mem_map_center_subtype {H : Type*} [Group H] {N : Subgroup H} {z : H} :
    z ∈ (Subgroup.center N).map N.subtype ↔ z ∈ N ∧ ∀ n ∈ N, n * z = z * n := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.2, fun n hn => congrArg Subtype.val (Subgroup.mem_center_iff.1 hc ⟨n, hn⟩)⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨z, hz⟩, Subgroup.mem_center_iff.2 fun n => Subtype.ext (h n n.2), rfl⟩

end CFSG.Quasithin.SteinbergBQ
