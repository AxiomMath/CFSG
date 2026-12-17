module

public import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.End

public section

namespace CFSG.StandardType.SylowPair

variable {Q : Type*} [Group Q]

@[expose] def pairClosure (P : Subgroup Q) (g : Q) : Subgroup Q :=
  P ⊔ P.map (MulAut.conj g).toMonoidHom

theorem conj_pairClosure_le {P N Y : Subgroup Q} (hN : N ≤ Subgroup.normalizer (P : Set Q))
    (hPY : P ≤ Y) {a b g y : Q} (ha : a ∈ N) (hb : b ∈ N) (hy : y ∈ Y) (h : y = a * g * b) :
    (pairClosure P g).map (MulAut.conj a).toMonoidHom ≤ Y := by
  have hg : g = a⁻¹ * y * b⁻¹ := by rw [h]; group
  unfold pairClosure
  rw [Subgroup.map_sup]
  refine sup_le ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact hPY ((Subgroup.mem_normalizer_iff.1 (hN ha) r).1 hr)
  · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have hb' : b⁻¹ * r * b ∈ P := by
      have := (Subgroup.mem_normalizer_iff.1 (hN (N.inv_mem hb)) r).1 hr
      simpa using this
    have hmem : y * (b⁻¹ * r * b) * y⁻¹ ∈ Y :=
      Y.mul_mem (Y.mul_mem hy (hPY hb')) (Y.inv_mem hy)
    have e : (MulAut.conj a).toMonoidHom ((MulAut.conj g).toMonoidHom r) =
        y * (b⁻¹ * r * b) * y⁻¹ := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [hg]
      group
    rw [e]
    exact hmem

end CFSG.StandardType.SylowPair
