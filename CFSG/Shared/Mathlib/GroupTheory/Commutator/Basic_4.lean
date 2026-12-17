module

public import Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG.Quasithin.HSRuLoc.Lift
open scoped Pointwise commutatorElement
variable {X : Type*} {H : Type*} [Group X] [Group H]

public theorem commutator_commutator_comap (π : X →* H) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center X) {Kb : Subgroup H} (hperf : ⁅Kb, Kb⁆ = Kb) :
    ⁅⁅Kb.comap π, Kb.comap π⁆, ⁅Kb.comap π, Kb.comap π⁆⁆ = ⁅Kb.comap π, Kb.comap π⁆ := by
  have h1 := map_commutator_comap π hπ hperf
  generalize hKt : Kb.comap π = Kt at h1 ⊢
  have hmem : ∀ z, z ∈ Kt → π z ∈ Kb := fun z hz => by rw [← hKt] at hz; exact hz
  generalize hD : ⁅Kt, Kt⁆ = D at h1 ⊢
  have hle : ⁅D, D⁆ ≤ D := Subgroup.commutator_le.mpr fun g hg h hh =>
    D.mul_mem (D.mul_mem (D.mul_mem hg hh) (D.inv_mem hg)) (D.inv_mem hh)
  refine le_antisymm hle ?_
  have hdec : ∀ z ∈ Kt, ∃ d ∈ D, ∃ c ∈ Subgroup.center X, z = d * c := by
    intro z hz
    have : π z ∈ D.map π := by rw [h1]; exact hmem z hz
    obtain ⟨d, hd, hdz⟩ := this
    refine ⟨d, hd, d⁻¹ * z, hker ?_, by simp⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, hdz, inv_mul_cancel]
  rw [← hD]
  refine Subgroup.commutator_le.mpr fun x hx y hy => ?_
  obtain ⟨d, hd, c, hc, rfl⟩ := hdec x hx
  obtain ⟨d', hd', c', hc', rfl⟩ := hdec y hy
  rw [commutatorElement_mul_center hc hc', hD]
  exact Subgroup.commutator_mem_commutator hd hd'

end CFSG.Quasithin.HSRuLoc.Lift
