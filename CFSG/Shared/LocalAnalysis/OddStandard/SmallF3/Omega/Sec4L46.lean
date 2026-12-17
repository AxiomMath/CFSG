module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10Defs
import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec4L46

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem sec12_conj_mem_jElem {R0 : Subgroup G} {g : G}
    (hg : g ∈ normalizer (R0 : Set G)) :
    ∀ x ∈ JElem R0, g * x * g⁻¹ ∈ JElem R0 := by
  intro x hx
  change x ∈ Subgroup.closure {x : G | ∃ A : Subgroup G, IsMaxElemAbelianIn R0 A ∧ x ∈ A} at hx
  have hgen : ∀ y ∈ ({x : G | ∃ A : Subgroup G, IsMaxElemAbelianIn R0 A ∧ x ∈ A} : Set G),
      (MulAut.conj g) y ∈
        ({x : G | ∃ A : Subgroup G, IsMaxElemAbelianIn R0 A ∧ x ∈ A} : Set G) := by
    rintro y ⟨A, hA, hyA⟩
    have hle : CFSG.conjugate A g⁻¹ ≤ R0 := by
      intro w hw
      have hw' : g⁻¹ * w * (g⁻¹)⁻¹ ∈ A := ASVolI.ChIJK.burnsideI2BN_mem_conjugate.mp hw
      have hwR : g⁻¹ * w * (g⁻¹)⁻¹ ∈ R0 := hA.1 hw'
      have h2 : g * (g⁻¹ * w * (g⁻¹)⁻¹) * g⁻¹ ∈ R0 :=
        (Subgroup.mem_normalizer_iff.mp hg _).mp hwR
      have h3 : g * (g⁻¹ * w * (g⁻¹)⁻¹) * g⁻¹ = w := by group
      rwa [h3] at h2
    refine ⟨CFSG.conjugate A g⁻¹, sec4_isMaxElemAbelianIn_conjugate hA g⁻¹ hle, ?_⟩
    rw [MulAut.conj_apply, ASVolI.ChIJK.burnsideI2BN_mem_conjugate]
    have h3 : g⁻¹ * (g * y * g⁻¹) * (g⁻¹)⁻¹ = y := by group
    rw [h3]
    exact hyA
  have hmap : (Subgroup.closure
      {x : G | ∃ A : Subgroup G, IsMaxElemAbelianIn R0 A ∧ x ∈ A}).map (MulAut.conj g).toMonoidHom ≤
        Subgroup.closure {x : G | ∃ A : Subgroup G, IsMaxElemAbelianIn R0 A ∧ x ∈ A} := by
    rw [MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro y ⟨a, ha, rfl⟩
    exact hgen a ha
  have hx' := hmap (Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hx)
  have h2 : g * x * g⁻¹ ∈
      Subgroup.closure {x : G | ∃ A : Subgroup G, IsMaxElemAbelianIn R0 A ∧ x ∈ A} := by
    simpa [MulAut.conj_apply] using hx'
  exact h2

end CFSG.OddStandard.SmallF3.Omega
