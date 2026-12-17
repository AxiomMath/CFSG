module

public import CFSG.Quasithin.Background.F1Models
public import CFSG.Quasithin.Vol2.Ch1ModO2

namespace CFSG.Quasithin.H13.L1293
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem modO2Image_le_normalizer {H X L : Subgroup G}
    (hX : X ≤ Subgroup.normalizer (L : Set G)) :
    modO2Image H X ≤ Subgroup.normalizer (modO2Image H L : Set (↥H ⧸ CFSG.pCore 2 ↥H)) := by
  refine (Subgroup.map_mono ?_).trans (Subgroup.le_normalizer_map _)
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  exact Subgroup.mem_normalizer_iff.mp (hX hx) (y : G)

end CFSG.Quasithin.H13.L1293

namespace CFSG.Quasithin.Vol2.Ch10.SecB
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mk_mem_normalizer {M₁ J : Subgroup G} {b : G} (hbM : b ∈ M₁)
    (hbJ : b ∈ Subgroup.normalizer (J : Set G)) :
    QuotientGroup.mk' (CFSG.pCore 2 ↥M₁) ⟨b, hbM⟩ ∈
      Subgroup.normalizer (modO2Image M₁ J : Set (↥M₁ ⧸ CFSG.pCore 2 ↥M₁)) := by
  have key : ∀ c : G, ∀ hc : c ∈ M₁, c ∈ Subgroup.normalizer (J : Set G) →
      ∀ y ∈ modO2Image M₁ J, QuotientGroup.mk' (CFSG.pCore 2 ↥M₁) ⟨c, hc⟩ * y *
        (QuotientGroup.mk' (CFSG.pCore 2 ↥M₁) ⟨c, hc⟩)⁻¹ ∈ modO2Image M₁ J := by
    intro c hc hcJ y hy
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    refine Subgroup.mem_map.mpr ⟨⟨c, hc⟩ * x * ⟨c, hc⟩⁻¹, ?_, by simp⟩
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact (Subgroup.mem_normalizer_iff.mp hcJ _).mp hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨key b hbM hbJ y, fun hy => ?_⟩
  have h := key b⁻¹ (M₁.inv_mem hbM) (Subgroup.inv_mem _ hbJ) _ hy
  have e : QuotientGroup.mk' (CFSG.pCore 2 ↥M₁) ⟨b⁻¹, M₁.inv_mem hbM⟩ =
      (QuotientGroup.mk' (CFSG.pCore 2 ↥M₁) ⟨b, hbM⟩)⁻¹ := by
    rw [← map_inv]
    rfl
  rw [e, inv_inv] at h
  simpa [mul_assoc] using h

end CFSG.Quasithin.Vol2.Ch10.SecB
