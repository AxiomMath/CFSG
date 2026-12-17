module

public import CFSG.LocalAnalysis.QuasithinUnique.FusionDatum
public import CFSG.Milestones.QT_unique_Shult_simple_strongly_closed_TI_models
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.QuasithinUnique

open CFSG.Open

theorem isTI_of_centralizer_le {G : Type*} [Group G] {U M : Subgroup G}
    (hM : Subgroup.normalizer (U : Set G) = M)
    (hcent : ∀ u ∈ U, u ≠ 1 → Subgroup.centralizer ({u} : Set G) ≤ M)
    (hfus : ∀ u ∈ U, ∀ g : G, g⁻¹ * u * g ∈ U → ∃ m ∈ M, g⁻¹ * u * g = m⁻¹ * u * m) :
    fusionIsTI U := by
  intro g hne
  by_contra hbot
  apply hne
  have hgM : g ∈ Subgroup.normalizer (U : Set G) := hM ▸ mem_of_inf_conj_ne_bot hcent hfus hbot
  ext x
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply] using (Subgroup.mem_normalizer_iff.mp hgM y).mp hy
  · intro hx
    refine ⟨g⁻¹ * x * g, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hgM) x).mp hx
    simpa using this

theorem UniqueFusionDatum.fusionIsBenderGroup_of_centralizer_le
    {G : Type} [Group G] [Finite G]
    {T M U : Subgroup G} {z : G} (hd : UniqueFusionDatum T M U z)
    (hcent : ∀ u ∈ U, u ≠ 1 → Subgroup.centralizer ({u} : Set G) ≤ M) :
    fusionIsBenderGroup G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hd.setting.simple
  have hT2 : ¬ 2 ∣ T.index := by
    simpa only [index_subgroupOf_top] using hd.setting.sylow.2.2
  let T' : Sylow 2 G := hd.setting.isPGroup.toSylow hT2
  have hUM : U ≤ M := hd.le_T.trans hd.setting.le
  have hfus : ∀ u ∈ U, ∀ g : G, g⁻¹ * u * g ∈ U → ∃ m ∈ M, g⁻¹ * u * g = m⁻¹ * u * m := by
    intro u hu g hg
    refine hd.control u (hUM hu) ⟨1, ?_⟩ g (hUM hg)
    simpa using hd.elem.2 u hu
  exact CFSG.Milestones.qt_unique_shult_simple_strongly_closed_ti_models G hd.setting.nonabelian
    T' U hd.le_T hd.ne_bot hd.elem hd.stronglyClosed
    (isTI_of_centralizer_le hd.normalizer_eq hcent hfus)

end CFSG.QuasithinUnique
