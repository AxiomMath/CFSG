module

public import CFSG.Quasithin.Vol2.Ch11SecS12ZI
public import CFSG.Quasithin.Vol2.Ch11SecS12ZL
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecS.C11AmS.S12

open CFSG.Open
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

namespace ZN2

omit [Finite G] in
theorem le_centralizer {L J : Subgroup G} (hJ : ⁅J, J⁆ = J)
    (hc : ∀ x ∈ ⁅L, J⁆, ∀ y ∈ J, x * y = y * x) : L ≤ Subgroup.centralizer (J : Set G) := by
  have h1 : ⁅⁅L, J⁆, J⁆ = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact (hc x hx y hy).symm
  have h2 : ⁅⁅J, L⁆, J⁆ = ⊥ := by rw [Subgroup.commutator_comm J L]; exact h1
  have h3 := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := J) (H₂ := J) (H₃ := L) h2 h1
  rw [hJ, Subgroup.commutator_comm] at h3
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp h3

end ZN2

open ZN2 in
theorem false_of_component_le_normalizer {X₁ L J₁ J₂ : Subgroup G}
    (hJ₁ : CFSG.GorensteinWalter.IsComponentOf J₁ (Subgroup.normalizer (X₁ : Set G)))
    (hJ₂ : CFSG.GorensteinWalter.IsComponentOf J₂ (Subgroup.normalizer (X₁ : Set G)))
    (hne : J₁ ≠ J₂) (hL : commutator ↥L = ⊤) {F : Type} [Field F] [Fintype F]
    (π : ↥L →* Matrix.SpecialLinearGroup (Fin 3) F) (hπ : Function.Surjective π)
    (hker : IsPGroup 2 π.ker) (hLJ₁ : L ≤ Subgroup.normalizer (J₁ : Set G))
    (hLJ₂ : L ≤ Subgroup.normalizer (J₂ : Set G)) (hJ₂L : J₂ ≤ Subgroup.normalizer (L : Set G))
    (hL₁ : ¬ L ≤ Subgroup.centralizer (J₁ : Set G))
    (hL₂ : ¬ L ≤ Subgroup.centralizer (J₂ : Set G)) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hJ₂C := Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (commutator_eq_bot_of_ne hJ₂ hJ₁ (Ne.symm hne))
  have hcomm := commutator_le_inf_of_le_normalizer hLJ₂ hJ₂L
  have hn := normal_subgroupOf_inf_of_le_normalizer hJ₂L
  obtain ⟨hnt₂, hperf₂, hsimp₂⟩ := hJ₂.2.2
  have hq₂ : CFSG.Open.IsQuasisimple ↥J₂ := ⟨hperf₂, hsimp₂⟩
  rcases LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hq₂
    ((L ⊓ J₂).subgroupOf J₂) with hc | ht
  ·
    refine hL₂ (le_centralizer (Goldschmidt.G55.commutator_self_eq_of_isComponentOf hJ₂) fun x hx y hy => ?_)
    have hx' := hcomm hx
    have hz := hc (Subgroup.mem_subgroupOf.mpr hx' : (⟨x, hx'.2⟩ : ↥J₂) ∈ (L ⊓ J₂).subgroupOf J₂)
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨y, hy⟩)).symm
  ·
    have hJ₂L' : J₂ ≤ L := fun w hw => by
      have : (⟨w, hw⟩ : ↥J₂) ∈ (L ⊓ J₂).subgroupOf J₂ := by rw [ht]; exact Subgroup.mem_top _
      exact (Subgroup.mem_subgroupOf.mp this).1
    have hN := centralizer_normal hLJ₁
    have hNt : (Subgroup.centralizer (J₁ : Set G)).subgroupOf L ≠ ⊤ := fun h =>
      hL₁ fun ℓ hℓ => Subgroup.mem_subgroupOf.mp (h ▸ Subgroup.mem_top (⟨ℓ, hℓ⟩ : ↥L))
    have hZ := map_le_center_of_ne_top hL π hπ hker _ hNt
    let ι : ↥J₂ →* ↥L := Subgroup.inclusion hJ₂L'
    have hcen : ∀ w : ↥J₂, (π.comp ι) w ∈
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F) := fun w =>
      hZ ⟨ι w, Subgroup.mem_subgroupOf.mpr (hJ₂C w.2), rfl⟩
    let g := (π.comp ι).codRestrict _ hcen
    have hg : ∀ w : ↥J₂, π (ι w) = 1 := by
      intro w
      have hw : w ∈ commutator ↥J₂ := by rw [hperf₂]; exact Subgroup.mem_top w
      have h1 := Group.Abelianization.commutator_le_ker g hw
      rw [MonoidHom.mem_ker] at h1
      exact congrArg Subtype.val h1
    have h2 : IsPGroup 2 ↥J₂ := by
      intro w
      obtain ⟨k, hk⟩ := hker ⟨ι w, hg w⟩
      refine ⟨k, Subtype.ext ?_⟩
      have := congrArg (fun x : ↥π.ker => ((x : ↥L) : G)) hk
      simpa [ι] using this
    have : Nontrivial ↥J₂ := hnt₂
    have : Group.IsPerfect ↥J₂ := Group.isPerfect_def.mpr hperf₂
    exact Group.IsPerfect.not_isNilpotent ↥J₂ h2.isNilpotent

end CFSG.Quasithin.Vol2.Ch11.SecS.C11AmS.S12
