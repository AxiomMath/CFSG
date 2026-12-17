module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.S622Defs

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6LeavesNS

open Subgroup CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open scoped commutatorElement

theorem s622IsSimpleSection_comap {Y Z : Type} [Group Y] [Group Z] (π : Y →* Z)
    (hπ : Function.Surjective π) {K : Subgroup Z} (hK : IsSimpleGroup ↥K)
    (hn : ∃ a b : ↥K, a * b ≠ b * a) : S622IsSimpleSection (K.comap π) π.ker := by
  have hmem : ∀ l : Y, ∀ k : ↥K, π l = (k : Z) → l ∈ K.comap π := fun l k hl => by
    rw [mem_comap, hl]
    exact k.2
  refine ⟨Subgroup.ker_le_comap π K, inferInstance, ?_, ?_, ?_⟩
  · intro hkeq
    obtain ⟨a, b, hab⟩ := hn
    have ha1 : a ≠ 1 := fun h1 => hab (by rw [h1]; simp)
    obtain ⟨l, hl⟩ := hπ (a : Z)
    have hl1 : l ∈ π.ker := by
      rw [hkeq]
      exact hmem l a hl
    apply ha1
    apply Subtype.ext
    rw [← hl]
    exact MonoidHom.mem_ker.mp hl1
  · intro N hDN hNL hNn
    set Nb : Subgroup ↥K := (N.map π).subgroupOf K with hNb
    have hNbn : Nb.Normal := by
      refine ⟨fun k hk g => ?_⟩
      obtain ⟨n₀, hn₀, hn₀k⟩ := Subgroup.mem_subgroupOf.mp hk
      obtain ⟨l, hl⟩ := hπ (g : Z)
      have hlK : l ∈ K.comap π := hmem l g hl
      have hn₀L : n₀ ∈ K.comap π := hNL hn₀
      have hc := (Subgroup.normal_subgroupOf_iff hNL).1 hNn n₀ l hn₀ hlK
      refine Subgroup.mem_subgroupOf.mpr ⟨l * n₀ * l⁻¹, hc, ?_⟩
      show π (l * n₀ * l⁻¹) = (g : Z) * (k : Z) * (g : Z)⁻¹
      rw [map_mul, map_mul, map_inv, hl, hn₀k]
    have := hK
    have := hNbn
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal Nb with hbot | htop
    · left
      refine le_antisymm (fun n hn => ?_) hDN
      have hnK : π n ∈ K := hNL hn
      have : (⟨π n, hnK⟩ : ↥K) ∈ Nb := Subgroup.mem_subgroupOf.mpr ⟨n, hn, rfl⟩
      rw [hbot, Subgroup.mem_bot] at this
      exact MonoidHom.mem_ker.mpr (congrArg Subtype.val this)
    · right
      refine le_antisymm hNL (fun l hl => ?_)
      have : (⟨π l, hl⟩ : ↥K) ∈ Nb := by
        rw [htop]
        exact mem_top _
      obtain ⟨n, hn, hnl⟩ := Subgroup.mem_subgroupOf.mp this
      have hker : n⁻¹ * l ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hnl, inv_mul_cancel]
      have e : l = n * (n⁻¹ * l) := by group
      rw [e]
      exact N.mul_mem hn (hDN hker)
  · intro hall
    obtain ⟨a, b, hab⟩ := hn
    obtain ⟨l₁, hl₁⟩ := hπ (a : Z)
    obtain ⟨l₂, hl₂⟩ := hπ (b : Z)
    have h1 := hall l₁ (hmem l₁ a hl₁) l₂ (hmem l₂ b hl₂)
    have h2 : π (l₁ * l₂ * l₁⁻¹ * l₂⁻¹) = 1 := h1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hl₁, hl₂] at h2
    apply hab
    apply Subtype.ext
    have h3 : ⁅(a : Z), (b : Z)⁆ = 1 := h2
    exact commutatorElement_eq_one_iff_mul_comm.mp h3

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6LeavesNS
