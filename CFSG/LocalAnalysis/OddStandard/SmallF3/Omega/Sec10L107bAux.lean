module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec4Defs

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup

theorem mem_sup_zpowers_iff_of_commute {G : Type} [Group G] {B : Subgroup G} {t : G}
    (hc : ∀ b ∈ B, b * t = t * b) {x : G} :
    x ∈ B ⊔ zpowers t ↔ ∃ b ∈ B, ∃ i : ℤ, x = b * t ^ i := by
  constructor
  · intro hx
    let D : Subgroup G :=
      { carrier := {x | ∃ b ∈ B, ∃ i : ℤ, x = b * t ^ i}
        one_mem' := ⟨1, B.one_mem, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨b, hb, i, rfl⟩ ⟨b', hb', j, rfl⟩
          refine ⟨b * b', B.mul_mem hb hb', i + j, ?_⟩
          have hcomm : (t ^ i) * b' = b' * t ^ i :=
            ((Commute.zpow_left (show Commute t b' from (hc b' hb').symm) i)).eq
          rw [zpow_add]
          calc b * t ^ i * (b' * t ^ j) = b * (t ^ i * b') * t ^ j := by group
            _ = b * (b' * t ^ i) * t ^ j := by rw [hcomm]
            _ = b * b' * (t ^ i * t ^ j) := by group
        inv_mem' := by
          rintro _ ⟨b, hb, i, rfl⟩
          refine ⟨b⁻¹, B.inv_mem hb, -i, ?_⟩
          have hcomm : (t ^ (-i)) * b⁻¹ = b⁻¹ * t ^ (-i) :=
            ((Commute.zpow_left (show Commute t b⁻¹ from
              ((Commute.inv_right (show Commute t b from (hc b hb).symm)))) (-i))).eq
          calc (b * t ^ i)⁻¹ = t ^ (-i) * b⁻¹ := by group
            _ = b⁻¹ * t ^ (-i) := hcomm }
    have hle : B ⊔ zpowers t ≤ D := by
      refine sup_le (fun b hb => ⟨b, hb, 0, by simp⟩) ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨1, B.one_mem, i, by simp⟩
    exact hle hx
  · rintro ⟨b, hb, i, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hb)
      (Subgroup.mem_sup_right (Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) i))

end CFSG.OddStandard.SmallF3.Omega
