module

public import CFSG.LieType.ChevTwo.OppCl.Defs

public section

namespace CFSG.LieType.ChevTwo.OppCl.TK

open CFSG.Open CFSG.LieType.BorelTits

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] {H K : Type} [Group H] [Group K]

theorem induces_one (π : H →* K) (ρ : H →* Module.End F V) : Induces π ρ 1 1 := by
  refine ⟨fun h => ⟨h, fun v => ?_, ?_⟩, fun h => ⟨h, fun v => ?_, ?_⟩⟩ <;> simp

theorem induces_mul {π : H →* K} {ρ : H →* Module.End F V} {r s : Equiv.Perm V} {α β : MulAut K}
    (hr : Induces π ρ r α) (hs : Induces π ρ s β) : Induces π ρ (r * s) (α * β) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h₁, hs₁, hβ⟩ := hs.1 h
    obtain ⟨h₂, hr₂, hα⟩ := hr.1 h₁
    refine ⟨h₂, fun v => ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hs₁ v, hr₂ (s v)]
    · rw [MulAut.mul_apply, hβ, hα]
  · obtain ⟨h₁, hr₁, hα⟩ := hr.2 h
    obtain ⟨h₂, hs₂, hβ⟩ := hs.2 h₁
    refine ⟨h₂, fun v => ?_, ?_⟩
    · rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hr₁ v, hs₂ (r⁻¹ v)]
    · rw [mul_inv_rev, MulAut.mul_apply, hα, hβ]

theorem induces_inv {π : H →* K} {ρ : H →* Module.End F V} {r : Equiv.Perm V} {α : MulAut K}
    (hr : Induces π ρ r α) : Induces π ρ r⁻¹ α⁻¹ := by
  refine ⟨hr.2, fun h => ?_⟩
  simpa only [inv_inv] using hr.1 h

theorem normH_of_induces {π : H →* K} {ρ : H →* Module.End F V} {r : Equiv.Perm V} {α : MulAut K}
    (hr : Induces π ρ r α) : NormH ρ r := by
  intro h
  obtain ⟨h', hh', -⟩ := hr.1 h
  exact ⟨h', hh'⟩

end CFSG.LieType.ChevTwo.OppCl.TK
