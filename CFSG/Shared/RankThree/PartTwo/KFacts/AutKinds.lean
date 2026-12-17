module

public import CFSG.RankThree.PartTwo.KFacts.AutKinds
import CFSG.RankThree.PartTwo.Sec11.SimsR1OddAutL2Mat

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1
open CFSG.RankThree.PartTwo.KFacts
open CFSG.RankThree.PartTwo.Sec11.SimsR1.OddAut (isSolvable_of_commutator_le_comm)

public theorem isSolvable_of_centralizer_comm {Y : Type} [Group Y] {y : Y}
    (hC : ∀ a b : Y, a * y = y * a → b * y = y * b → a * b = b * a)
    (hI : ∀ σ τ : MulAut Y, IsInnerAut (σ * τ * σ⁻¹ * τ⁻¹)) (V : Subgroup (MulAut Y))
    (hV : ∀ α ∈ V, α y = y) : Group.IsSolvable V := by
  refine isSolvable_of_commutator_le_comm V ((Subgroup.centralizer {y}).map MulAut.conj) ?_ ?_
  · rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
    have h₁ := Subgroup.mem_centralizer_iff.mp hg₁ y rfl
    have h₂ := Subgroup.mem_centralizer_iff.mp hg₂ y rfl
    rw [← map_mul, ← map_mul, hC g₁ g₂ h₁.symm h₂.symm]
  · intro σ hσ τ hτ
    obtain ⟨g, hg⟩ := hI σ τ
    have hc : σ * τ * σ⁻¹ * τ⁻¹ ∈ V :=
      mul_mem (mul_mem (mul_mem hσ hτ) (inv_mem hσ)) (inv_mem hτ)
    have hgy : g * y * g⁻¹ = y := by
      have := hV _ hc
      rw [← hg] at this
      simpa using this
    refine ⟨g, Subgroup.mem_centralizer_iff.mpr ?_, hg⟩
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh]
    calc y * g = (g * y * g⁻¹) * g := by rw [hgy]
      _ = g * y := by group

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1
