module

public import CFSG.LieType.Steinberg.PartB
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace CFSG.Timmesfeld.RankTwo
open CFSG.LieType
open CFSG.LieType.Steinberg
open scoped commutatorElement MatrixGroups

public theorem injective_of_sl2_charTwo {E : Type} [Field E] [CharP E 2] (hE : 4 ≤ Nat.card E)
    {H : Type*} [Group H] (Θ : Matrix.SpecialLinearGroup (Fin 2) E →* H)
    (hΘ : Θ (sl2Upper 1) ≠ 1) : Function.Injective Θ := by
  have hZ : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) E) = ⊥ :=
    eq_bot_iff.2 fun g hg => (Subgroup.mem_bot).2 (eq_one_of_mem_center_sl2 hg)
  have hs : IsSimpleGroup PSL(2, E) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hE
  set π := QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) E)) with hπdef
  have hπ : Function.Injective π := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hZ]
  rw [← MonoidHom.ker_eq_bot_iff]
  have hN : (Θ.ker.map π).Normal :=
    Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective _)
  rcases (haveI := hN; hs.eq_bot_or_eq_top_of_normal (Θ.ker.map π)) with h | h
  · exact (Subgroup.map_eq_bot_iff_of_injective _ hπ).1 h
  · exfalso
    have hmem : π (sl2Upper 1) ∈ Θ.ker.map π := by
      rw [h]
      exact Subgroup.mem_top _
    obtain ⟨g, hg, hgx⟩ := hmem
    exact hΘ (by rw [← hπ hgx]; exact hg)

end CFSG.Timmesfeld.RankTwo
