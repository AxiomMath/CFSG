module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.DefsBridge
import CFSG.LocalAnalysis.WeakClosure81.FourteenNine
import CFSG.LocalAnalysis.WeakClosure81.SixNine

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.WeakClosure81
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem s16b_barSub_bot_iff_C (D : Data G) {V : Subgroup G} (h : Hyp125 D ⊥ V)
    {A : Subgroup G} (hAM : A ≤ D.M) :
    barSub ⊥ V h.isElemAbelian A = ⊥ ↔ A ≤ centralizer (V : Set G) := by
  have hM := h.pairFacts.le_normalizer
  have hM₀ := h.pairFacts.le_normalizer₀
  rw [barSub_eq_bot_iff h.isElemAbelian hM hM₀ hAM]
  constructor
  · intro hA a ha
    have hc := ((mem_cTilde_iff_centralizes h.isElemAbelian hM hM₀).1 (hA ha)).2
    rw [Subgroup.mem_centralizer_iff]
    intro v hv
    have h1 := Subgroup.mem_bot.1 (hc v hv)
    have h2 : a * v * a⁻¹ = v := mul_inv_eq_one.1 h1
    exact (mul_inv_eq_iff_eq_mul.1 h2).symm
  · intro hA a ha
    refine (mem_cTilde_iff_centralizes h.isElemAbelian hM hM₀).2 ⟨hAM ha, fun v hv => ?_⟩
    have h1 := Subgroup.mem_centralizer_iff.1 (hA ha) v hv
    rw [Subgroup.mem_bot, ← h1]
    simp

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
