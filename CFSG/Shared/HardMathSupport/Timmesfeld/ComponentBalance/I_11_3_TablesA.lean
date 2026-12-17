module

public import CFSG.Open.GLADefs
import CFSG.HardMathSupport.Timmesfeld.ComponentBalance.I_11_3_TablesA
import CFSG.HardMathSupport.Timmesfeld.Proving.GLAComponentSelf
import CFSG.Mathlib.GroupTheory.Solvable

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims139
open scoped Pointwise
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.GLTheoremB.MovingAround
variable {X : Type} [Group X] [Finite X]

public theorem glaPLayer_ne_bot_of_simple {p : ℕ} (hp : p.Prime) {J : Subgroup X} (hs : IsSimpleGroup ↥J)
    (hnab : ∃ a b : ↥J, a * b ≠ b * a) (hpJ : p ∣ Nat.card ↥J) : GLAPLayer p J ≠ ⊥ := by
  have hZ : Subgroup.center ↥J = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center ↥J) with h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := hnab
      exact hab (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b) a)
  have hq : CFSG.Open.IsQuasisimple ↥J := by
    refine ⟨commutator_eq_top_of_center_eq_bot hZ, ?_⟩
    exact ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).isSimpleGroup
  have hc := CFSG.HardMathSupport.Timmesfeld.Proving.glaPComponent_self hq
    (OmegaFacts.pPrimeCore_eq_bot_of_simple hp hpJ)
  intro hb
  have hJ : J ≤ GLAPLayer p J := le_sSup hc
  rw [hb, le_bot_iff] at hJ
  subst hJ
  obtain ⟨a, b, hab⟩ := hnab
  exact hab (Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.mem_bot.1 a.2,
    Subgroup.mem_bot.1 b.2]))

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims139
