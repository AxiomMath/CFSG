module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RepresentationTheory.Subrepresentation
import CFSG.Mathlib.Basic.Countable.Defs
import CFSG.Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.SetLike.Fintype

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem exists_chain_to_top {K V : Type*} [Group K] [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (ρ : Representation (ZMod 2) K V)
    (x : Subrepresentation ρ) :
    ∃ (r : ℕ) (Ws : Fin (r + 1) → Subrepresentation ρ),
      Ws 0 = x ∧ Ws (Fin.last r) = ⊤ ∧ ∀ i : Fin r, Ws i.castSucc ⋖ Ws i.succ := by
  have : Finite (Subrepresentation ρ) :=
    Finite.of_injective (Subrepresentation.toSubmodule (ρ := ρ))
      Subrepresentation.toSubmodule_injective
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    by_cases hx : x = ⊤
    · subst hx
      exact ⟨0, fun _ => ⊤, rfl, rfl, fun i => i.elim0⟩
    · have hlt : x < ⊤ := lt_of_le_of_ne le_top hx
      obtain ⟨z, hxz, -⟩ := exists_covBy_of_lt_of_le (y := ⊤) hlt
      obtain ⟨r, Ws, hW0, hWl, hWs⟩ := ih z hxz.1
      exact ⟨r + 1, Fin.cons x Ws, by rw [Fin.cons_zero],
        by rw [show Fin.last (r + 1) = (Fin.last r).succ from rfl, Fin.cons_succ, hWl],
        g2of_covBy_cons (by rw [hW0]; exact hxz) hWs⟩

end CFSG.LocalAnalysis.RankThreeUC.S15
