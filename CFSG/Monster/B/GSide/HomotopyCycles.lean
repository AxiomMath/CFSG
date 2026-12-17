module

public import CFSG.Monster.B.GSide.HomotopyLocal
public import Mathlib.Tactic.ENatToNat
import CFSG.Mathlib.Combinatorics.SimpleGraph.Paths

public section

namespace CFSG.Monster.B.GSide

open SimpleGraph CFSG.Monster.B.Recog

variable {V : Type*} {G : SimpleGraph V}

theorem homotopic_bypass [DecidableEq V] {L : ℕ}
    (hcyc : ∀ (x : V) (c : G.Walk x x), c.IsCycle → c.length ≤ L → Homotopic c .nil)
    {u v : V} (p : G.Walk u v) (hp : p.length ≤ L) : Homotopic p p.bypass := by
  induction p with
  | nil => exact Homotopic.refl _
  | @cons u w v h p ih =>
    rw [Walk.length_cons] at hp
    have ih' := ih (by omega)
    simp only [Walk.bypass]
    split_ifs with hs
    · have htpath : (p.bypass.takeUntil u hs).IsPath := p.bypass_isPath.takeUntil hs
      have htlen : (p.bypass.takeUntil u hs).length ≤ p.length :=
        (p.bypass.length_takeUntil_le_length hs).trans p.length_bypass_le_length
      have hc : Homotopic (Walk.cons h (p.bypass.takeUntil u hs)) .nil := by
        rcases Nat.lt_or_ge (p.bypass.takeUntil u hs).length 2 with hlt | hge
        · exact homotopic_nil_of_length_le_three _ (by rw [Walk.length_cons]; omega)
        · exact hcyc _ _ (isCycle_cons_of_isPath h _ htpath hge) (by rw [Walk.length_cons]; omega)
      have h₂ := hc.append_right (p.bypass.dropUntil u hs)
      rw [Walk.cons_append, Walk.take_spec, Walk.nil_append] at h₂
      exact (ih'.cons h).trans h₂
    · exact ih'.cons h

theorem homotopic_nil_of_forall_isCycle {L : ℕ}
    (hcyc : ∀ (x : V) (c : G.Walk x x), c.IsCycle → c.length ≤ L → Homotopic c .nil)
    {u : V} (p : G.Walk u u) (hp : p.length ≤ L) : Homotopic p .nil := by
  classical
  have h := homotopic_bypass hcyc p hp
  rwa [Walk.eq_nil_iff_nil.2 (Walk.isPath_iff_nil.1 p.bypass_isPath)] at h

end CFSG.Monster.B.GSide
