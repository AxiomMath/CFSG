module

public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Closure
import TauCeti.Algebra.Group.Subgroup.Pointwise

namespace CFSG
open Subgroup
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem commute_of_mem_closure_of_pairwise {s : Set H} (hc : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x)
    {g h : H} (hg : g ∈ closure s) (hh : h ∈ closure s) : g * h = h * g := by
  have : IsMulCommutative (closure s) :=
    isMulCommutative_closure (fun x hx y hy _ => hc x hx y hy)
  exact congrArg Subtype.val (mul_comm' (⟨g, hg⟩ : closure s) ⟨h, hh⟩)

end CFSG
