module

public import Mathlib.Algebra.Group.Equiv.Defs

namespace CFSG

public theorem nonabelian_of_mulEquiv {S K : Type*} [Group S] [Group K] (e : S ≃* K)
    (h : ∃ a b : K, a * b ≠ b * a) : ∃ a b : S, a * b ≠ b * a := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨e.symm a, e.symm b, fun h' => hab (by simpa using congrArg e h')⟩

end CFSG
