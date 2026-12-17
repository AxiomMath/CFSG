module

public import Init.Data.Array.Basic
import CFSG.Certificates.Kernel.Common.Loop

namespace CFSG.KS.BfsL

public theorem forIn_array_yield {α β : Type} (A : Array α) (init : β)
    (f : α → β → Id (ForInStep β)) (P : Nat → β → Prop)
    (h : ∀ j (hj : j < A.size), ∀ b, P j b →
      ∃ b', f A[j] b = pure (ForInStep.yield b') ∧ P (j + 1) b')
    (h0 : P 0 init) : P A.size (Id.run (forIn A init f)) := by
  have := TBfs.forIn_list_yield A.toList init f P (fun j hj b hb => by
    obtain ⟨b', e, p⟩ := h j (by simpa using hj) b hb
    exact ⟨b', by rw [Array.getElem_toList]; exact e, p⟩) h0
  rwa [Array.length_toList, Array.forIn_toList] at this

end CFSG.KS.BfsL
