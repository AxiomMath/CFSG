module

public import Mathlib.RepresentationTheory.Irreducible

namespace CFSG.QuasithinUnique.Setup.SL2Modules
open scoped MatrixGroups
variable {G : Type*} {k : Type*} {V : Type*} [Monoid G] [Field k] [AddCommGroup V] [Module k V]

public theorem isIrreducible_iff (ρ : Representation k G V) : ρ.IsIrreducible ↔ Nontrivial V ∧
    ∀ U : Submodule k V, (∀ g, ∀ u ∈ U, ρ g u ∈ U) → U = ⊥ ∨ U = ⊤ := by
  constructor
  · intro h
    refine ⟨?_, fun U hU => ?_⟩
    · by_contra hv
      rw [not_nontrivial_iff_subsingleton] at hv
      exact bot_ne_top (α := Subrepresentation ρ)
        (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
    · rcases h.eq_bot_or_eq_top (⟨U, fun g _ hv => hU g _ hv⟩ : Subrepresentation ρ) with h1 | h1
      · exact Or.inl (congrArg Subrepresentation.toSubmodule h1)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule h1)
  · rintro ⟨hv, h⟩
    have hnt : Nontrivial (Subrepresentation ρ) := by
      refine ⟨⊥, ⊤, fun h' => ?_⟩
      obtain ⟨x, y, hxy⟩ := hv
      have h1 : (⊥ : Subrepresentation ρ).toSubmodule = (⊤ : Subrepresentation ρ).toSubmodule :=
        congrArg Subrepresentation.toSubmodule h'
      have h2 : (⊥ : Submodule k V) = ⊤ := h1
      have h3 : x - y ∈ (⊥ : Submodule k V) := h2 ▸ Submodule.mem_top
      exact hxy (sub_eq_zero.mp ((Submodule.mem_bot k).mp h3))
    refine ⟨fun Z => ?_⟩
    rcases h Z.toSubmodule (fun g u hu => Z.apply_mem_toSubmodule g hu) with h1 | h1
    · exact Or.inl (Subrepresentation.toSubmodule_injective h1)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h1)

end CFSG.QuasithinUnique.Setup.SL2Modules
