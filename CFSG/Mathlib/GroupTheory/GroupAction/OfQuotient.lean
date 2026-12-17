module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Init.Core
public import Mathlib.Data.Fintype.Defs

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.GroupAction.OfQuotient`

Lemmas about notions from `Mathlib.GroupTheory.GroupAction.OfQuotient` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem fixedPoints_ne_univ_of_ne_bot {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {D : Subgroup G} (hD : D ≠ ⊥) : MulAction.fixedPoints D (Fin n) ≠ Set.univ := by
  intro hfix
  apply hD
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have hi : i ∈ MulAction.fixedPoints D (Fin n) := by
    rw [hfix]
    exact Set.mem_univ i
  have h := MulAction.mem_fixedPoints.mp hi ⟨x, hx⟩
  simp only [Subgroup.coe_one, Equiv.Perm.one_apply]
  exact h

section

open Equiv MulAction
variable {α : Type*} [Finite α] {E : Subgroup (Perm α)}

omit [Finite α] in
theorem mem_orbit_perm_iff {y z : α} : z ∈ orbit E y ↔ ∃ f ∈ E, f y = z :=
  ⟨fun ⟨f, hf⟩ => ⟨f, f.2, hf⟩, fun ⟨f, hf, hfy⟩ => ⟨⟨f, hf⟩, hfy⟩⟩

end

section

open Subgroup MulAction
variable {V : Type} [CommGroup V]

theorem one_notMem_orbit {X : Subgroup (MulAut V)} {t : V} (ht : t ≠ 1) :
    (1 : V) ∉ orbit X t := by
  rintro ⟨g, hg⟩
  exact ht ((g : MulAut V).map_eq_one_iff.mp hg)

end

section

variable {E : Type*} {V : Type*} [Group E] [Group V] {ρ : E →* MulAut V}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem fixedPoints_comp_top_subtype (ρ : E →* MulAut V) :
    FixedPoints.subgroup (ρ.comp (⊤ : Subgroup E).subtype).range V
      = FixedPoints.subgroup ρ.range V := by
  rw [MonoidHom.range_comp, Subgroup.range_subtype, MonoidHom.range_eq_map]

end

section

theorem apply_eq_of_mem_orbit {Ω : Type} {R : Subgroup (Equiv.Perm Ω)}
    (hRcomm : ∀ x ∈ R, ∀ y ∈ R, x * y = y * x) {v : Equiv.Perm Ω} (hv : v ∈ R) {ω : Ω}
    (hvω : v ω = ω) {x : Ω} (hx : x ∈ MulAction.orbit R ω) : v x = x := by
  obtain ⟨g, rfl⟩ := hx
  show v ((g : Equiv.Perm Ω) ω) = (g : Equiv.Perm Ω) ω
  rw [← Equiv.Perm.mul_apply, hRcomm v hv g g.2, Equiv.Perm.mul_apply, hvω]

theorem mem_fixedPoints_subgroup_mulAut_iff {V : Type*} [Group V] {E : Subgroup (MulAut V)}
    {v : V} : v ∈ FixedPoints.subgroup E V ↔ ∀ σ ∈ E, σ v = v :=
  ⟨fun h σ hσ => h ⟨σ, hσ⟩, fun h σ => h σ σ.2⟩

section

open Equiv Equiv.Perm Subgroup MulAction
variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
lemma mem_orbit_subgroup_iff {P : Subgroup (Perm α)} {x y : α} :
    y ∈ orbit P x ↔ ∃ g ∈ P, g x = y :=
  ⟨fun ⟨p, hp⟩ => ⟨p, p.2, hp⟩, fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩⟩

end

end

end CFSG
