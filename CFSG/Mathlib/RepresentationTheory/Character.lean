module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.TotallySplit

/-!
# Supplementary lemmas for `Mathlib.RepresentationTheory.Character`

Lemmas about notions from `Mathlib.RepresentationTheory.Character` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe v

namespace CFSG

public theorem representationCharacter_mul_of_fin_one
    {G : Type*} [Group G]
    (ρ : Representation ℂ G (Fin 1 → ℂ)) (g h : G) :
    ρ.character (g * h) = ρ.character g * ρ.character h := by
  have hdim : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
  obtain ⟨c, hc, _⟩ :=
    LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim (ρ g)
  obtain ⟨d, hd, _⟩ :=
    LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim (ρ h)
  have hρgh : ρ (g * h) = (c * d) • (1 : Module.End ℂ (Fin 1 → ℂ)) := by
    rw [map_mul, hc, hd]
    ext v i
    simp [mul_smul, mul_left_comm]
  have hρg : ρ.character g = c := by
    rw [Representation.character, hc]
    simp [hdim]
  have hρh : ρ.character h = d := by
    rw [Representation.character, hd]
    simp [hdim]
  rw [Representation.character, hρgh, hρg, hρh]
  simp [hdim]

end CFSG
