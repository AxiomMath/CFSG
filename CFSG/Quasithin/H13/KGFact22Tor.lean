module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.QuasithinUnique.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin.H13.KG22

open CFSG.QuasithinUnique

@[expose] def TorusOut {X : Type*} [Group X] (S : Subgroup X) (n : ℕ) : Prop :=
  ∃ (Y Y' : Subgroup X) (w : X),
    Y ≤ Subgroup.normalizer (S : Set X) ∧ Y' ≤ Subgroup.normalizer (S : Set X) ∧
    Subgroup.normalizer (S : Set X) ≤ Y ⊔ Y' ⊔ S ∧
    IsCyclic ↥Y ∧ IsCyclic ↥Y' ∧ Nat.card Y = 2 ^ n - 1 ∧
    (∀ a ∈ Y, ∀ b ∈ Y', a * b = b * a) ∧
    w ∉ Subgroup.normalizer (S : Set X) ∧
    (∀ y ∈ Y, w * y * w⁻¹ = y⁻¹) ∧ ∀ y ∈ Y', w * y * w⁻¹ = y

section Hom

variable {G X : Type*} [Group G] [Group X]

theorem torusOut_of_hom (π : G →* X) {U B Y₀ Y₀' : Subgroup G} {w₀ : G} {n : ℕ}
    (hY₀ : Y₀ ≤ Subgroup.normalizer (U : Set G)) (hY₀' : Y₀' ≤ Subgroup.normalizer (U : Set G))
    (hN : Subgroup.normalizer ((U.map π : Subgroup X) : Set X) ≤ B.map π)
    (hB : B ≤ Y₀ ⊔ Y₀' ⊔ U) (hc : IsCyclic ↥Y₀) (hc' : IsCyclic ↥Y₀')
    (hinj : ∀ y ∈ Y₀, π y = 1 → y = 1) (hcard : Nat.card Y₀ = 2 ^ n - 1)
    (hcomm : ∀ a ∈ Y₀, ∀ b ∈ Y₀', a * b = b * a) (hw : π w₀ ∉ B.map π)
    (hinv : ∀ y ∈ Y₀, w₀ * y * w₀⁻¹ = y⁻¹) (hcen : ∀ y ∈ Y₀', w₀ * y * w₀⁻¹ = y) :
    TorusOut (U.map π) n := by
  refine ⟨Y₀.map π, Y₀'.map π, π w₀, transfer_normalizer π hY₀, transfer_normalizer π hY₀',
    ?_, isCyclic_map π hc, isCyclic_map π hc', (card_map_of_ker π hinj).trans hcard, ?_,
    fun h => hw (hN h), ?_, ?_⟩
  · refine hN.trans ((Subgroup.map_mono hB).trans ?_)
    rw [Subgroup.map_sup, Subgroup.map_sup]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, hcomm a ha b hb]
  · rintro _ ⟨y, hy, rfl⟩
    rw [← map_inv, ← map_mul, ← map_mul, hinv y hy, map_inv]
  · rintro _ ⟨y, hy, rfl⟩
    rw [← map_inv, ← map_mul, ← map_mul, hcen y hy]

end Hom

section Equiv

variable {X X' : Type*} [Group X] [Group X']

theorem TorusOut.map (e : X ≃* X') {S : Subgroup X} {n : ℕ} (h : TorusOut S n) :
    TorusOut (S.map e.toMonoidHom) n := by
  obtain ⟨Y, Y', w, hY, hY', hN, hc, hc', hcard, hcomm, hw, hinv, hcen⟩ := h
  have hN' : Subgroup.normalizer ((S.map e.toMonoidHom : Subgroup X') : Set X') ≤
      (Subgroup.normalizer (S : Set X)).map e.toMonoidHom := by
    intro x hx
    have h1 := transfer_normalizer e.symm.toMonoidHom (le_refl _) ⟨x, hx, rfl⟩
    rw [map_symm_map_mulEquiv] at h1
    exact ⟨e.symm x, h1, by simp⟩
  refine ⟨Y.map e.toMonoidHom, Y'.map e.toMonoidHom, e w,
    transfer_normalizer _ hY, transfer_normalizer _ hY', ?_, isCyclic_map _ hc,
    isCyclic_map _ hc', ?_, ?_, fun h => hw ?_, ?_, ?_⟩
  · refine hN'.trans ((Subgroup.map_mono hN).trans ?_)
    rw [Subgroup.map_sup, Subgroup.map_sup]
  · rw [Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective, hcard]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom]
    rw [← map_mul, ← map_mul, hcomm a ha b hb]
  · obtain ⟨x, hx, hxw⟩ := hN' h
    have : x = w := e.injective hxw
    rwa [← this]
  · rintro _ ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom]
    rw [← map_inv, ← map_mul, ← map_mul, hinv y hy, map_inv]
  · rintro _ ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom]
    rw [← map_inv, ← map_mul, ← map_mul, hcen y hy]

theorem torusOut_of_sylow [Finite X] {n : ℕ} (S₀ : Sylow 2 X) (h : TorusOut (S₀ : Subgroup X) n)
    {S : Subgroup X} (hS : IsSylowTwoOf S ⊤) : TorusOut S n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, rfl⟩ := exists_sylow_of_isSylowTwoOf hS
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X S₀ P
  have h1 := h.map (MulAut.conj g)
  have h2 : (S₀ : Subgroup X).map (MulAut.conj g).toMonoidHom = (P : Subgroup X) := by
    rw [← hg, Sylow.coe_subgroup_smul]
    rfl
  rwa [h2] at h1

theorem torusOut_of_equiv [Finite X] (e : X ≃* X') {n : ℕ}
    (h : ∀ S' : Subgroup X', IsSylowTwoOf S' ⊤ → TorusOut S' n) {S : Subgroup X}
    (hS : IsSylowTwoOf S ⊤) : TorusOut S n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, rfl⟩ := exists_sylow_of_isSylowTwoOf hS
  have hsurj : Function.Surjective (e.toMonoidHom : X → X') := e.surjective
  have : Finite X' := Finite.of_surjective e e.surjective
  have h1 := h _ (HardMathSupport.Curtis.NaturalModuleCensus.isSylowTwoOf_top_of_sylow' (P.mapSurjective hsurj))
  rw [Sylow.coe_mapSurjective] at h1
  have h2 := h1.map e.symm
  rwa [map_symm_map_mulEquiv] at h2

end Equiv

end CFSG.Quasithin.H13.KG22
