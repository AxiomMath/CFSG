module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.PFsection5_7
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.PFsection5_3
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.Basic
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_1
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_4
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_5
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.RootsOfUnity.Complex
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CFSG.Mathlib.Analysis.Complex.Cardinality
import CFSG.Mathlib.Analysis.InnerProductSpace.Rayleigh
import CFSG.Mathlib.SetTheory.Cardinal.Finite

namespace CFSG
end CFSG
open CFSG

/-!
# Peterfalvi, Section 5, Theorem (5.9)

This file isolates PF `(5.9)(a)` and `(5.9)(b)` as a single theorem target
with separate Lean declarations for the two clauses.  The part `(a)` statement
uses the exponent/argument avatar of the source cyclotomic Galois action.
-/

noncomputable section

open scoped BigOperators
open IsCyclotomicExtension

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section5

universe u v

/-! ## (5.9) -/

/--
Peterfalvi `(5.9)(a)`: under Hypothesis `(2.2)`, if `S ⊆ Irr(L)` and
`Z[S,L#] = Z[S,A]`, then any isometric extension on `Z[S]` commuting with the
Dade transform on `Z[S,A]` also commutes with the cyclotomic Galois transport
on members of `S`.

This is recorded in the repository's exponent/argument avatar: a field
automorphism is represented by an `e`-power companion on group elements.
-/
@[expose] public def theorem_5_9_a_statement
    {G : Type u} [Group G] [Finite G]
    (A : Set G)
    (L : Subgroup G)
    (H : G → Subgroup G)
    (hAL : ∀ a ∈ A, a ∈ L)
    (S : Finset (Section1.ClassFunction L)) : Prop :=
  Section2.Hypothesis2 A L H →
    (∀ X : Section1.ClassFunction L,
      X ∈ S → Section1.IsIrreducibleCharacterOnGroup X) →
      (∀ χ : Section1.ClassFunction L,
        integerSpanOn S puncturedSet χ ↔
          integerSpanOn S (Section4Scratch.subgroupPullbackSet L A) χ) →
        1 < S.card →
          ∀ T1 : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G,
            isCFLinearIsometryOnSpan S T1 →
              mapsIntegerSpanToVirtualCharacters S T1 →
                (∀ χ : Section1.ClassFunction L,
                  integerSpanOn S (Section4Scratch.subgroupPullbackSet L A) χ →
                    T1 χ = Section2.dadeTransform H hAL χ) →
                  ∀ {e : ℕ},
                    e.Coprime (Nat.card G) →
                      (∀ φ : Section1.ClassFunction L,
                        φ ∈ S →
                          ∃ φu : Section1.ClassFunction L,
                            φu ∈ S ∧
                              Section3.classFunctionArgumentPow φ φu e) →
                        ∀ {X Xu : Section1.ClassFunction L},
                          X ∈ S →
                            Xu ∈ S →
                              Section3.classFunctionArgumentPow X Xu e →
                                Section3.classFunctionArgumentPow (T1 X) (T1 Xu) e


private noncomputable def standardizeRepresentation_pf59
    {G : Type u} {V : Type v} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    Representation ℂ G (Fin (Module.finrank ℂ V) → ℂ) := by
  let b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasis ℂ V
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := b.equivFun
  refine
    { toFun := fun g => e.conj (ρ g)
      map_one' := by
        ext x
        simp [LinearEquiv.conj_apply]
      map_mul' := by
        intro g h
        ext x
        simp [LinearEquiv.conj_apply, map_mul] }

private theorem standardizeRepresentation_character_pf59
    {G : Type u} {V : Type v} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    (standardizeRepresentation_pf59 ρ).character g = ρ.character g := by
  dsimp [standardizeRepresentation_pf59, Representation.character]
  exact LinearMap.trace_conj' (R := ℂ) (M := V)
    (N := Fin (Module.finrank ℂ V) → ℂ) (ρ g)
    (Module.Basis.equivFun (Module.finBasis ℂ V))

private theorem standardizeRepresentation_irreducible_pf59
    {G : Type u} {V : Type v} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible (standardizeRepresentation_pf59 ρ) := by
  let b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasis ℂ V
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := b.equivFun
  let eRep : Theory.Representation.RepEquiv ρ (standardizeRepresentation_pf59 ρ) := by
    refine
      { toLinearEquiv := e
        isIntertwining' := ?_ }
    intro g
    ext v i
    simp [standardizeRepresentation_pf59, e, b, b.equivFun_apply]
  exact (Theory.Representation.RepEquiv.irreducible_euqiv eRep).1 hρ

private def dualCoannihilatorSubrepresentation_pf59
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)
    (S : Subrepresentation ρ.dual) : Subrepresentation ρ where
  toSubmodule := S.toSubmodule.dualCoannihilator
  apply_mem_toSubmodule := by
    intro g v hv
    rw [Submodule.mem_dualCoannihilator] at hv ⊢
    intro f hf
    have hS : ρ.dual g⁻¹ f ∈ S.toSubmodule := S.apply_mem_toSubmodule g⁻¹ hf
    have hvzero := hv (ρ.dual g⁻¹ f) hS
    simpa only [Representation.dual_apply, inv_inv, Module.Dual.transpose_apply,
      LinearMap.comp_apply] using hvzero

private theorem dualCoannihilatorSubrepresentation_eq_top_of_eq_bot_pf59
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) :
    dualCoannihilatorSubrepresentation_pf59 ρ (⊥ : Subrepresentation ρ.dual) = ⊤ := by
  apply Subrepresentation.toSubmodule_injective
  change (⊥ : Submodule ℂ (Module.Dual ℂ V)).dualCoannihilator = (⊤ : Submodule ℂ V)
  simp

private theorem dualCoannihilatorSubrepresentation_eq_bot_of_eq_top_pf59
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) :
    dualCoannihilatorSubrepresentation_pf59 ρ (⊤ : Subrepresentation ρ.dual) = ⊥ := by
  apply Subrepresentation.toSubmodule_injective
  change (⊤ : Submodule ℂ (Module.Dual ℂ V)).dualCoannihilator = (⊥ : Submodule ℂ V)
  simp





private theorem degree_conjugateCharacter_eq_of_isIrreducibleCharacterOnGroup_pf59
    {G : Type u} [Group G] [Finite G]
    {χ : Section1.ClassFunction G}
    (hχ : Section1.IsIrreducibleCharacterOnGroup χ) :
    Section1.degree (Section1.conjugateCharacter χ) = Section1.degree χ := by
  rcases hχ with ⟨n, ρ, _hρirr, rfl⟩
  rw [Section1.conjugateCharacter_representationCharacter_eq_dual]
  simp [Section1.degree_representation_character]





public theorem isSignedIrreducibleCharacter_conjugateCharacter_pf59
    {G : Type u} [Group G] [Finite G]
    {χ : Section1.ClassFunction G}
    (hχ : Section3.IsSignedIrreducibleCharacter χ) :
    Section3.IsSignedIrreducibleCharacter (Section1.conjugateCharacter χ) := by
  rcases hχ with ⟨ε, hε, μ, hμ, rfl⟩
  refine ⟨ε, hε, Section1.conjugateCharacter μ,
    Section1.isIrreducibleCharacterOnGroup_conjugateCharacter hμ, ?_⟩
  rcases hε with rfl | rfl <;>
    ext g <;> simp [Section1.conjugateCharacter]

public theorem degree_conjugateCharacter_eq_of_signedIrreducible_pf59
    {G : Type u} [Group G] [Finite G]
    {χ : Section1.ClassFunction G}
    (hχ : Section3.IsSignedIrreducibleCharacter χ) :
    Section1.degree (Section1.conjugateCharacter χ) = Section1.degree χ := by
  rcases hχ with ⟨ε, hε, μ, hμ, rfl⟩
  rcases hε with rfl | rfl
  · simpa using degree_conjugateCharacter_eq_of_isIrreducibleCharacterOnGroup_pf59 hμ
  · calc
      Section1.degree (Section1.conjugateCharacter ((-1 : ℂ) • μ))
          = (-1 : ℂ) * Section1.degree (Section1.conjugateCharacter μ) := by
              simp [Section1.degree_apply, Section1.conjugateCharacter]
      _ = (-1 : ℂ) * Section1.degree μ := by
            rw [degree_conjugateCharacter_eq_of_isIrreducibleCharacterOnGroup_pf59 hμ]
      _ = Section1.degree ((-1 : ℂ) • μ) := by
            simp [Section1.degree_apply]

public theorem conjugateCharacter_ne_neg_of_signedIrreducible_pf59
    {G : Type u} [Group G] [Finite G]
    {χ : Section1.ClassFunction G}
    (hχ : Section3.IsSignedIrreducibleCharacter χ) :
    Section1.conjugateCharacter χ ≠ -χ := by
  intro hEq
  have hdegEq : Section1.degree (Section1.conjugateCharacter χ) = -Section1.degree χ := by
    simpa [Section1.degree] using congrArg Section1.degree hEq
  have hdegConj : Section1.degree (Section1.conjugateCharacter χ) = Section1.degree χ :=
    degree_conjugateCharacter_eq_of_signedIrreducible_pf59 hχ
  have hneg : Section1.degree χ = -Section1.degree χ := by
    calc
      Section1.degree χ = Section1.degree (Section1.conjugateCharacter χ) := hdegConj.symm
      _ = -Section1.degree χ := hdegEq
  have htwo : (2 : ℂ) * Section1.degree χ = 0 := by
    have hsum := congrArg (fun z => z + Section1.degree χ) hneg
    simpa [two_mul, add_comm, add_left_comm, add_assoc] using hsum
  have hdeg0 : Section1.degree χ = 0 := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp htwo).resolve_left h2ne
  exact Section4.degree_ne_zero_of_signed_irreducible_pf41 hχ hdeg0

public theorem signedIrreducible_eq_or_eq_neg_of_scalarProduct_ne_zero_pf59
    {G : Type u} [Group G] [Finite G]
    {χ ψ : Section1.ClassFunction G}
    (hχ : Section3.IsSignedIrreducibleCharacter χ)
    (hψ : Section3.IsSignedIrreducibleCharacter ψ)
    (hsp : Section1.scalarProduct G χ ψ ≠ 0) :
    ψ = χ ∨ ψ = -χ := by
  rcases hχ with ⟨ε, hε, μ, hμ, rfl⟩
  rcases hψ with ⟨δ, hδ, ν, hν, rfl⟩
  by_cases hμν : μ = ν
  · subst hμν
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
    · left
      simp
    · right
      simp
    · right
      simp
    · left
      simp
  · have horth : Section1.scalarProduct G μ ν = 0 :=
      Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne hμ hν hμν
    exfalso
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
    · exact hsp (by simpa using horth)
    · have hzero : Section1.scalarProduct G μ (-ν) = 0 := by
        rw [show (-ν : Section1.ClassFunction G) = (-1 : ℂ) • ν by
              ext g
              simp,
            Section1.scalarProduct_smul_right]
        simp [horth]
      exact hsp (by simpa using hzero)
    · have hzero : Section1.scalarProduct G (-μ) ν = 0 := by
        rw [show (-μ : Section1.ClassFunction G) = (-1 : ℂ) • μ by
              ext g
              simp,
            Section1.scalarProduct_smul_left]
        simp [horth]
      exact hsp (by simpa using hzero)
    · have hzero : Section1.scalarProduct G (-μ) (-ν) = 0 := by
        rw [show (-μ : Section1.ClassFunction G) = (-1 : ℂ) • μ by
              ext g
              simp,
            show (-ν : Section1.ClassFunction G) = (-1 : ℂ) • ν by
              ext g
              simp,
            Section1.scalarProduct_smul_left, Section1.scalarProduct_smul_right]
        simp [horth]
      exact hsp (by simpa using hzero)


public theorem eq_neg_of_scalarProduct_eq_neg_one_signed_pf59
    {G : Type u} [Group G] [Finite G]
    {χ ψ : Section1.ClassFunction G}
    (hχ : Section3.IsSignedIrreducibleCharacter χ)
    (hψ : Section3.IsSignedIrreducibleCharacter ψ)
    (hsp : Section1.scalarProduct G χ ψ = -1) :
    ψ = -χ := by
  rcases signedIrreducible_eq_or_eq_neg_of_scalarProduct_ne_zero_pf59 hχ hψ (by simp [hsp]) with
    hEq | hEq
  · have hself : Section1.scalarProduct G χ χ = 1 := by
      rcases hχ with ⟨ε, hε, μ, hμ, rfl⟩
      rcases hε with rfl | rfl
      · simpa using Section1.scalarProduct_irreducibleCharacter_self hμ
      · calc
          Section1.scalarProduct G ((-1 : ℂ) • μ) ((-1 : ℂ) • μ)
              = (-1 : ℂ) * star (-1 : ℂ) * Section1.scalarProduct G μ μ := by
                  rw [Section1.scalarProduct_smul_left, Section1.scalarProduct_smul_right]
                  ring
          _ = 1 := by simp [Section1.scalarProduct_irreducibleCharacter_self hμ]
    have hcontra : (1 : ℂ) = -1 := by
      simpa [hEq, hself] using hsp
    norm_num at hcontra
  · exact hEq



public theorem scalarProduct_argumentPow_eq_of_coprime_natCard_pf59
    {G : Type u} [Group G] [Finite G]
    {φ ψ : Section1.ClassFunction G} {e : ℕ}
    (he : e.Coprime (Nat.card G)) :
    Section1.scalarProduct G (fun g : G => φ (g ^ e)) (fun g : G => ψ (g ^ e)) =
      Section1.scalarProduct G φ ψ := by
  classical
  let pe : G ≃ G :=
    Equiv.ofBijective (fun g : G => g ^ e)
      (Section3.pow_bijective_of_coprime_natCard_pf39 (G := G) (e := e) he)
  have hsum :
      ∑ g : G, φ (g ^ e) * star (ψ (g ^ e)) =
        ∑ g : G, φ g * star (ψ g) := by
    simpa [pe] using
      (Equiv.sum_comp pe (fun g : G => φ g * star (ψ g)))
  unfold Section1.scalarProduct
  rw [hsum]

public theorem signed_irreducible_eq_of_scalarProduct_eq_one_pf59
    {G : Type u} [Group G] [Finite G]
    {χ ψ : Section1.ClassFunction G}
    (hχ : Section3.IsSignedIrreducibleCharacter χ)
    (hψ : Section3.IsSignedIrreducibleCharacter ψ)
    (hsp : Section1.scalarProduct G χ ψ = 1) :
    ψ = χ := by
  rcases signedIrreducible_eq_or_eq_neg_of_scalarProduct_ne_zero_pf59
      hχ hψ (by simp [hsp]) with hEq | hEq
  · exact hEq
  · have hcontra : (-1 : ℂ) = 1 := by
      calc
        (-1 : ℂ) = Section1.scalarProduct G χ (-χ) := by
            rw [show -χ = (-1 : ℂ) • χ by ext g; simp]
            rw [Section1.scalarProduct_smul_right, scalarProduct_self_of_signedIrreducible_pf54 hχ]
            simp
        _ = 1 := by simpa [hEq] using hsp
    norm_num at hcontra

private noncomputable def matrixMapRepresentation_pf59
    {G : Type u} [Group G] (τ : ℂ ≃+* ℂ)
    {n : ℕ} (ρ : Representation ℂ G (Fin n → ℂ)) :
    Representation ℂ G (Fin n → ℂ) := by
  refine
    { toFun := fun g =>
        Matrix.toLin' ((LinearMap.toMatrix' (ρ g)).map τ.toRingHom)
      map_one' := ?_
      map_mul' := ?_ }
  · apply LinearMap.toMatrix'.injective
    simp [LinearMap.toMatrix'_one]
  · intro g h
    have hmat :
        ((LinearMap.toMatrix' (ρ (g * h))).map τ.toRingHom) =
          ((LinearMap.toMatrix' (ρ g)).map τ.toRingHom) *
            ((LinearMap.toMatrix' (ρ h)).map τ.toRingHom) := by
      simp [LinearMap.toMatrix'_mul, map_mul]
    calc
      Matrix.toLin' ((LinearMap.toMatrix' (ρ (g * h))).map τ.toRingHom)
          = Matrix.toLin'
              (((LinearMap.toMatrix' (ρ g)).map τ.toRingHom) *
                ((LinearMap.toMatrix' (ρ h)).map τ.toRingHom)) := by
              rw [hmat]
      _ = Matrix.toLin' ((LinearMap.toMatrix' (ρ g)).map τ.toRingHom) ∘ₗ
            Matrix.toLin' ((LinearMap.toMatrix' (ρ h)).map τ.toRingHom) := by
              simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul]
      _ = Matrix.toLin' ((LinearMap.toMatrix' (ρ g)).map τ.toRingHom) *
            Matrix.toLin' ((LinearMap.toMatrix' (ρ h)).map τ.toRingHom) := by
              rw [Module.End.mul_eq_comp]

private theorem matrixMapRepresentation_pf59_character
    {G : Type u} [Group G] (τ : ℂ ≃+* ℂ)
    {n : ℕ} (ρ : Representation ℂ G (Fin n → ℂ)) (g : G) :
    (matrixMapRepresentation_pf59 (G := G) τ ρ).character g = τ (ρ.character g) := by
  unfold matrixMapRepresentation_pf59
  change
    LinearMap.trace ℂ (Fin n → ℂ)
        (Matrix.toLin' ((LinearMap.toMatrix' (ρ g)).map τ.toRingHom)) =
      τ (ρ.character g)
  calc
    LinearMap.trace ℂ (Fin n → ℂ)
        (Matrix.toLin' ((LinearMap.toMatrix' (ρ g)).map τ.toRingHom))
        = τ ((LinearMap.toMatrix' (ρ g)).trace) := by
            rw [Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq]
            simp [Matrix.trace]
    _ = τ (LinearMap.trace ℂ (Fin n → ℂ) (ρ g)) := by
          congr 1
          exact (LinearMap.trace_eq_matrix_trace ℂ
            (Pi.basisFun ℂ (Fin n)) (ρ g)).symm
    _ = τ (ρ.character g) := by
          rw [Representation.character]

private theorem irreducibleCharacterOnGroup_argumentPow_of_ringEquiv_pf59
    {G : Type u} [Group G] [Finite G]
    {χ : Section1.ClassFunction G}
    (hχ : Section1.IsIrreducibleCharacterOnGroup χ)
    {e : ℕ} (he : e.Coprime (Nat.card G))
    (τ : ℂ ≃+* ℂ)
    (hτ : ∀ g : G, τ (χ g) = χ (g ^ e)) :
    Section1.IsIrreducibleCharacterOnGroup (fun g : G => χ (g ^ e)) := by
  have hχself : Section1.scalarProduct G χ χ = 1 :=
    Section1.scalarProduct_irreducibleCharacter_self hχ
  rcases hχ with ⟨n, ρ, _hirr, hchar⟩
  let ρτ : Representation ℂ G (Fin n → ℂ) := matrixMapRepresentation_pf59 τ ρ
  have hcharτ : ∀ g : G, ρτ.character g = χ (g ^ e) := by
    intro g
    have hτρ : τ (ρ.character g) = ρ.character (g ^ e) := by
      simpa [hchar] using hτ g
    calc
      ρτ.character g = τ (ρ.character g) := by
        simpa [ρτ] using matrixMapRepresentation_pf59_character (G := G) τ ρ g
      _ = ρ.character (g ^ e) := hτρ
      _ = χ (g ^ e) := by rw [hchar]
  have hnorm :
      Section1.scalarProduct G (fun g : G => χ (g ^ e)) (fun g : G => χ (g ^ e)) = 1 := by
    calc
      Section1.scalarProduct G (fun g : G => χ (g ^ e)) (fun g : G => χ (g ^ e)) =
        Section1.scalarProduct G χ χ :=
          scalarProduct_argumentPow_eq_of_coprime_natCard_pf59
            (G := G) (φ := χ) (ψ := χ) (e := e) he
      _ = 1 := hχself
  have hcfτ : Section1.IsClassFunction ρτ.character := by
    intro x g
    simpa [mul_assoc] using Representation.char_conj (ρ := ρτ) g x
  have hinnerτ :
      Theory.Character.classFunctionInner (Theory.Character.characterClassFunction ρτ) (Theory.Character.characterClassFunction ρτ) =
        Section1.scalarProduct G (fun g : G => χ (g ^ e)) (fun g : G => χ (g ^ e)) := by
    calc
      Theory.Character.classFunctionInner (Theory.Character.characterClassFunction ρτ) (Theory.Character.characterClassFunction ρτ) =
          Section1.scalarProduct G ρτ.character ρτ.character := by
            change Theory.Character.classFunctionInner
                (Section1.toConjClassFunction ρτ.character hcfτ)
                (Section1.toConjClassFunction ρτ.character hcfτ) =
              Section1.scalarProduct G ρτ.character ρτ.character
            exact Section1.classFunctionInner_toConjClassFunction
              ρτ.character ρτ.character hcfτ hcfτ
      _ = Section1.scalarProduct G (fun g : G => χ (g ^ e)) (fun g : G => χ (g ^ e)) := by
            congr 1 <;> ext g <;> exact hcharτ g
  have hirrτ : Representation.IsIrreducible ρτ := by
    apply (Theory.Character.irreducible_iff_character_norm_one (ρ := ρτ)).2
    rw [hinnerτ]
    exact hnorm
  exact ⟨n, ρτ, hirrτ, (funext hcharτ).symm⟩

private theorem same_sign_smul_ne_neg_same_sign_smul_pf59
    {G : Type u} [Group G] [Finite G]
    {ε : ℂ}
    (hε : Section1.IsSign ε)
    {μ ν : Section1.ClassFunction G}
    (hμ : Section1.IsIrreducibleCharacterOnGroup μ)
    (hν : Section1.IsIrreducibleCharacterOnGroup ν) :
    ε • ν ≠ -(ε • μ) := by
  intro hEq
  rcases Section4.positiveNatDegree_of_irreducible_pf43 hμ with
    ⟨m, hmpos, hμdeg⟩
  rcases Section4.positiveNatDegree_of_irreducible_pf43 hν with
    ⟨n, hnpos, hνdeg⟩
  have hμ1 : μ 1 = (m : ℂ) := by
    simpa [Section1.degree_apply] using hμdeg
  have hν1 : ν 1 = (n : ℂ) := by
    simpa [Section1.degree_apply] using hνdeg
  have hdegEq : ε * (n : ℂ) = -(ε * (m : ℂ)) := by
    calc
      ε * (n : ℂ) = Section1.degree (ε • ν) := by
            simp [Section1.degree_apply, hν1, smul_eq_mul]
      _ = Section1.degree (-(ε • μ)) := by simp [hEq]
      _ = -Section1.degree (ε • μ) := by simp [Section1.degree]
      _ = -(ε * (m : ℂ)) := by
            simp [Section1.degree_apply, hμ1, smul_eq_mul]
  rcases hε with rfl | rfl
  · have hdegRe : (n : ℝ) = -(m : ℝ) := by
      simpa using congrArg Complex.re hdegEq
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    nlinarith
  · have hdegRe : -(n : ℝ) = (m : ℝ) := by
      simpa using congrArg Complex.re hdegEq
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    nlinarith

public theorem virtualCharacter_apply_galois_eq_argumentPow_aux_pf59
    {G : Type u} [Group G] [Finite G]
    {χ : Section1.ClassFunction G}
    {N e : ℕ} {τ : Gal(ℂ/ℚ)}
    (hτroot : ∀ z : ℂ, z ^ N = 1 → τ z = z ^ e)
    (hχ : Theory.Character.IsVirtualCharacter χ)
    (hdivGN : Nat.card G ∣ N) :
    ∀ g : G, τ (χ g) = χ (g ^ e) := by
  classical
  rcases hχ with ⟨r, m, n, ρ, hχeq⟩
  intro g
  rw [hχeq, Theory.Character.virtualCharacterOfRepresentations]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  have hρg :=
    Section1.representation_character_apply_galois_eq_argumentPow
      (N := N) (e := e) (τ := τ) hτroot (ρ i) hdivGN g
  simp [map_mul, hρg]

public theorem isIrreducibleCharacterOnGroup_argumentPow_pf59
    {G : Type u} [Group G] [Finite G]
    {χ : Section1.ClassFunction G}
    (hχ : Section1.IsIrreducibleCharacterOnGroup χ)
    {e : ℕ} (he : e.Coprime (Nat.card G)) :
    Section1.IsIrreducibleCharacterOnGroup (fun g : G => χ (g ^ e)) := by
  rcases hχ with ⟨n, ρ, hρirr, hchar⟩
  have hcardGne : Nat.card G ≠ 0 := (Nat.card_pos (α := G)).ne'
  rcases complex_galois_aut_pow_on_roots_pf59
      (n := Nat.card G) (e := e) hcardGne he with ⟨τ, hτroot⟩
  have hτ : ∀ g : G, τ (χ g) = χ (g ^ e) := by
    intro g
    calc
      τ (χ g) = τ (ρ.character g) := by rw [hchar]
      _ = ρ.character (g ^ e) := by
            exact Section1.representation_character_apply_galois_eq_argumentPow
              (N := Nat.card G) (e := e) (τ := τ) hτroot ρ dvd_rfl g
      _ = χ (g ^ e) := by rw [hchar]
  exact irreducibleCharacterOnGroup_argumentPow_of_ringEquiv_pf59
    (G := G) (χ := χ) ⟨n, ρ, hρirr, hchar⟩ he τ hτ

private theorem isSignedIrreducibleCharacter_argumentPow_pf59
    {G : Type u} [Group G] [Finite G]
    {χ : Section1.ClassFunction G}
    (hχ : Section3.IsSignedIrreducibleCharacter χ)
    {e : ℕ} (he : e.Coprime (Nat.card G)) :
    Section3.IsSignedIrreducibleCharacter (fun g : G => χ (g ^ e)) := by
  rcases hχ with ⟨ε, hε, μ, hμ, rfl⟩
  refine ⟨ε, hε, (fun g : G => μ (g ^ e)), ?_, ?_⟩
  · exact isIrreducibleCharacterOnGroup_argumentPow_pf59 hμ he
  · ext g
    simp

public theorem galois_dadeTransform_pf59
    {G : Type u} [Group G]
    {A : Set G} {L : Subgroup G}
    (H : G → Subgroup G)
    (hAL : ∀ a ∈ A, a ∈ L)
    (τ : Gal(ℂ/ℚ))
    (α : Section1.ClassFunction L) :
    (fun g : G => τ (Section2.dadeTransform H hAL α g)) =
      Section2.dadeTransform H hAL (fun l : L => τ (α l)) := by
  ext g
  by_cases hg : ∃ a ∈ A, ∃ h ∈ H a, Section2.conjugateIn g (a * h)
  · simp [Section2.dadeTransform, hg]
  · simp [Section2.dadeTransform, hg]

private theorem classFunctionArgumentPow_smul_pf59
    {G : Type*} [Group G]
    {φ ψ : Section1.ClassFunction G}
    {e : ℕ} (z : ℂ)
    (h : Section3.classFunctionArgumentPow φ ψ e) :
    Section3.classFunctionArgumentPow ((z : ℂ) • φ) ((z : ℂ) • ψ) e := by
  intro g
  simp [h g]

private theorem classFunctionArgumentPow_sub_pf59
    {G : Type*} [Group G]
    {φ₁ φ₂ ψ₁ ψ₂ : Section1.ClassFunction G}
    {e : ℕ}
    (h₁ : Section3.classFunctionArgumentPow φ₁ ψ₁ e)
    (h₂ : Section3.classFunctionArgumentPow φ₂ ψ₂ e) :
    Section3.classFunctionArgumentPow (φ₁ - φ₂) (ψ₁ - ψ₂) e := by
  intro g
  simp [h₁ g, h₂ g]

private theorem degree_eq_of_classFunctionArgumentPow_pf59
    {G : Type*} [Group G]
    {φ ψ : Section1.ClassFunction G}
    {e : ℕ}
    (h : Section3.classFunctionArgumentPow φ ψ e) :
    Section1.degree ψ = Section1.degree φ := by
  simpa [Section1.degree] using h 1

private theorem classFunctionArgumentPow_source_eq_of_target_eq_pf59
    {G : Type u} [Group G] [Finite G]
    {φ ψ φu ψu : Section1.ClassFunction G}
    {e : ℕ}
    (he : e.Coprime (Nat.card G))
    (hφ : Section3.classFunctionArgumentPow φ φu e)
    (hψ : Section3.classFunctionArgumentPow ψ ψu e)
    (hu : φu = ψu) :
    φ = ψ := by
  ext g
  obtain ⟨x, rfl⟩ := pow_surjective_of_coprime_natCard_pf59 (G := G) (e := e) he g
  simpa [hφ x, hψ x] using congrArg (fun η : Section1.ClassFunction G => η x) hu

public theorem theorem_5_9_a
    {G : Type u} [Group G] [Finite G]
    (A : Set G)
    (L : Subgroup G)
    (H : G → Subgroup G)
    (hAL : ∀ a ∈ A, a ∈ L)
    (S : Finset (Section1.ClassFunction L)) :
    theorem_5_9_a_statement A L H hAL S := by
  intro h22 hIrrS hSpanEq hcard T1 hIso hVirt hAgree e he hClosed X Xu hXS hXuS hArg
  classical
  have hXspan : integerSpan S X := integerSpan_of_mem S hXS
  have hXuspan : integerSpan S Xu := integerSpan_of_mem S hXuS
  have hTXvirt : Theory.Character.IsVirtualCharacter (T1 X) := hVirt X hXspan
  have hTXuvirt : Theory.Character.IsVirtualCharacter (T1 Xu) := hVirt Xu hXuspan
  have hTXself : Section1.scalarProduct G (T1 X) (T1 X) = 1 := by
    calc
      Section1.scalarProduct G (T1 X) (T1 X)
          = Section1.scalarProduct L X X := hIso X X hXspan hXspan
      _ = 1 := Section1.scalarProduct_irreducibleCharacter_self (hIrrS X hXS)
  have hTXuself : Section1.scalarProduct G (T1 Xu) (T1 Xu) = 1 := by
    calc
      Section1.scalarProduct G (T1 Xu) (T1 Xu)
          = Section1.scalarProduct L Xu Xu := hIso Xu Xu hXuspan hXuspan
      _ = 1 := Section1.scalarProduct_irreducibleCharacter_self (hIrrS Xu hXuS)
  have hTXsigned : Section3.IsSignedIrreducibleCharacter (T1 X) :=
    Section3.signed_irreducible_of_virtual_norm_one_pf39 hTXvirt hTXself
  have hTXusigned : Section3.IsSignedIrreducibleCharacter (T1 Xu) :=
    Section3.signed_irreducible_of_virtual_norm_one_pf39 hTXuvirt hTXuself
  have heL : e.Coprime (Nat.card L) := by
    exact Nat.Coprime.of_dvd_right (Subgroup.card_subgroup_dvd_card L) he
  obtain ⟨ψ, hψS, hψne⟩ : ∃ ψ, ψ ∈ S ∧ ψ ≠ X := by
    by_contra hNo
    push Not at hNo
    have hsubset : S ⊆ ({X} : Finset (Section1.ClassFunction L)) := by
      intro φ hφ
      simp [hNo φ hφ]
    have hcardle := Finset.card_le_card hsubset
    simp at hcardle
    linarith
  obtain ⟨ψu, hψuS, hψArg⟩ := hClosed ψ hψS
  have hψspan : integerSpan S ψ := integerSpan_of_mem S hψS
  have hψuspan : integerSpan S ψu := integerSpan_of_mem S hψuS
  have hTψvirt : Theory.Character.IsVirtualCharacter (T1 ψ) := hVirt ψ hψspan
  have hTψself : Section1.scalarProduct G (T1 ψ) (T1 ψ) = 1 := by
    calc
      Section1.scalarProduct G (T1 ψ) (T1 ψ)
          = Section1.scalarProduct L ψ ψ := hIso ψ ψ hψspan hψspan
      _ = 1 := Section1.scalarProduct_irreducibleCharacter_self (hIrrS ψ hψS)
  have hTψsigned : Section3.IsSignedIrreducibleCharacter (T1 ψ) :=
    Section3.signed_irreducible_of_virtual_norm_one_pf39 hTψvirt hTψself
  rcases Section4.positiveNatDegree_of_irreducible_pf43 (hIrrS X hXS) with
    ⟨nX, hnXpos, hdegX⟩
  rcases Section4.positiveNatDegree_of_irreducible_pf43 (hIrrS ψ hψS) with
    ⟨nψ, hnψpos, hdegψ⟩
  have hdegXu : Section1.degree Xu = (nX : ℂ) := by
    rw [degree_eq_of_classFunctionArgumentPow_pf59 hArg, hdegX]
  have hdegψu : Section1.degree ψu = (nψ : ℂ) := by
    rw [degree_eq_of_classFunctionArgumentPow_pf59 hψArg, hdegψ]
  have hψu_ne_Xu : ψu ≠ Xu := by
    intro hEq
    exact hψne
      (classFunctionArgumentPow_source_eq_of_target_eq_pf59
        (G := L) (e := e) heL hψArg hArg hEq)
  let χ : Section1.ClassFunction L :=
    ((nψ : ℂ) • X) - ((nX : ℂ) • ψ)
  let χu : Section1.ClassFunction L :=
    ((nψ : ℂ) • Xu) - ((nX : ℂ) • ψu)
  have hχspanOn : integerSpanOn S puncturedSet χ := by
    dsimp [χ]
    exact degree_zero_combo_mem_integerSpanOn_punctured_pf58
      nψ nX hXspan hψspan hdegX hdegψ
  have hχuSpanOn : integerSpanOn S puncturedSet χu := by
    dsimp [χu]
    exact degree_zero_combo_mem_integerSpanOn_punctured_pf58
      nψ nX hXuspan hψuspan hdegXu hdegψu
  have hχA : integerSpanOn S (Section4Scratch.subgroupPullbackSet L A) χ :=
    (hSpanEq χ).mp hχspanOn
  have hχuA : integerSpanOn S (Section4Scratch.subgroupPullbackSet L A) χu :=
    (hSpanEq χu).mp hχuSpanOn
  have hχArg : Section3.classFunctionArgumentPow χ χu e := by
    dsimp [χ, χu]
    exact classFunctionArgumentPow_sub_pf59
      (classFunctionArgumentPow_smul_pf59 (nψ : ℂ) hArg)
      (classFunctionArgumentPow_smul_pf59 (nX : ℂ) hψArg)
  have hTχ : T1 χ = Section2.dadeTransform H hAL χ := hAgree χ hχA
  have hTχu : T1 χu = Section2.dadeTransform H hAL χu := hAgree χu hχuA
  have hχvirtSource : Theory.Character.IsVirtualCharacter χ := by
    rcases hχA.1 with ⟨v, hv⟩
    rw [hv]
    refine isVirtualCharacter_evalCoeff_pf56 _ ?_ v
    intro Y
    exact Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup (hIrrS Y Y.2)
  have hTχvirt : Theory.Character.IsVirtualCharacter (T1 χ) := hVirt χ hχA.1
  have hTχ1 : (T1 χ) 1 = 0 := by
    rw [hTχ]
    exact Section2.dadeTransform_eq_zero_of_not_mem_support
      (H := H) (hAL := hAL) (α := χ) (g := 1)
      (Section8.one_not_mem_dadeSupport_of_hypothesis2 h22)
  have hvanish1 : (((nψ : ℂ) • T1 X) - ((nX : ℂ) • T1 ψ)) 1 = 0 := by
    calc
      (((nψ : ℂ) • T1 X) - ((nX : ℂ) • T1 ψ)) 1 = (T1 χ) 1 := by
        simp [χ, map_sub, map_smul]
      _ = 0 := hTχ1
  rcases hTXsigned with ⟨εX, hεX, μX, hμX, hTXeq⟩
  rcases hTψsigned with ⟨εψ, hεψ, μψ, hμψ, hTψeq⟩
  have hTXsigned' : Section3.IsSignedIrreducibleCharacter (T1 X) := ⟨εX, hεX, μX, hμX, hTXeq⟩
  have hTψsigned' : Section3.IsSignedIrreducibleCharacter (T1 ψ) := ⟨εψ, hεψ, μψ, hμψ, hTψeq⟩
  rcases Section4.positiveNatDegree_of_irreducible_pf43 hμX with
    ⟨mX, hmXpos, hμXdeg⟩
  rcases Section4.positiveNatDegree_of_irreducible_pf43 hμψ with
    ⟨mψ, hmψpos, hμψdeg⟩
  have hdegT1X : Section1.degree (T1 X) = εX * (mX : ℂ) := by
    calc
      Section1.degree (T1 X) = Section1.degree (εX • μX) := by rw [hTXeq]
      _ = εX * Section1.degree μX := by
            simp [Section1.degree, smul_eq_mul]
      _ = εX * (mX : ℂ) := by rw [hμXdeg]
  have hdegT1ψ : Section1.degree (T1 ψ) = εψ * (mψ : ℂ) := by
    calc
      Section1.degree (T1 ψ) = Section1.degree (εψ • μψ) := by rw [hTψeq]
      _ = εψ * Section1.degree μψ := by
            simp [Section1.degree, smul_eq_mul]
      _ = εψ * (mψ : ℂ) := by rw [hμψdeg]
  have hdegRelation :
      (nψ : ℂ) * Section1.degree (T1 X) -
          (nX : ℂ) * Section1.degree (T1 ψ) = 0 := by
    simpa [Section1.degree, χ, map_sub, map_smul, smul_eq_mul, mul_assoc,
      mul_comm, mul_left_comm, sub_eq_add_neg] using hvanish1
  have hsameSignψ : εψ = εX := by
    rcases hεX with rfl | rfl <;> rcases hεψ with rfl | rfl
    · rfl
    · exfalso
      have hsum : ((nψ : ℂ) * (mX : ℂ) + (nX : ℂ) * (mψ : ℂ)) = 0 := by
        simpa [hdegT1X, hdegT1ψ, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
          mul_assoc, mul_comm, mul_left_comm]
          using hdegRelation
      have hsumRe : (nψ : ℝ) * mX + (nX : ℝ) * mψ = 0 := by
        simpa using congrArg Complex.re hsum
      have hnψR : (0 : ℝ) < nψ := by exact_mod_cast hnψpos
      have hnXR : (0 : ℝ) < nX := by exact_mod_cast hnXpos
      have hmXR : (0 : ℝ) < mX := by exact_mod_cast hmXpos
      have hmψR : (0 : ℝ) < mψ := by exact_mod_cast hmψpos
      nlinarith
    · exfalso
      have hsum : -((nψ : ℂ) * (mX : ℂ) + (nX : ℂ) * (mψ : ℂ)) = 0 := by
        simpa [hdegT1X, hdegT1ψ, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
          mul_assoc, mul_comm, mul_left_comm]
          using hdegRelation
      have hsumRe : -((nψ : ℝ) * mX + (nX : ℝ) * mψ) = 0 := by
        simpa using congrArg Complex.re hsum
      have hnψR : (0 : ℝ) < nψ := by exact_mod_cast hnψpos
      have hnXR : (0 : ℝ) < nX := by exact_mod_cast hnXpos
      have hmXR : (0 : ℝ) < mX := by exact_mod_cast hmXpos
      have hmψR : (0 : ℝ) < mψ := by exact_mod_cast hmψpos
      nlinarith
    · rfl
  have hsameSignOf_mem :
      ∀ {φ : Section1.ClassFunction L}, φ ∈ S →
        ∃ μ : Section1.ClassFunction G,
          Section1.IsIrreducibleCharacterOnGroup μ ∧
          T1 φ = εX • μ := by
    intro φ hφ
    by_cases hφX : φ = X
    · subst hφX
      exact ⟨μX, hμX, hTXeq⟩
    · have hφspan : integerSpan S φ := integerSpan_of_mem S hφ
      have hTφvirt : Theory.Character.IsVirtualCharacter (T1 φ) := hVirt φ hφspan
      have hTφself : Section1.scalarProduct G (T1 φ) (T1 φ) = 1 := by
        calc
          Section1.scalarProduct G (T1 φ) (T1 φ)
              = Section1.scalarProduct L φ φ := hIso φ φ hφspan hφspan
          _ = 1 := Section1.scalarProduct_irreducibleCharacter_self (hIrrS φ hφ)
      have hTφsigned : Section3.IsSignedIrreducibleCharacter (T1 φ) :=
        Section3.signed_irreducible_of_virtual_norm_one_pf39 hTφvirt hTφself
      rcases hTφsigned with ⟨εφ, hεφ, μφ, hμφ, hTφeq⟩
      rcases Section4.positiveNatDegree_of_irreducible_pf43 (hIrrS φ hφ) with
        ⟨nφ, hnφpos, hdegφ⟩
      let χφ : Section1.ClassFunction L :=
        ((nφ : ℂ) • X) - ((nX : ℂ) • φ)
      have hχφspanOn : integerSpanOn S puncturedSet χφ := by
        dsimp [χφ]
        exact degree_zero_combo_mem_integerSpanOn_punctured_pf58
          nφ nX hXspan hφspan hdegX hdegφ
      have hχφA : integerSpanOn S (Section4Scratch.subgroupPullbackSet L A) χφ :=
        (hSpanEq χφ).mp hχφspanOn
      have hTχφ : T1 χφ = Section2.dadeTransform H hAL χφ := hAgree χφ hχφA
      have hTχφ1 : (T1 χφ) 1 = 0 := by
        rw [hTχφ]
        exact Section2.dadeTransform_eq_zero_of_not_mem_support
          (H := H) (hAL := hAL) (α := χφ) (g := 1)
          (Section8.one_not_mem_dadeSupport_of_hypothesis2 h22)
      have hvanishφ : (((nφ : ℂ) • T1 X) - ((nX : ℂ) • T1 φ)) 1 = 0 := by
        calc
          (((nφ : ℂ) • T1 X) - ((nX : ℂ) • T1 φ)) 1 = (T1 χφ) 1 := by
            simp [χφ, map_sub, map_smul]
          _ = 0 := hTχφ1
      rcases Section4.positiveNatDegree_of_irreducible_pf43 hμφ with
        ⟨mφ, hmφpos, hμφdeg⟩
      have hdegT1φ : Section1.degree (T1 φ) = εφ * (mφ : ℂ) := by
        calc
          Section1.degree (T1 φ) = Section1.degree (εφ • μφ) := by rw [hTφeq]
          _ = εφ * Section1.degree μφ := by
                simp [Section1.degree, smul_eq_mul]
          _ = εφ * (mφ : ℂ) := by rw [hμφdeg]
      have hdegRelationφ :
          (nφ : ℂ) * Section1.degree (T1 X) -
              (nX : ℂ) * Section1.degree (T1 φ) = 0 := by
        simpa [Section1.degree, χφ, map_sub, map_smul, smul_eq_mul, mul_assoc,
          mul_comm, mul_left_comm, sub_eq_add_neg] using hvanishφ
      have hsameSignφ : εφ = εX := by
        rcases hεX with rfl | rfl <;> rcases hεφ with rfl | rfl
        · rfl
        · exfalso
          have hsum : ((nφ : ℂ) * (mX : ℂ) + (nX : ℂ) * (mφ : ℂ)) = 0 := by
            simpa [hdegT1X, hdegT1φ, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
              mul_assoc, mul_comm, mul_left_comm]
              using hdegRelationφ
          have hsumRe : (nφ : ℝ) * mX + (nX : ℝ) * mφ = 0 := by
            simpa using congrArg Complex.re hsum
          have hnφR : (0 : ℝ) < nφ := by exact_mod_cast hnφpos
          have hnXR : (0 : ℝ) < nX := by exact_mod_cast hnXpos
          have hmXR : (0 : ℝ) < mX := by exact_mod_cast hmXpos
          have hmφR : (0 : ℝ) < mφ := by exact_mod_cast hmφpos
          nlinarith
        · exfalso
          have hsum : -((nφ : ℂ) * (mX : ℂ) + (nX : ℂ) * (mφ : ℂ)) = 0 := by
            simpa [hdegT1X, hdegT1φ, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
              mul_assoc, mul_comm, mul_left_comm]
              using hdegRelationφ
          have hsumRe : -((nφ : ℝ) * mX + (nX : ℝ) * mφ) = 0 := by
            simpa using congrArg Complex.re hsum
          have hnφR : (0 : ℝ) < nφ := by exact_mod_cast hnφpos
          have hnXR : (0 : ℝ) < nX := by exact_mod_cast hnXpos
          have hmXR : (0 : ℝ) < mX := by exact_mod_cast hmXpos
          have hmφR : (0 : ℝ) < mφ := by exact_mod_cast hmφpos
          nlinarith
        · rfl
      exact ⟨μφ, hμφ, by simpa [hsameSignφ] using hTφeq⟩
  obtain ⟨μXu, hμXu, hTXueq⟩ := hsameSignOf_mem hXuS
  obtain ⟨μψu, hμψu, hTψueq⟩ := hsameSignOf_mem hψuS
  have hTXpowSigned :
      Section3.IsSignedIrreducibleCharacter (fun g : G => T1 X (g ^ e)) := by
    exact isSignedIrreducibleCharacter_argumentPow_pf59 hTXsigned' he
  have hTψpowSigned :
      Section3.IsSignedIrreducibleCharacter (fun g : G => T1 ψ (g ^ e)) := by
    exact isSignedIrreducibleCharacter_argumentPow_pf59 hTψsigned' he
  let Xpow : Section1.ClassFunction G := fun g => T1 X (g ^ e)
  let ψpow : Section1.ClassFunction G := fun g => T1 ψ (g ^ e)
  have hμXpow : Section1.IsIrreducibleCharacterOnGroup (fun g : G => μX (g ^ e)) :=
    isIrreducibleCharacterOnGroup_argumentPow_pf59 hμX he
  have hμψpow : Section1.IsIrreducibleCharacterOnGroup (fun g : G => μψ (g ^ e)) :=
    isIrreducibleCharacterOnGroup_argumentPow_pf59 hμψ he
  have hXpowEq : Xpow = εX • (fun g : G => μX (g ^ e)) := by
    ext g
    simp [Xpow, hTXeq]
  have hψpowEq : ψpow = εX • (fun g : G => μψ (g ^ e)) := by
    ext g
    simp [ψpow, hTψeq, hsameSignψ]
  have hT1Xu_signed : Section3.IsSignedIrreducibleCharacter (T1 Xu) :=
    ⟨εX, hεX, μXu, hμXu, hTXueq⟩
  have hscalar_zero_or_one_of_same_sign :
      ∀ {α β μ ν : Section1.ClassFunction G},
        α = εX • μ →
        β = εX • ν →
        Section1.IsIrreducibleCharacterOnGroup μ →
        Section1.IsIrreducibleCharacterOnGroup ν →
        Section1.scalarProduct G α β = 0 ∨
          Section1.scalarProduct G α β = 1 := by
    intro α β μ ν hα hβ hμ hν
    by_cases hsp : Section1.scalarProduct G α β = 0
    · exact Or.inl hsp
    · have hαsigned : Section3.IsSignedIrreducibleCharacter α := ⟨εX, hεX, μ, hμ, hα⟩
      have hβsigned : Section3.IsSignedIrreducibleCharacter β := ⟨εX, hεX, ν, hν, hβ⟩
      rcases signedIrreducible_eq_or_eq_neg_of_scalarProduct_ne_zero_pf59
          hαsigned hβsigned hsp with hEq | hEq
      · right
        simpa [hEq] using scalarProduct_self_of_signedIrreducible_pf54 hαsigned
      · exfalso
        exact (same_sign_smul_ne_neg_same_sign_smul_pf59 hεX hμ hν)
          (by simpa [hα, hβ] using hEq)
  have hχpow : Section3.classFunctionArgumentPow (T1 χ) (T1 χu) e := by
    have hcardGne : Nat.card G ≠ 0 := (Nat.card_pos (α := G)).ne'
    obtain ⟨τ, hτroot⟩ :=
      complex_galois_aut_pow_on_roots_pf59 (n := Nat.card G) (e := e) hcardGne he
    have hτχ : ∀ l : L, τ (χ l) = χ (l ^ e) :=
      virtualCharacter_apply_galois_eq_argumentPow_aux_pf59
        (N := Nat.card G) (e := e) (τ := τ) hτroot hχvirtSource
        (Subgroup.card_subgroup_dvd_card L)
    have hτχu : (fun l : L => τ (χ l)) = χu := by
      ext l
      simpa [hχArg l] using hτχ l
    have hτTχ : ∀ g : G, τ (T1 χ g) = T1 χ (g ^ e) :=
      virtualCharacter_apply_galois_eq_argumentPow_aux_pf59
        (N := Nat.card G) (e := e) (τ := τ) hτroot hTχvirt (dvd_refl _)
    have hτTχu : (fun g : G => τ (T1 χ g)) = T1 χu := by
      ext g
      calc
        τ (T1 χ g) = τ (Section2.dadeTransform H hAL χ g) := by rw [hTχ]
        _ = Section2.dadeTransform H hAL (fun l : L => τ (χ l)) g := by
            simpa using congrArg (fun f : Section1.ClassFunction G => f g)
              (galois_dadeTransform_pf59 (H := H) (hAL := hAL) τ χ)
        _ = Section2.dadeTransform H hAL χu g := by rw [hτχu]
        _ = T1 χu g := by rw [hTχu]
    intro g
    calc
      T1 χu g = τ (T1 χ g) := by
        simpa using (congrArg (fun f : Section1.ClassFunction G => f g) hτTχu).symm
      _ = T1 χ (g ^ e) := hτTχ g
  have hEqχpow :
      ((nψ : ℂ) • Xpow) - ((nX : ℂ) • ψpow) =
        ((nψ : ℂ) • T1 Xu) - ((nX : ℂ) • T1 ψu) := by
    ext g
    simpa [χ, χu, Xpow, ψpow, map_sub, map_smul] using (hχpow g).symm
  have hsp_ψu_Xu : Section1.scalarProduct G (T1 ψu) (T1 Xu) = 0 := by
    calc
      Section1.scalarProduct G (T1 ψu) (T1 Xu)
          = Section1.scalarProduct L ψu Xu := hIso ψu Xu hψuspan hXuspan
      _ = 0 := Section1.scalarProduct_irreducibleCharacter_eq_zero_of_ne
            (hIrrS ψu hψuS) (hIrrS Xu hXuS) hψu_ne_Xu
  have hspEq :
      (nψ : ℂ) * Section1.scalarProduct G Xpow (T1 Xu) -
          (nX : ℂ) * Section1.scalarProduct G ψpow (T1 Xu) = nψ := by
    have hraw := congrArg
      (fun ζ : Section1.ClassFunction G => Section1.scalarProduct G ζ (T1 Xu))
      hEqχpow
    simpa [scalarProduct_sub_left_pf53, Section1.scalarProduct_smul_left,
      scalarProduct_self_of_signedIrreducible_pf54 hT1Xu_signed, hsp_ψu_Xu] using hraw
  have hspXpowXu_cases :
      Section1.scalarProduct G Xpow (T1 Xu) = 0 ∨
        Section1.scalarProduct G Xpow (T1 Xu) = 1 := by
    exact hscalar_zero_or_one_of_same_sign hXpowEq hTXueq hμXpow hμXu
  have hspψpowXu_cases :
      Section1.scalarProduct G ψpow (T1 Xu) = 0 ∨
        Section1.scalarProduct G ψpow (T1 Xu) = 1 := by
    exact hscalar_zero_or_one_of_same_sign hψpowEq hTXueq hμψpow hμXu
  have hspXpowXu : Section1.scalarProduct G Xpow (T1 Xu) = 1 := by
    rcases hspXpowXu_cases with hX0 | hX1
    · rcases hspψpowXu_cases with hψ0 | hψ1
      · have hcontra : (0 : ℂ) = (nψ : ℂ) := by
          simpa [hX0, hψ0] using hspEq
        have hcontraNat : nψ = 0 := by
          exact_mod_cast hcontra.symm
        exfalso
        exact (Nat.ne_of_gt hnψpos) hcontraNat
      · have hcontra : (-(nX : ℂ)) = (nψ : ℂ) := by
          simpa [hX0, hψ1] using hspEq
        have hcontraRe : -(nX : ℝ) = nψ := by
          simpa using congrArg Complex.re hcontra
        have hnXR : (0 : ℝ) < nX := by exact_mod_cast hnXpos
        have hnψR : (0 : ℝ) < nψ := by exact_mod_cast hnψpos
        exfalso
        nlinarith
    · rcases hspψpowXu_cases with hψ0 | hψ1
      · exact hX1
      · have hcontra : ((nψ : ℂ) - (nX : ℂ)) = (nψ : ℂ) := by
          simpa [hX1, hψ1] using hspEq
        have hcontraRe : (nψ : ℝ) - nX = nψ := by
          simpa using congrArg Complex.re hcontra
        have hnXR : (0 : ℝ) < nX := by exact_mod_cast hnXpos
        exfalso
        nlinarith
  have hXu_eq_pow : T1 Xu = Xpow :=
    signed_irreducible_eq_of_scalarProduct_eq_one_pf59 hTXpowSigned hT1Xu_signed hspXpowXu
  intro g
  simpa [Xpow] using congrArg (fun η : Section1.ClassFunction G => η g) hXu_eq_pow


end CFSG.Section5
