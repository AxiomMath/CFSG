module

public import CFSG.HardMathSupport.Timmesfeld.LangTorus.InnerQuasisimpleSplit
import CFSG.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.HardMathSupport.Timmesfeld.CrossChar
open scoped commutatorElement Polynomial

set_option linter.unusedSectionVars false


section FixedField

variable {L : Type} [Field L] [IsAlgClosed L]

theorem ncard_pow_eq_self (r e : ℕ) [Fact r.Prime] [CharP L r] (he : 0 < e) :
    {c : L | c ^ (r ^ e) = c}.Finite ∧ {c : L | c ^ (r ^ e) = c}.ncard = r ^ e := by
  have hQ : 1 < r ^ e := Nat.one_lt_pow he.ne' (Fact.out : r.Prime).one_lt
  have hsep : (Polynomial.X ^ (r ^ e) - Polynomial.X : L[X]).Separable :=
    galois_poly_separable r (r ^ e) (dvd_pow_self r he.ne')
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := L) hsep (IsAlgClosed.splits_domain _)
  have hdeg : (Polynomial.X ^ (r ^ e) - Polynomial.X : L[X]).natDegree = r ^ e := Polynomial.natDegree_X_pow_sub_X hQ
  have hne : (Polynomial.X ^ (r ^ e) - Polynomial.X : L[X]) ≠ 0 := fun h0 => by
    have := hdeg
    rw [h0, Polynomial.natDegree_zero] at this
    omega
  have hset : (Polynomial.X ^ (r ^ e) - Polynomial.X : L[X]).rootSet L = {c : L | c ^ (r ^ e) = c} := by
    ext c
    simp only [Polynomial.mem_rootSet, ne_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      simpa [sub_eq_zero] using h
    · intro h
      exact ⟨hne, by simpa [sub_eq_zero] using h⟩
  rw [← hset]
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcard, hdeg]


theorem exists_unit_sq_ne_one {r e : ℕ} [Fact r.Prime] [CharP L r] (σ : L ≃+* L)
    (hσ : ∀ c, σ c = c ^ (r ^ e)) (he : 0 < e) (hQ : 4 ≤ r ^ e) :
    ∃ t : (fixSubfield σ)ˣ, t ^ 2 ≠ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hfin, hcard⟩ := ncard_pow_eq_self (L := L) r e he
  have hsub : {c : L | c ^ (r ^ e) = c} ⊆ (({0, 1, -1} : Finset L) : Set L) := by
    intro c hc
    by_cases h0 : c = 0
    · simp [h0]
    · have hmem : c ∈ fixSubfield σ := by
        rw [mem_fixSubfield, hσ]
        exact hc
      have h1 := hcon (Units.mk0 ⟨c, hmem⟩ (fun h => h0 (congrArg Subtype.val h)))
      have h2 : c ^ 2 = 1 := by
        have := congrArg (fun x : (fixSubfield σ)ˣ => ((x : fixSubfield σ) : L)) h1
        simpa using this
      have h3 : (c - 1) * (c + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h3 with h | h
      · simp [sub_eq_zero.1 h]
      · simp [eq_neg_of_add_eq_zero_left h]
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [hcard, Set.ncard_coe_finset] at this
  have h3 : ({0, 1, -1} : Finset L).card ≤ 3 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_insert_le (1 : L) {-1}
    simp only [Finset.card_singleton] at this
    omega
  omega

end FixedField

section Quasi

variable {τ : Tag} {L : Type} [Field L] {M : Type*} [CommGroup M]
  {χ : Multiplicative (Fin τ.rank → ℤ) →* M} (i : KernelComponent χ)

theorem CQ_eq_map (σ : L ≃+* L) :
    CQ σ i = (componentRootSpan (fixSubfield σ) χ i).map
      (baseChangeGL (fixSubfield σ).subtype) := by
  apply le_antisymm
  · unfold CQ
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨γ, hγ, c, hc, rfl⟩
    have hcK : c ∈ fixSubfield σ := hc
    refine ⟨pinnedX τ (fixSubfield σ) γ ⟨c, hcK⟩, ?_, ?_⟩
    · rw [unionRoots_singleton] at hγ
      exact pinnedX_mem_rootSpan hγ _
    · exact baseChangeGL_pinnedX (fixSubfield σ).subtype γ ⟨c, hcK⟩
  · rw [Subgroup.map_le_iff_le_comap]
    refine iSup₂_le fun γ hγ => ?_
    rw [rootSubgroup, Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    show baseChangeGL (fixSubfield σ).subtype (pinnedX τ (fixSubfield σ) γ c) ∈ CQ σ i
    rw [baseChangeGL_pinnedX]
    exact pinnedX_mem_CQ (by rw [unionRoots_singleton]; exact hγ) c.2

end Quasi

section Image

end Image

end CFSG.HardMathSupport.Timmesfeld.LangTorus

end

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.LieType.Chevalley
open scoped Matrix
set_option linter.unusedSectionVars false
variable {L : Type} [Field L] [IsAlgClosed L]

public theorem outer_fixSubfield_card {r n : ℕ} [Fact r.Prime] [CharP L r] (hn : 0 < n)
    (σ : L ≃+* L) (hσ : ∀ c, σ c = c ^ (r ^ n)) :
    Finite (fixSubfield σ) ∧ Nat.card (fixSubfield σ) = r ^ n := by
  obtain ⟨hfinset, hcardset⟩ := ncard_pow_eq_self (L := L) r n hn
  have hset : (fixSubfield σ : Set L) = {c : L | c ^ (r ^ n) = c} := by
    ext c
    show c ∈ fixSubfield σ ↔ _
    rw [mem_fixSubfield, hσ]
    rfl
  refine ⟨?_, ?_⟩
  · have h1 : (fixSubfield σ : Set L).Finite := by
      rw [hset]
      exact hfinset
    exact h1.to_subtype
  · have h1 : Nat.card (fixSubfield σ) = (fixSubfield σ : Set L).ncard :=
      Nat.card_coe_set_eq (fixSubfield σ : Set L)
    rw [h1, hset, hcardset]

end CFSG.HardMathSupport.Timmesfeld.LangTorus
