module

public import CFSG.SignalizerFunctorTheorem.Glauberman.Steps678.PrimeCore
public import CFSG.LocalAnalysis.SignalizerFunctor.NormalizedSylowContainment
public import CFSG.LocalAnalysis.SignalizerFunctor.PrimeCoreConjugation
public import CFSG.LocalAnalysis.SignalizerFunctor.SignalizerFactorization
public import CFSG.LocalAnalysis.SignalizerFunctor.WeakClosureConjugation
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.SignalizerFunctorTheorem.Glauberman.Basic_2

public section

open CFSG.Open CFSG.SignalizerFunctor.Helpers

namespace CFSG.SignalizerFunctorTheorem.Glauberman.Steps678

variable {G : Type*} [Group G] [Finite G] {p : ℕ} {A : Subgroup G} {θ : Subgroup G → Subgroup G}

omit [Finite G] in
theorem isPGroup_actor (h : Setting p A θ) : IsPGroup p A :=
  RankThreeCoreUniqueness.Helpers.elementary_isPGroup p A h.elementary

omit [Finite G] in
theorem large_sq (h : Setting p A θ) : p ^ 2 ≤ Nat.card A :=
  (Nat.pow_le_pow_right h.prime.pos (by norm_num : 2 ≤ 3)).trans h.large

theorem prime_of_two_or_three {q : ℕ} (hq : q = 2 ∨ q = 3) : q.Prime := by
  rcases hq with rfl | rfl
  exacts [Nat.prime_two, Nat.prime_three]

omit [Finite G] in
theorem mem_spectrum (h : Setting p A θ) {q : ℕ} (hq : q = 2 ∨ q = 3) :
    q ∈ signalizerSpectrum p 1 A θ := by
  rw [h.spectrum]
  rcases hq with rfl | rfl <;> simp

theorem support_two_three (h : Setting p A θ) {X : Subgroup G}
    (hX : signalizerCompatible p 1 A θ X) {q r : ℕ} (hqr : (q = 2 ∧ r = 3) ∨ (q = 3 ∧ r = 2)) :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.card X → ℓ = q ∨ ℓ = r := by
  intro ℓ hℓ hd
  rcases Setting.prime_support h hX hℓ hd with rfl | rfl <;> rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp

omit [Finite G] in
theorem compat_of_le {X Y : Subgroup G} (hX : solvableSignalizerCompatible p 1 A θ X)
    (hYX : Y ≤ X) (hY : A ≤ Subgroup.normalizer (Y : Set G)) :
    solvableSignalizerCompatible p 1 A θ Y :=
  solvable_signalizer_compatible_of_le p 1 A θ X Y hX hYX hY

omit [Finite G] in
theorem compat_value (h : Setting p A θ) {S : Subgroup G} (hS : S ∈ signalizerFunctorEk p 1 A) :
    solvableSignalizerCompatible p 1 A θ (θ S) :=
  solvable_signalizer_value_compatible p 1 A θ h.conditions S hS

omit [Finite G] in
theorem isSolvable_of_compat {X : Subgroup G} (hX : solvableSignalizerCompatible p 1 A θ X) :
    Group.IsSolvable X :=
  hX.2

omit [Finite G] in
theorem actor_le_normalizer_commonFixed :
    A ≤ Subgroup.normalizer (signalizerCommonFixed p 1 A θ : Set G) :=
  (Subgroup.le_centralizer_iff.mpr commonFixed_le_centralizer).trans
    (Subgroup.centralizer_le_normalizer _)

theorem compat_commonFixed (h : Setting p A θ) :
    solvableSignalizerCompatible p 1 A θ (signalizerCommonFixed p 1 A θ) := by
  obtain ⟨S, hS⟩ := signalizerFunctorEk_nonempty p 1 h.prime A h.elementary (Setting.large_one h)
  have : Group.IsSolvable (θ S) := h.conditions.solvable S hS
  refine ⟨⟨actor_le_normalizer_commonFixed, fun T hT => inf_le_left.trans
    (commonFixed_le_value hT)⟩, ?_⟩
  exact Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective (commonFixed_le_value hS))

omit [Finite G] in
theorem compat_conj {X : Subgroup G} (hX : solvableSignalizerCompatible p 1 A θ X) {c : G}
    (hc : c ∈ signalizerCommonFixed p 1 A θ) :
    solvableSignalizerCompatible p 1 A θ (conjugateSubgroup c X) :=
  solvable_signalizer_compatible_conjugate p 1 A X θ hX ⟨c, hc⟩

omit [Finite G] in
theorem commonFixed_le_normalizer_value {S : Subgroup G} (hS : S ∈ signalizerFunctorEk p 1 A) :
    signalizerCommonFixed p 1 A θ ≤ Subgroup.normalizer (θ S : Set G) :=
  (commonFixed_le_value hS).trans Subgroup.le_normalizer

theorem exists_maximal_ge {X : Subgroup G} (hX : solvableSignalizerCompatible p 1 A θ X) :
    ∃ M, Maximal (solvableSignalizerCompatible p 1 A θ) M ∧ X ≤ M := by
  obtain ⟨M, hXM, hM⟩ := Finite.exists_le_maximal (p := solvableSignalizerCompatible p 1 A θ)
    (a := X) hX
  exact ⟨M, hM, hXM⟩

theorem exists_maximal_prime (h : Setting p A θ) {q : ℕ} (hq : q = 2 ∨ q = 3) :
    ∃ S, Maximal (signalizerPrimeCompatible p 1 q A θ) S ∧ S ≠ ⊥ := by
  have hq' : q.Prime := prime_of_two_or_three hq
  obtain ⟨-, S₀, hS₀, hdvd⟩ := mem_spectrum h hq
  obtain ⟨sylow, hnorm, hne⟩ := normalized_subgroup_invariant_sylow_nontrivial p q h.prime hq' A
    (θ S₀) (isPGroup_actor h) (h.conditions.normalized S₀ hS₀) (h.conditions.coprime S₀ hS₀) hdvd
  have hWq : IsPGroup q ((sylow : Subgroup (θ S₀)).map (θ S₀).subtype) :=
    sylow.isPGroup.map _
  have hWcomp : signalizerCompatible p 1 A θ ((sylow : Subgroup (θ S₀)).map (θ S₀).subtype) :=
    signalizer_compatible_of_le p 1 A θ (compat_value h hS₀).1 (Subgroup.map_subtype_le _) hnorm
  obtain ⟨S, hWS, hS⟩ := Finite.exists_le_maximal
    (p := signalizerPrimeCompatible p 1 q A θ)
    (a := (sylow : Subgroup (θ S₀)).map (θ S₀).subtype) ⟨hWcomp, hWq⟩
  exact ⟨S, hS, fun hbot => hne (le_bot_iff.mp (hbot ▸ hWS))⟩

theorem compat_of_pGroup {q : ℕ} (hq : q.Prime) {X : Subgroup G} (hqX : IsPGroup q X)
    (hX : signalizerCompatible p 1 A θ X) : solvableSignalizerCompatible p 1 A θ X := by
  have : Fact q.Prime := ⟨hq⟩
  have := hqX.isNilpotent
  exact ⟨hX, inferInstance⟩

theorem isSylowOf_of_maximal (h : Setting p A θ) {q : ℕ} (hq : q = 2 ∨ q = 3)
    {S X : Subgroup G} (hS : Maximal (signalizerPrimeCompatible p 1 q A θ) S)
    (hX : signalizerCompatible p 1 A θ X) (hCA : signalizerCommonFixed p 1 A θ ≤ X) :
    IsSylowOf q (S ⊓ X) X := by
  have hq' : q.Prime := prime_of_two_or_three hq
  obtain ⟨c, sylow, hsyl, -⟩ := signalizer_prime_local_sylow p 1 q h.prime hq' (Setting.p_ne h hq) A
    h.elementary h.large θ h.conditions.coprime h.conditions.normalized h.conditions.balanced S X
    hS hX
  have hcX : c.val ∈ X := hCA c.property
  have hconjX : conjugateSubgroup c.val X = X :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hcX)
  have hS' : IsSylowOf q (conjugateSubgroup c.val (S ⊓ X)) X := by
    have hEq : conjugateSubgroup c.val (S ⊓ X) = conjugateSubgroup c.val S ⊓ X := by
      change (S ⊓ X).map (MulAut.conj c.val).toMonoidHom = _
      rw [Subgroup.map_inf _ _ _ (MulAut.conj c.val).injective]
      change _ ⊓ conjugateSubgroup c.val X = _
      rw [hconjX]
    rw [hEq]
    exact ⟨sylow, hsyl⟩
  have hback := sylowOf_conj hq' hS' (X.inv_mem hcX)
  rw [conjugate_subgroup_inv_cancel] at hback
  exact hback

omit [Finite G] in
theorem actor_le_normalizer_of_le_commonFixed {P : Subgroup G}
    (hP : P ≤ signalizerCommonFixed p 1 A θ) : A ≤ Subgroup.normalizer (P : Set G) :=
  (Subgroup.le_centralizer_iff.mpr (hP.trans commonFixed_le_centralizer)).trans
    (Subgroup.centralizer_le_normalizer _)

theorem compat_of_le_commonFixed {q : ℕ} (hq : q.Prime) {P : Subgroup G} (hP : IsPGroup q P)
    (hPCA : P ≤ signalizerCommonFixed p 1 A θ) : solvableSignalizerCompatible p 1 A θ P :=
  compat_of_pGroup hq hP ⟨actor_le_normalizer_of_le_commonFixed hPCA, fun _ hS =>
    inf_le_left.trans (hPCA.trans (commonFixed_le_value hS))⟩

@[expose] def thetaCentralizer (p : ℕ) (A : Subgroup G) (θ : Subgroup G → Subgroup G)
    (P : Subgroup G) : Subgroup G :=
  signalizerNormalizerCompletion p 1 A θ P ⊓ Subgroup.centralizer (P : Set G)

omit [Finite G] in
theorem thetaCentralizer_le_centralizer (P : Subgroup G) :
    thetaCentralizer p A θ P ≤ Subgroup.centralizer (P : Set G) :=
  inf_le_right

omit [Finite G] in
theorem thetaCentralizer_le_normalizerCompletion (P : Subgroup G) :
    thetaCentralizer p A θ P ≤ signalizerNormalizerCompletion p 1 A θ P :=
  inf_le_left

theorem compat_thetaCentralizer (h : Setting p A θ) {P : Subgroup G} (hP0 : P ≠ ⊥)
    (hP : solvableSignalizerCompatible p 1 A θ P) :
    solvableSignalizerCompatible p 1 A θ (thetaCentralizer p A θ P) := by
  obtain ⟨hNC, -, -, -⟩ := Setting.normalizerCompletion_spec h hP0 hP
  exact compat_of_le hNC inf_le_left
    (normalizer_inf_of_le A _ _ hNC.1.1 (le_normalizer_centralizer_of hP.1.1))

theorem le_thetaCentralizer (h : Setting p A θ) {P Y : Subgroup G} (hP0 : P ≠ ⊥)
    (hP : solvableSignalizerCompatible p 1 A θ P) (hY : signalizerCompatible p 1 A θ Y)
    (hYC : Y ≤ Subgroup.centralizer (P : Set G)) : Y ≤ thetaCentralizer p A θ P := by
  obtain ⟨-, -, -, hmax⟩ := Setting.normalizerCompletion_spec h hP0 hP
  exact le_inf (hmax Y hY (hYC.trans (Subgroup.centralizer_le_normalizer _))) hYC

theorem thetaCentralizer_mono (h : Setting p A θ) {S F : Subgroup G} (hS0 : S ≠ ⊥)
    (hS : solvableSignalizerCompatible p 1 A θ S) (hF0 : F ≠ ⊥)
    (hF : solvableSignalizerCompatible p 1 A θ F) (hSF : S ≤ F) :
    thetaCentralizer p A θ F ≤ thetaCentralizer p A θ S :=
  le_thetaCentralizer h hS0 hS (compat_thetaCentralizer h hF0 hF).1
    (inf_le_right.trans (Subgroup.centralizer_le hSF))

end CFSG.SignalizerFunctorTheorem.Glauberman.Steps678
