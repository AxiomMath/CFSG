module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_7_Core
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Character.CharacterValues
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index

namespace CFSG
end CFSG
open CFSG

/-!
# Peterfalvi, Section 2: basic notation

This file records the common formal vocabulary for Peterfalvi, Section 2,
`The Dade Isometry`.  The definitions are intentionally book-facing: PF
works only with a finite group `G`, a subset `A ⊆ G#`, a subgroup
`L ≤ N_G(A)`, and the auxiliary centralizer factors `H(a)`.

No result from BG is imported here.
-/

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section2

universe u

@[expose] public def conjBy {G : Type u} [Group G] (x g : G) : G :=
  x * g * x⁻¹

@[expose] public def conjugateIn {G : Type u} [Group G] (a b : G) : Prop :=
  ∃ x : G, conjBy x a = b

@[expose] public def conjugateInSubgroup {G : Type u} [Group G]
    (L : Subgroup G) (a b : G) : Prop :=
  ∃ x : L, conjBy (x : G) a = b

@[expose] public def conjugateSet {G : Type u} [Group G] (S : Set G) : Set G :=
  {g | ∃ s ∈ S, conjugateIn s g}

@[expose] public def rightTranslateSet {G : Type u} [Mul G] (S : Set G) (x : G) : Set G :=
  {g | ∃ s ∈ S, g = s * x}

@[expose] public def conjugateImage {G : Type u} [Group G] (S : Set G) (x : G) : Set G :=
  {g | ∃ s ∈ S, g = conjBy x s}

@[expose] public def conjugateSubgroup {G : Type u} [Group G]
    (x : G) (K : Subgroup G) : Subgroup G where
  carrier := {g | ∃ k ∈ K, g = conjBy x k}
  one_mem' := by
    refine ⟨1, K.one_mem, ?_⟩
    simp [conjBy]
  mul_mem' := by
    intro a b ha hb
    rcases ha with ⟨ka, hka, rfl⟩
    rcases hb with ⟨kb, hkb, rfl⟩
    refine ⟨ka * kb, K.mul_mem hka hkb, ?_⟩
    simp [conjBy, mul_assoc]
  inv_mem' := by
    intro a ha
    rcases ha with ⟨ka, hka, rfl⟩
    refine ⟨ka⁻¹, K.inv_mem hka, ?_⟩
    simp [conjBy, mul_assoc]

@[expose] public def normalizesSet {G : Type u} [Group G] (S : Set G) (x : G) : Prop :=
  ∀ g : G, conjBy x g ∈ S ↔ g ∈ S

public theorem normalizesSet_one {G : Type u} [Group G] (S : Set G) :
    normalizesSet S 1 := by
  intro g
  simp [conjBy]

public theorem normalizesSet_mul {G : Type u} [Group G] {S : Set G} {x y : G}
    (hx : normalizesSet S x) (hy : normalizesSet S y) :
    normalizesSet S (x * y) := by
  intro g
  calc
    conjBy (x * y) g ∈ S
        ↔ conjBy x (conjBy y g) ∈ S := by
            simp [conjBy, mul_assoc]
    _ ↔ conjBy y g ∈ S := hx (conjBy y g)
    _ ↔ g ∈ S := hy g

public theorem normalizesSet_inv {G : Type u} [Group G] {S : Set G} {x : G}
    (hx : normalizesSet S x) :
    normalizesSet S x⁻¹ := by
  intro g
  have h := hx (conjBy x⁻¹ g)
  have hconj : conjBy x (conjBy x⁻¹ g) = g := by
    simp [conjBy, mul_assoc]
  simpa [hconj] using h.symm

@[expose] public def setNormalizer {G : Type u} [Group G] (S : Set G) : Subgroup G where
  carrier := {x | normalizesSet S x}
  one_mem' := normalizesSet_one S
  mul_mem' := by
    intro x y hx hy
    exact normalizesSet_mul hx hy
  inv_mem' := by
    intro x hx
    exact normalizesSet_inv hx

@[expose] public def elementCentralizer {G : Type u} [Group G] (a : G) : Subgroup G :=
  Subgroup.centralizer ({a} : Set G)

@[expose] public def centralizerIn {G : Type u} [Group G] (L : Subgroup G) (a : G) :
    Subgroup G :=
  L ⊓ elementCentralizer a

@[expose] public def setProduct {G : Type u} [Mul G] (S T : Set G) : Set G :=
  {g | ∃ s ∈ S, ∃ t ∈ T, g = s * t}

@[expose] public def cosetProduct {G : Type u} [Group G] (a : G) (H : Subgroup G) : Set G :=
  setProduct ({a} : Set G) H

@[expose] public def IsTISubset {G : Type u} [Group G] (A : Set G) : Prop :=
  ∀ g : G, (A ∩ conjugateImage A g).Nonempty → normalizesSet A g

@[expose] public def IsTISubsetWithNormalizer {G : Type u} [Group G]
    (A : Set G) (L : Subgroup G) : Prop :=
  A.Nonempty ∧ (∀ a ∈ A, a ≠ 1) ∧ IsTISubset A ∧ setNormalizer A = L

/-- `C = H × K` as an internal direct product inside the ambient group. -/
public structure IsInternalDirectProduct {G : Type u} [Group G]
    (C H K : Subgroup G) : Prop where
  left_le : H ≤ C
  right_le : K ≤ C
  commute : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h
  inf_eq_bot : H ⊓ K = ⊥
  mul_surjective : ∀ c ∈ C, ∃ h ∈ H, ∃ k ∈ K, c = h * k

/-- `C = H ⋊ K` as an internal semidirect product. -/
public structure IsInternalSemidirectProduct {G : Type u} [Group G]
    (C H K : Subgroup G) : Prop where
  left_le : H ≤ C
  right_le : K ≤ C
  right_normalizes_left : ∀ k ∈ K, ∀ h ∈ H, conjBy k h ∈ H
  inf_eq_bot : H ⊓ K = ⊥
  mul_surjective : ∀ c ∈ C, ∃ h ∈ H, ∃ k ∈ K, c = h * k

/-- The factors in an internal semidirect product are complementary subgroups
inside the product subgroup. -/
public theorem internalSemidirectProduct_isComplement
    {G : Type u} [Group G] {C H K : Subgroup G}
    (h : IsInternalSemidirectProduct C H K) :
    (H.subgroupOf C).IsComplement' (K.subgroupOf C) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    intro x hxH hxK
    apply Subtype.ext
    have hxInf : (x : G) ∈ H ⊓ K := Subgroup.mem_inf.mpr ⟨hxH, hxK⟩
    have hxBot : (x : G) ∈ (⊥ : Subgroup G) := by
      simpa [h.inf_eq_bot] using hxInf
    simpa using hxBot
  · rw [Set.eq_univ_iff_forall]
    intro x
    rcases h.mul_surjective (x : G) x.2 with ⟨h0, hh0, k0, hk0, hx⟩
    refine ⟨(⟨h0, h.left_le hh0⟩ : C), hh0,
      (⟨k0, h.right_le hk0⟩ : C), hk0, ?_⟩
    apply Subtype.ext
    simpa using hx.symm

/-- In an internal semidirect product `C = H ⋊ K`, the relative index of
`H` in `C` is the order of the complement `K`. -/
public theorem internalSemidirectProduct_left_relIndex_eq_card_right
    {G : Type u} [Group G] {C H K : Subgroup G}
    (h : IsInternalSemidirectProduct C H K) :
    H.relIndex C = Nat.card K := by
  have hcomp := internalSemidirectProduct_isComplement
    (C := C) (H := H) (K := K) h
  calc
    H.relIndex C = Nat.card (K.subgroupOf C) := by
      simpa [Subgroup.relIndex] using hcomp.symm.index_eq_card
    _ = Nat.card K := by
      simpa using
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe
          (H := K) (K := C) h.right_le).toEquiv

/-- Peterfalvi Hypothesis (2.2). -/
public structure Hypothesis2 {G : Type u} [Group G] [Finite G]
    (A : Set G) (L : Subgroup G) (H : G → Subgroup G) : Prop where
  subset_punctured : ∀ a ∈ A, a ≠ 1
  subset_L : ∀ a ∈ A, a ∈ L
  L_le_normalizer : L ≤ setNormalizer A
  G_conjugate_imp_L_conjugate :
    ∀ {a b : G}, a ∈ A → b ∈ A → conjugateIn a b → conjugateInSubgroup L a b
  centralizer_eq_product :
    ∀ {a : G}, a ∈ A →
      IsInternalSemidirectProduct (elementCentralizer a) (H a) (centralizerIn L a)
  coprime_orders :
    ∀ {a b : G}, a ∈ A → b ∈ A →
      Nat.Coprime (Nat.card (H a)) (Nat.card (centralizerIn L b))

@[expose] public def CFOn {G : Type u} [Group G] (L : Subgroup G) (A : Set G)
    (α : Section1.ClassFunction L) : Prop :=
  Section1.IsClassFunction α ∧ ∀ l : L, (l : G) ∉ A → α l = 0

@[expose] public def virtualCharacterOn {G : Type u} [Group G] [Finite G]
    (L : Subgroup G) [Finite L] (A : Set G) (α : Section1.ClassFunction L) : Prop :=
  Theory.Character.IsVirtualCharacter α ∧ ∀ l : L, (l : G) ∉ A → α l = 0

@[expose] public def virtualCharacterOfG {G : Type u} [Group G] [Finite G]
    (χ : Section1.ClassFunction G) : Prop :=
  Theory.Character.IsVirtualCharacter χ

@[expose] public def dadeSupport {G : Type u} [Group G]
    (A : Set G) (H : G → Subgroup G) : Set G :=
  {g | ∃ a ∈ A, ∃ h ∈ H a, conjugateIn g (a * h)}

/--
The class function `α^τ` from (2.5).  The value is selected from the unique
`L`-class supplied by (2.4.b); the corresponding value lemma is recorded in
the section statement file.
-/
@[expose] public noncomputable def dadeTransform {G : Type u} [Group G]
    {A : Set G} {L : Subgroup G} (H : G → Subgroup G)
    (hAL : ∀ a ∈ A, a ∈ L) (α : Section1.ClassFunction L) :
    Section1.ClassFunction G := by
  classical
  intro g
  exact
    if hg : ∃ a ∈ A, ∃ h ∈ H a, conjugateIn g (a * h) then
      let a : G := Classical.choose hg
      let ha : a ∈ A := (Classical.choose_spec hg).1
      α ⟨a, hAL a ha⟩
    else
      0

/-- The Dade transform as a linear map. -/
@[expose] public noncomputable def dadeTransformLinear {G : Type u} [Group G]
    {A : Set G} {L : Subgroup G} (H : G → Subgroup G)
    (hAL : ∀ a ∈ A, a ∈ L) :
    Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G where
  toFun := dadeTransform H hAL
  map_add' := by
    intro α β
    ext g
    by_cases hg : ∃ a ∈ A, ∃ h ∈ H a, conjugateIn g (a * h)
    · simp [dadeTransform, hg]
    · simp [dadeTransform, hg]
  map_smul' := by
    intro c α
    ext g
    by_cases hg : ∃ a ∈ A, ∃ h ∈ H a, conjugateIn g (a * h)
    · simp [dadeTransform, hg]
    · simp [dadeTransform, hg]

public theorem dadeTransformLinear_apply {G : Type u} [Group G]
    {A : Set G} {L : Subgroup G} (H : G → Subgroup G)
    (hAL : ∀ a ∈ A, a ∈ L) (α : Section1.ClassFunction L) :
    dadeTransformLinear H hAL α = dadeTransform H hAL α :=
  rfl

@[expose] public def HInter {G : Type u} [Group G]
    (H : G → Subgroup G) (B : Set G) : Subgroup G :=
  ⨅ b : B, H (b : G)

@[expose] public def normalizerIn {G : Type u} [Group G]
    (L : Subgroup G) (B : Set G) : Subgroup G :=
  L ⊓ setNormalizer B

@[expose] public def MOfSet {G : Type u} [Group G]
    (H : G → Subgroup G) (L : Subgroup G) (B : Set G) : Subgroup G :=
  HInter H B ⊔ normalizerIn L B

public theorem hInter_le_of_mem {G : Type u} [Group G]
    (H : G → Subgroup G) {B : Set G} {a : G} (ha : a ∈ B) :
    HInter H B ≤ H a := by
  intro x hx
  exact (show x ∈ H (⟨a, ha⟩ : B) from (Subgroup.mem_iInf.mp hx) ⟨a, ha⟩)

public theorem hInter_mul_normalizer_mem_MOfSet {G : Type u} [Group G]
    (H : G → Subgroup G) (L : Subgroup G) (B : Set G)
    {h x : G} (hh : h ∈ HInter H B) (hx : x ∈ normalizerIn L B) :
    h * x ∈ MOfSet H L B := by
  exact Subgroup.mul_mem _
    (show h ∈ MOfSet H L B from (show HInter H B ≤ MOfSet H L B from le_sup_left) hh)
    (show x ∈ MOfSet H L B from (show normalizerIn L B ≤ MOfSet H L B from le_sup_right) hx)

/-! ## Peterfalvi (2.1) notation -/


@[expose] public def subgroupCosetByElement {G : Type u} [Group G]
    (H : Subgroup G) (g : G) : Set G :=
  rightTranslateSet (H : Set G) g

@[expose] public def conjugateCosetPiece {G : Type u} [Group G]
    (H : Subgroup G) (g x : G) : Set G :=
  conjugateImage (subgroupCosetByElement (centralizerIn H g) g) x

@[expose] public def finiteDisjointUnionOfConjugatePieces {G : Type u} [Group G]
    (S : Set G) (H : Subgroup G) (g : G) (n : ℕ) : Prop :=
  ∃ reps : Finset G,
    reps.card = n ∧
      (∀ x ∈ reps, x ∈ H) ∧
      (∀ x ∈ reps, ∀ y ∈ reps, x ≠ y →
        Disjoint (conjugateCosetPiece H g x) (conjugateCosetPiece H g y)) ∧
      S = {z | ∃ x ∈ reps, z ∈ conjugateCosetPiece H g x}

/--
Specification of the function `α_B` in Peterfalvi (2.9).  It records the
defining equation on the product decomposition `M(B)=H(B)N_L(B)`.
-/
@[expose] public def alphaBSpec {G : Type u} [Group G]
    {L : Subgroup G} (H : G → Subgroup G)
    (α : Section1.ClassFunction L) (B : Set G)
    (αB : Section1.ClassFunction (MOfSet H L B)) : Prop :=
  ∀ ⦃h x : G⦄, (hh : h ∈ HInter H B) → (hx : x ∈ normalizerIn L B) →
    αB ⟨h * x, hInter_mul_normalizer_mem_MOfSet H L B hh hx⟩ =
      α ⟨x, (show x ∈ L from (Subgroup.mem_inf.mp hx).1)⟩

@[expose] public def setConjugateBy {G : Type u} [Group G] (x : G) (B : Set G) : Set G :=
  {g | ∃ b ∈ B, g = conjBy x b}

@[expose] public def LConjugateSubsets {G : Type u} [Group G]
    (L : Subgroup G) (B C : Set G) : Prop :=
  ∃ x : L, C = setConjugateBy (x : G) B

@[expose] public def IsRepresentativeSystemForNonemptySubsets {G : Type u} [Group G]
    (A : Set G) (L : Subgroup G) (reps : Finset (Set G)) : Prop :=
  (∀ B ∈ reps, B.Nonempty ∧ B ⊆ A) ∧
    ∀ C : Set G, C.Nonempty → C ⊆ A →
      ∃ B ∈ reps, LConjugateSubsets L B C ∧
        ∀ D ∈ reps, LConjugateSubsets L D C → D = B

@[expose] public def transporterSet {G : Type u} [Group G]
    (g : G) (X : Set G) : Set G :=
  {x | conjBy x⁻¹ g ∈ X}

end CFSG.Section2

end

namespace CFSG.Section10
universe u

/-- If `L = K ⋊ W` and no nonidentity element of the complement fixes a class
function of `K`, then its inertia subgroup is exactly `K`. -/
public theorem inertiaSubgroup_eq_of_semidirect_no_nontrivial_complement_fixed
    {L : Type u} [Group L] [Finite L]
    (K W : Subgroup L) [K.Normal]
    (hsemi : Section2.IsInternalSemidirectProduct (⊤ : Subgroup L) K W)
    {X : Section1.ClassFunction K}
    (hXclass : Section1.IsClassFunction X)
    (hnoFix :
      ∀ g : L, g ∈ W → g ≠ 1 →
        Section1.conjugateOnNormal K X g ≠ X) :
    Section1.inertiaSubgroup K X = K := by
  have hKleI : K ≤ Section1.inertiaSubgroup K X := by
    intro x hx
    change Section1.conjugateOnNormal K X x = X
    funext h
    have hclass := hXclass ⟨x, hx⟩ h
    change X ⟨x * (h : L) * x⁻¹, _⟩ = X h at hclass
    exact hclass
  apply le_antisymm
  · intro g hgI
    rcases hsemi.mul_surjective g (by trivial) with ⟨k, hkK, w, hwW, hkw⟩
    have hkI : k ∈ Section1.inertiaSubgroup K X := hKleI hkK
    have hwI : w ∈ Section1.inertiaSubgroup K X := by
      have :
          k⁻¹ * g ∈ Section1.inertiaSubgroup K X :=
        (Section1.inertiaSubgroup K X).mul_mem
          ((Section1.inertiaSubgroup K X).inv_mem hkI) hgI
      simpa [hkw, mul_assoc] using this
    have hw1 : w = 1 := by
      by_contra hwne
      have hfixw : Section1.conjugateOnNormal K X w = X := by
        simpa [Section1.inertiaSubgroup] using hwI
      exact hnoFix w hwW hwne hfixw
    have hgk : g = k := by
      calc
        g = k * w := hkw
        _ = k := by simp [hw1]
    simpa [hgk] using hkK
  · exact hKleI

end CFSG.Section10

namespace CFSG.Section3
universe u

public theorem _root_.CFSG.Section5.isVirtualCharacter_zsmul_pf56
    {G : Type u} [Group G] [Finite G]
    (n : ℤ) {χ : Section1.ClassFunction G}
    (hχ : Theory.Character.IsVirtualCharacter χ) :
    Theory.Character.IsVirtualCharacter (n • χ) := by
  classical
  rcases hχ with ⟨r, m, k, ρ, rfl⟩
  refine ⟨r, fun i => n * m i, k, ρ, ?_⟩
  ext g
  simp [Theory.Character.virtualCharacterOfRepresentations, Finset.mul_sum, mul_assoc]

end CFSG.Section3

namespace CFSG.BenderSuzuki.PFAppendixIV
universe u
open CFSG
open scoped IsMulCommutative
open Section1

public theorem step7_value_isIntegral_of_irreducible
    {G : Type u} [Group G] [Finite G]
    {psi : ClassFunction G}
    (hpsi : IsIrreducibleCharacterOnGroup psi) (g : G) :
    IsIntegral Int (psi g) := by
  rcases hpsi with ⟨_n, rho, _hrho, hpsiEq⟩
  rw [hpsiEq]
  exact Theory.Character.representation_character_isIntegral (ρ := rho) g

end CFSG.BenderSuzuki.PFAppendixIV

namespace CFSG.Section2
universe u

public theorem internalSemidirectProduct_mul_unique
    {G : Type u} [Group G] {C H K : Subgroup G}
    (h : IsInternalSemidirectProduct C H K)
    {h₁ h₂ k₁ k₂ : G}
    (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H)
    (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K)
    (hmul : h₁ * k₁ = h₂ * k₂) :
    h₁ = h₂ ∧ k₁ = k₂ := by
  have hleft_eq_right : h₂⁻¹ * h₁ = k₂ * k₁⁻¹ := by
    calc
      h₂⁻¹ * h₁ = h₂⁻¹ * (h₁ * k₁) * k₁⁻¹ := by
        simp [mul_assoc]
      _ = h₂⁻¹ * (h₂ * k₂) * k₁⁻¹ := by
        rw [hmul]
      _ = k₂ * k₁⁻¹ := by
        simp
  have hmemH : h₂⁻¹ * h₁ ∈ H :=
    H.mul_mem (H.inv_mem hh₂) hh₁
  have hmemK : h₂⁻¹ * h₁ ∈ K := by
    rw [hleft_eq_right]
    exact K.mul_mem hk₂ (K.inv_mem hk₁)
  have hbot : h₂⁻¹ * h₁ ∈ (⊥ : Subgroup G) := by
    have hinf : h₂⁻¹ * h₁ ∈ H ⊓ K :=
      Subgroup.mem_inf.mpr ⟨hmemH, hmemK⟩
    simpa [h.inf_eq_bot] using hinf
  have hh_eq_one : h₂⁻¹ * h₁ = 1 := by
    simpa using hbot
  have hh : h₁ = h₂ := by
    calc
      h₁ = h₂ * (h₂⁻¹ * h₁) := by
        simp
      _ = h₂ := by
        simp [hh_eq_one]
  have hk : k₁ = k₂ := by
    have hmul' := congrArg (fun z : G => h₂⁻¹ * z) hmul
    simpa [hh, mul_assoc] using hmul'
  exact ⟨hh, hk⟩

end CFSG.Section2

namespace CFSG.Section1
universe u

public theorem isIrreducibleCharacterOnGroup_conjugateCharacter
    {G : Type u} [Group G] [Finite G]
    {χ : ClassFunction G}
    (hχ : IsIrreducibleCharacterOnGroup χ) :
    IsIrreducibleCharacterOnGroup (conjugateCharacter χ) := by
  rcases hχ with ⟨n, ρ, hρirr, hχchar⟩
  refine ⟨Module.finrank ℂ (Module.Dual ℂ (Fin n → ℂ)),
    standardizeRepresentation ρ.dual, ?_, ?_⟩
  · exact standardizeRepresentation_irreducible ρ.dual
      (representation_dual_irreducible_of ρ hρirr)
  · calc
      conjugateCharacter χ = conjugateCharacter ρ.character := by rw [hχchar]
      _ = ρ.dual.character := conjugateCharacter_representationCharacter_eq_dual ρ
      _ = (standardizeRepresentation ρ.dual).character := by
            ext g
            exact (standardizeRepresentation_character ρ.dual g).symm

end CFSG.Section1

namespace CFSG.Section12
universe u

/-- Dade transforms commute with complex conjugation. -/
public theorem conjugateCharacter_dadeTransform
    {G : Type u} [Group G]
    {A : Set G} {L : Subgroup G}
    (R : G → Subgroup G)
    (hAL : ∀ a : G, a ∈ A → a ∈ L)
    (α : Section1.ClassFunction L) :
    Section1.conjugateCharacter (Section2.dadeTransform R hAL α) =
      Section2.dadeTransform R hAL (Section1.conjugateCharacter α) := by
  classical
  ext g
  by_cases hg : ∃ a ∈ A, ∃ h ∈ R a, Section2.conjugateIn g (a * h)
  · simp [Section2.dadeTransform, hg, Section1.conjugateCharacter]
  · simp [Section2.dadeTransform, hg, Section1.conjugateCharacter]

end CFSG.Section12

namespace CFSG.Section2
universe u

public theorem internalSemidirectProduct_left_normal {G : Type u} [Group G]
    {C H K : Subgroup G} (h : IsInternalSemidirectProduct C H K) :
    (H.subgroupOf C).Normal := by
  refine ⟨?_⟩
  intro y hyH x
  rcases h.mul_surjective (x : G) x.2 with ⟨h0, hh0, k0, hk0, hx⟩
  change ((x : G) * (y : G) * (x : G)⁻¹) ∈ H
  rw [hx]
  have hky : conjBy k0 (y : G) ∈ H :=
    h.right_normalizes_left k0 hk0 (y : G) hyH
  have hcalc :
      h0 * k0 * (y : G) * (h0 * k0)⁻¹ =
        h0 * conjBy k0 (y : G) * h0⁻¹ := by
    simp [conjBy, mul_assoc]
  rw [hcalc]
  exact H.mul_mem (H.mul_mem hh0 hky) (H.inv_mem hh0)

end CFSG.Section2

namespace CFSG.Section2
universe u

public theorem conjugateIn_symm {G : Type u} [Group G] {a b : G}
    (h : conjugateIn a b) :
    conjugateIn b a := by
  rcases h with ⟨x, hx⟩
  refine ⟨x⁻¹, ?_⟩
  have hx' := congrArg (fun t : G => x⁻¹ * t * x) hx
  simpa [conjBy, mul_assoc] using hx'.symm

end CFSG.Section2

namespace CFSG.Section2
universe u

public theorem mem_elementCentralizer_commute {G : Type u} [Group G] {g c : G}
    (hc : c ∈ elementCentralizer g) : g * c = c * g := by
  unfold elementCentralizer at hc
  rw [Subgroup.mem_centralizer_iff] at hc
  exact hc g (by simp)

end CFSG.Section2

namespace CFSG.Section3
universe u

public theorem internalDirectProduct_mul_unique
    {G : Type u} [Group G] {C H K : Subgroup G}
    (h : Section2.IsInternalDirectProduct C H K)
    {h₁ h₂ k₁ k₂ : G}
    (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H)
    (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K)
    (hmul : h₁ * k₁ = h₂ * k₂) :
    h₁ = h₂ ∧ k₁ = k₂ := by
  have hleft_eq_right : h₂⁻¹ * h₁ = k₂ * k₁⁻¹ := by
    calc
      h₂⁻¹ * h₁ = h₂⁻¹ * (h₁ * k₁) * k₁⁻¹ := by
        simp [mul_assoc]
      _ = h₂⁻¹ * (h₂ * k₂) * k₁⁻¹ := by
        rw [hmul]
      _ = k₂ * k₁⁻¹ := by
        simp
  have hmemH : h₂⁻¹ * h₁ ∈ H := H.mul_mem (H.inv_mem hh₂) hh₁
  have hmemK : h₂⁻¹ * h₁ ∈ K := by
    rw [hleft_eq_right]
    exact K.mul_mem hk₂ (K.inv_mem hk₁)
  have hbot : h₂⁻¹ * h₁ ∈ (⊥ : Subgroup G) := by
    have hinf : h₂⁻¹ * h₁ ∈ H ⊓ K := Subgroup.mem_inf.mpr ⟨hmemH, hmemK⟩
    simpa [h.inf_eq_bot] using hinf
  have hh_eq_one : h₂⁻¹ * h₁ = 1 := by
    simpa using hbot
  have hh : h₁ = h₂ := by
    calc
      h₁ = h₂ * (h₂⁻¹ * h₁) := by simp
      _ = h₂ := by simp [hh_eq_one]
  have hk : k₁ = k₂ := by
    have hmul' := congrArg (fun z : G => h₂⁻¹ * z) hmul
    simpa [hh, mul_assoc] using hmul'
  exact ⟨hh, hk⟩

end CFSG.Section3

namespace CFSG.Section2
universe u

public theorem conjBy_pow {G : Type u} [Group G] (x y : G) (n : ℕ) :
    conjBy x (y ^ n) = conjBy x y ^ n := by
  simp [conjBy]

end CFSG.Section2

namespace CFSG.Section2
universe u

public theorem conjugateIn_trans {G : Type u} [Group G] {a b c : G}
    (hab : conjugateIn a b) (hbc : conjugateIn b c) :
    conjugateIn a c := by
  rcases hab with ⟨x, rfl⟩
  rcases hbc with ⟨y, rfl⟩
  refine ⟨y * x, ?_⟩
  simp [conjBy, mul_assoc]

end CFSG.Section2

namespace CFSG.Section2
universe u

public theorem mem_elementCentralizer_of_conjBy_eq_self {G : Type u} [Group G]
    {a g : G} (hga : conjBy g a = a) :
    g ∈ elementCentralizer a := by
  unfold elementCentralizer
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  subst z
  calc
    a * g = conjBy g a * g := by rw [hga]
    _ = g * a := by simp [conjBy, mul_assoc]

end CFSG.Section2

namespace CFSG.Section3

end CFSG.Section3

namespace CFSG.Section8
universe u

public theorem one_not_mem_dadeSupport_of_hypothesis2
    {G : Type u} [Group G] [Finite G]
    {A : Set G} {L : Subgroup G} {H : G → Subgroup G}
    (h22 : Section2.Hypothesis2 A L H) :
    (1 : G) ∉ Section2.dadeSupport A H := by
  intro hmem
  rcases hmem with ⟨a, ha, h0, hh0, hconj⟩
  rcases hconj with ⟨x, hx⟩
  have hprod : a * h0 = 1 := by
    simpa [Section2.conjBy] using hx.symm
  have haH : a ∈ H a := by
    have hhInv : h0⁻¹ ∈ H a := (H a).inv_mem hh0
    have ha_eq : a = h0⁻¹ := by
      calc
        a = a * 1 := by simp
        _ = a * (h0 * h0⁻¹) := by simp
        _ = (a * h0) * h0⁻¹ := by simp [mul_assoc]
        _ = 1 * h0⁻¹ := by rw [hprod]
        _ = h0⁻¹ := by simp
    simpa [ha_eq] using hhInv
  have haCent : a ∈ Section2.centralizerIn L a := by
    refine ⟨h22.subset_L a ha, ?_⟩
    change a ∈ Subgroup.centralizer ({a} : Set G)
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    simp
  have haInf : a ∈ H a ⊓ Section2.centralizerIn L a := ⟨haH, haCent⟩
  have haBot : a ∈ (⊥ : Subgroup G) := by
    simpa [(h22.centralizer_eq_product ha).inf_eq_bot] using haInf
  exact h22.subset_punctured a ha (by simpa using haBot)

end CFSG.Section8

namespace CFSG.BenderSuzuki.PFAppendixIV
universe u
open CFSG
open scoped BigOperators
open Section1

public theorem lemma_2_b_virtualCharacter_zsmul
    {X : Type u} [Group X]
    (z : ℤ) {chi : ClassFunction X}
    (hchi : Theory.Character.IsVirtualCharacter chi) :
    Theory.Character.IsVirtualCharacter ((z : ℂ) • chi) := by
  classical
  rcases hchi with ⟨r, m, k, rho, rfl⟩
  refine ⟨r, fun i => z * m i, k, rho, ?_⟩
  ext x
  simp [Theory.Character.virtualCharacterOfRepresentations, Finset.mul_sum, mul_assoc]

end CFSG.BenderSuzuki.PFAppendixIV

namespace CFSG.Section4Scratch
universe u

public theorem normalizesSet_subgroup_of_normal_pf45
    {L : Type u} [Group L]
    (K : Subgroup L) [K.Normal] (g : L) :
    Section2.normalizesSet (K : Set L) g := by
  intro x
  constructor
  · intro hx
    have hx' : g⁻¹ * (g * x * g⁻¹) * g ∈ K := by
      simpa [mul_assoc] using
        (show K.Normal from inferInstance).conj_mem (g * x * g⁻¹) hx g⁻¹
    simpa [Section2.conjBy, mul_assoc] using hx'
  · intro hx
    simpa [Section2.conjBy] using
      (show K.Normal from inferInstance).conj_mem x hx g

end CFSG.Section4Scratch

namespace CFSG.Section9
universe u

public theorem internalSemidirectProduct_top_of_normal_isComplement'_sec9
    {L : Type u} [Group L]
    {H K : Subgroup L} [H.Normal]
    (hcomp : H.IsComplement' K) :
    Section2.IsInternalSemidirectProduct (⊤ : Subgroup L) H K := by
  refine ⟨by intro _ _; trivial, by intro _ _; trivial, ?_, ?_, ?_⟩
  · intro k _ h hh
    simpa [Section2.conjBy] using
      (inferInstance : H.Normal).conj_mem h hh k
  · apply le_antisymm
    · intro x hx
      exact (Subgroup.disjoint_def.mp hcomp.disjoint) hx.1 hx.2
    · exact bot_le
  · intro c _hc
    rcases hcomp.2 c with ⟨⟨⟨h, hhH⟩, ⟨k, hkK⟩⟩, hck⟩
    exact ⟨h, hhH, k, hkK, hck.symm⟩

end CFSG.Section9

namespace CFSG.Section10
universe u

public theorem isVirtualCharacter_intCast_smul_sec10
    {G : Type u}
    [Group G]
    [Finite G]
    {χ : Section1.ClassFunction G}
    (n : ℤ)
    (hχ : Theory.Character.IsVirtualCharacter χ) :
    Theory.Character.IsVirtualCharacter ((n : ℂ) • χ) := by
  classical
  rcases hχ with ⟨r, m, k, ρ, rfl⟩
  refine ⟨r, fun i => n * m i, k, ρ, ?_⟩
  ext g
  simp [Theory.Character.virtualCharacterOfRepresentations, Finset.mul_sum, mul_assoc]

end CFSG.Section10

namespace CFSG.Section2
universe u

public theorem conjBy_mem_H_of_mem_elementCentralizer {G : Type u} [Group G] [Finite G]
    {A : Set G} {L : Subgroup G} {H : G → Subgroup G}
    (h : Hypothesis2 A L H) {a g u : G}
    (ha : a ∈ A) (hg : g ∈ elementCentralizer a) (hu : u ∈ H a) :
    conjBy g u ∈ H a := by
  let C := elementCentralizer a
  have hprod := h.centralizer_eq_product ha
  have : ((H a).subgroupOf C).Normal := by
    simpa [C] using internalSemidirectProduct_left_normal hprod
  have hmem :=
    (inferInstance : ((H a).subgroupOf C).Normal).conj_mem
      (⟨u, hprod.left_le hu⟩ : C) hu (⟨g, hg⟩ : C)
  change (((⟨g, hg⟩ : C) * (⟨u, hprod.left_le hu⟩ : C) *
    (⟨g, hg⟩ : C)⁻¹ : C) : G) ∈ H a at hmem
  simpa [C, conjBy, mul_assoc] using hmem

end CFSG.Section2

namespace CFSG.Section5

public theorem scalarProduct_sub_right_pf53
    {G : Type*} [Finite G] (φ ψ1 ψ2 : Section1.ClassFunction G) :
    Section1.scalarProduct G φ (ψ1 - ψ2) =
      Section1.scalarProduct G φ ψ1 - Section1.scalarProduct G φ ψ2 := by
  calc
    Section1.scalarProduct G φ (ψ1 - ψ2)
        = Section1.scalarProduct G φ (ψ1 + (-1 : ℂ) • ψ2) := by
            congr 1
            ext g
            simp [sub_eq_add_neg]
    _ = Section1.scalarProduct G φ ψ1 +
          Section1.scalarProduct G φ ((-1 : ℂ) • ψ2) := by
            rw [Section3.sp_add_right]
    _ = Section1.scalarProduct G φ ψ1 - Section1.scalarProduct G φ ψ2 := by
          rw [Section1.scalarProduct_smul_right]
          simp [sub_eq_add_neg]

end CFSG.Section5

namespace CFSG.Section2
universe u

public theorem conjBy_mem_cosetProduct_of_mem_elementCentralizer'
    {G : Type u} [Group G] [Finite G]
    {A : Set G} {L : Subgroup G} {H : G → Subgroup G}
    (h : Hypothesis2 A L H) {a g z : G}
    (ha : a ∈ A) (hg : g ∈ elementCentralizer a)
    (hz : z ∈ cosetProduct a (H a)) :
    conjBy g z ∈ cosetProduct a (H a) := by
  rcases hz with ⟨s, hs, u, hu, rfl⟩
  rw [Set.mem_singleton_iff] at hs
  subst s
  refine ⟨a, by simp, conjBy g u, conjBy_mem_H_of_mem_elementCentralizer h ha hg hu, ?_⟩
  calc
    conjBy g (a * u) = conjBy g a * conjBy g u := by
      simp [conjBy, mul_assoc]
    _ = a * conjBy g u := by
      rw [show conjBy g a = a by
        calc
          conjBy g a = g * a * g⁻¹ := rfl
          _ = a * g * g⁻¹ := by rw [mem_elementCentralizer_commute hg]
          _ = a := by simp [mul_assoc]]

end CFSG.Section2
