module

public import CFSG.LocalAnalysis.StandardType.GGOneFiveDefs
public import CFSG.LocalAnalysis.StandardType.GGSecFiveZSMatrices

@[expose] public noncomputable section

namespace CFSG.StandardType.ZS

open Subgroup

section Linear

def IsRefl (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (t : U ≃ₗ[ZMod p] U) : Prop :=
  t * t = 1 ∧
    Module.finrank (ZMod p) (LinearMap.range ((t : U →ₗ[ZMod p] U) - LinearMap.id)) = 1

def ReflGen (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (A : Subgroup (U ≃ₗ[ZMod p] U)) : Prop :=
  A = closure {t | t ∈ A ∧ IsRefl p t}

def AbsIrred (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (A : Subgroup (U ≃ₗ[ZMod p] U)) : Prop :=
  (∀ W : Submodule (ZMod p) U, (∀ a ∈ A, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∀ T : Module.End (ZMod p) U,
      (∀ a ∈ A, T ∘ₗ (a : U →ₗ[ZMod p] U) = (a : U →ₗ[ZMod p] U) ∘ₗ T) →
        ∃ c : ZMod p, T = c • LinearMap.id

def LinWeyl (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (A : Subgroup (U ≃ₗ[ZMod p] U)) : Prop :=
  ∃ (ι : Type) (M : CoxeterMatrix ι), GGIsWeylMatrix M ∧
    ∃ f : M.Group ≃* ↥A, ∀ i, IsRefl p (f (M.simple i) : U ≃ₗ[ZMod p] U)

def IsIsom (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (Q : QuadraticForm (ZMod p) U) (g : U ≃ₗ[ZMod p] U) : Prop := ∀ v, Q (g v) = Q v

def ClassRefl (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (Q : QuadraticForm (ZMod p) U) (c : ZMod p) : Set (U ≃ₗ[ZMod p] U) :=
  {t | IsRefl p t ∧ IsIsom p Q t ∧ ∃ a, Q a = c ∧ t a = -a}

def permMap (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    {n : ℕ} (f : Module.Basis (Fin n) (ZMod p) U) (σ : Equiv.Perm (Fin n)) :
    U ≃ₗ[ZMod p] U :=
  f.equiv f σ

def diagMap (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    {n : ℕ} (f : Module.Basis (Fin n) (ZMod p) U) (d : Fin n → (ZMod p)ˣ) : U ≃ₗ[ZMod p] U :=
  f.equivFun.trans ((LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (d i)).trans
    f.equivFun.symm)

def pairUnit (p : ℕ) {n : ℕ} (i₀ i₁ : Fin n) (ζ : (ZMod p)ˣ) : Fin n → (ZMod p)ˣ :=
  fun i => if i = i₀ then ζ else if i = i₁ then ζ⁻¹ else 1

def gmmn (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    {n : ℕ} (f : Module.Basis (Fin n) (ZMod p) U) (i₀ i₁ : Fin n) (ζ : (ZMod p)ˣ) :
    Subgroup (U ≃ₗ[ZMod p] U) :=
  closure (Set.range (permMap p f) ∪ {diagMap p f (pairUnit p i₀ i₁ ζ)})

def g2mmn (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    {n : ℕ} (f : Module.Basis (Fin n) (ZMod p) U) (i₀ i₁ : Fin n) (ζ : (ZMod p)ˣ) :
    Subgroup (U ≃ₗ[ZMod p] U) :=
  closure (Set.range (permMap p f) ∪
    {diagMap p f (fun i => if i = i₀ then -1 else 1), diagMap p f (pairUnit p i₀ i₁ ζ)})

def DMax (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (A : Subgroup (U ≃ₗ[ZMod p] U)) (d : ℕ) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, IsRefl p x → IsRefl p y → orderOf (x * y) ≤ d) ∧
    ∃ x ∈ A, ∃ y ∈ A, IsRefl p x ∧ IsRefl p y ∧ orderOf (x * y) = d

def OneClass (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (A : Subgroup (U ≃ₗ[ZMod p] U)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, IsRefl p x → IsRefl p y → ∃ g ∈ A, y = g * x * g⁻¹

end Linear

inductive ExcRow
  | N4 | EN4 | K5 | K6 | H4 | H3 | J34 | J35 | EJ35 | J44
  deriving DecidableEq

namespace ExcRow

def deg : ExcRow → ℕ
  | N4 | EN4 | H4 | J44 => 4 | K5 => 5 | K6 => 6 | H3 | J34 | J35 | EJ35 => 3

def ord : ExcRow → ℕ
  | N4 => 2 ^ 9 * 3 * 5 | EN4 => 2 ^ 10 * 3 ^ 2 * 5 | K5 => 2 ^ 7 * 3 ^ 4 * 5
  | K6 => 2 ^ 9 * 3 ^ 7 * 5 * 7 | H4 => 2 ^ 6 * 3 ^ 2 * 5 ^ 2 | H3 => 120 | J34 => 336
  | J35 => 2 ^ 4 * 3 ^ 3 * 5 | EJ35 => 2 ^ 5 * 3 ^ 3 * 5 * 7 | J44 => 2 ^ 9 * 3 ^ 2 * 5 * 7

def cen : ExcRow → ℕ
  | N4 | EN4 | J44 => 4 | K5 | H4 | H3 | J34 => 2 | K6 | J35 | EJ35 => 6

def dmax : ExcRow → ℕ
  | N4 | EN4 | J34 | J44 => 4 | K5 | K6 => 3 | H4 | H3 | J35 | EJ35 => 5

def admissible (p : ℕ) : ExcRow → Prop
  | N4 | EN4 => True | K5 | K6 => p ≠ 3 | H4 | H3 => p ≠ 5 | J34 => p ≠ 7 | J35 => p ≠ 3
  | EJ35 => p = 5 | J44 => p = 3

def needsModel : ExcRow → Prop
  | N4 | EN4 | K5 | K6 => True | _ => False

end ExcRow

section Models

attribute [local instance] factPrimeThirteen

def n4Gens : Set (Matrix (Fin 4) (Fin 4) (ZMod 13)) :=
  {piMat 0 1 1, piMat 1 2 1, piMat 0 1 5, aMat}

def en4Gens : Set (Matrix (Fin 4) (Fin 4) (ZMod 13)) :=
  n4Gens ∪ {Matrix.diagonal fun i => if i = 3 then -1 else 1}

def ctRoots : Set ((Fin 6 → ZMod 13) × (Fin 6 → ZMod 13)) :=
  {w | ∃ i j : Fin 6, i < j ∧ ∃ k : ℕ, k < 3 ∧
      w = (Pi.single i 1 - Pi.single j (om ^ k), Pi.single i 1 - Pi.single j (om ^ (2 * k)))} ∪
  {w | ∃ t : Fin 6 → ℕ, t 0 = 0 ∧ (∀ i, t i < 3) ∧ (∑ i, t i) % 3 = 0 ∧
      w = (fun i => om ^ t i, fun i => om ^ (2 * t i))}

def k6Gens : Set (Matrix (Fin 6) (Fin 6) (ZMod 13)) :=
  {M | ∃ w ∈ ctRoots, M = herRefl w.1 w.2}

def k5Gens : Set (Matrix (Fin 6) (Fin 6) (ZMod 13)) :=
  {M | ∃ w ∈ ctRoots, (w.1 0 - w.1 1 = 0) ∧ M = herRefl w.1 w.2}

def glClosure {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) (ZMod 13))) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod 13)) :=
  closure {g | (g : Matrix (Fin n) (Fin n) (ZMod 13)) ∈ S}

def IsReflMat {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) (ZMod 13)) : Prop :=
  g * g = 1 ∧ ((g : Matrix (Fin n) (Fin n) (ZMod 13)) - 1).rank = 1

def mdeg : ExcRow → ℕ
  | .K5 => 6 | k => k.deg

def model : (k : ExcRow) → Subgroup (Matrix.GeneralLinearGroup (Fin (mdeg k)) (ZMod 13))
  | .N4 => glClosure n4Gens | .EN4 => glClosure en4Gens
  | .K5 => glClosure k5Gens | .K6 => glClosure k6Gens
  | _ => ⊥

def ModelIso (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (k : ExcRow) (A : Subgroup (U ≃ₗ[ZMod p] U)) : Prop :=
  ∃ f : ↥(model k) ≃* ↥A, ∀ g : ↥(model k), IsReflMat g.1 ↔
    IsRefl p (f g : U ≃ₗ[ZMod p] U)

end Models

section UseForm

inductive Family (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (A : Subgroup (U ≃ₗ[ZMod p] U)) : Prop
  | weyl : LinWeyl p A → Family p A
  | slpm : (∀ g : U ≃ₗ[ZMod p] U, g ∈ A ↔ (LinearEquiv.det g = 1 ∨ LinearEquiv.det g = -1)) →
      Family p A
  | orth (Q : QuadraticForm (ZMod p) U) : (QuadraticMap.polarBilin Q).Nondegenerate →
      (∀ g, g ∈ A ↔ IsIsom p Q g) → Family p A
  | orthClass (Q : QuadraticForm (ZMod p) U) (c : ZMod p) :
      (QuadraticMap.polarBilin Q).Nondegenerate → c ≠ 0 → A = closure (ClassRefl p Q c) → Family p A
  | gmmn {n : ℕ} (f : Module.Basis (Fin n) (ZMod p) U) (i₀ i₁ : Fin n) (ζ : (ZMod p)ˣ) (m : ℕ) :
      i₀ ≠ i₁ → 3 ≤ m → orderOf ζ = m → A = gmmn p f i₀ i₁ ζ → Family p A
  | g2mmn {n : ℕ} (f : Module.Basis (Fin n) (ZMod p) U) (i₀ i₁ : Fin n) (ζ : (ZMod p)ˣ) (m : ℕ) :
      i₀ ≠ i₁ → 2 ≤ m → orderOf ζ = 2 * m → A = g2mmn p f i₀ i₁ ζ → Family p A
  | exc (k : ExcRow) : k.admissible p → Module.finrank (ZMod p) U = k.deg →
      Nat.card A = k.ord → Nat.card (center A) = k.cen → DMax p A k.dmax → OneClass p A →
      (k.needsModel → ModelIso p k A) → Family p A
  | h4 : p ≠ 5 → Module.finrank (ZMod p) U = 4 → Nat.card A = 14400 →
      (LinearEquiv.neg (ZMod p) : U ≃ₗ[ZMod p] U) ∈ A → DMax p A 5 → OneClass p A → Family p A

def UseInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (U : Type) [AddCommGroup U] [Module (ZMod p) U]
    [Module.Finite (ZMod p) U] (A : Subgroup (U ≃ₗ[ZMod p] U)), p ≠ 2 →
      3 ≤ Module.finrank (ZMod p) U → ReflGen p A → AbsIrred p A → Family p A

def WitCR (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (A : Subgroup (U ≃ₗ[ZMod p] U)) (r : U ≃ₗ[ZMod p] U) : Prop :=
  ∃ g ∈ A, 4 < orderOf (r * (g * r * g⁻¹))

def WitL51 (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (A : Subgroup (U ≃ₗ[ZMod p] U)) (r : U ≃ₗ[ZMod p] U) : Prop :=
  ∀ r₂ ∈ A, IsRefl p r₂ → orderOf (r * r₂) = 3 → ∃ g ∈ A,
    ¬ (Commute (g * r * g⁻¹) r ∧ Commute (g * r * g⁻¹) r₂) ∧
    ¬ Nat.card (closure ({r, r₂, g * r * g⁻¹} : Set (U ≃ₗ[ZMod p] U))) ∣ 48

def WitMON (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (A : Subgroup (U ≃ₗ[ZMod p] U)) : Prop :=
  ∃ (n : ℕ) (f : Module.Basis (Fin n) (ZMod p) U), 3 ≤ n ∧
    (∀ a ∈ A, ∀ i, ∃ j, ∃ c : ZMod p, c ≠ 0 ∧ a (f i) = c • f j) ∧
    ∃ a ∈ A, (∀ i, ∃ c : ZMod p, a (f i) = c • f i) ∧
      ∃ i, ∃ c : ZMod p, a (f i) = c • f i ∧ c ≠ 1 ∧ c ≠ -1

def WitNEG3 (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (A : Subgroup (U ≃ₗ[ZMod p] U)) : Prop :=
  Module.finrank (ZMod p) U = 3 ∧ (LinearEquiv.neg (ZMod p) : U ≃ₗ[ZMod p] U) ∈ A

def WitORTH (p : ℕ) {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    (A : Subgroup (U ≃ₗ[ZMod p] U)) : Prop :=
  p = 3 ∧ (Module.finrank (ZMod p) U = 4 ∨ Module.finrank (ZMod p) U = 5) ∧
    ∃ Q : QuadraticForm (ZMod p) U, (QuadraticMap.polarBilin Q).Nondegenerate ∧
      ∀ g, g ∈ A ↔ IsIsom p Q g

def WitnessInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (U : Type) [AddCommGroup U] [Module (ZMod p) U]
    [Module.Finite (ZMod p) U] (A : Subgroup (U ≃ₗ[ZMod p] U)), p ≠ 2 →
      3 ≤ Module.finrank (ZMod p) U → ReflGen p A → AbsIrred p A → Family p A →
        LinWeyl p A ∨ WitMON p A ∨ WitNEG3 p A ∨ WitORTH p A ∨
          ∀ r ∈ A, IsRefl p r → WitCR p A r ∨ WitL51 p A r

end UseForm

end CFSG.StandardType.ZS

namespace CFSG.StandardType

public lemma l05nK42_permMap_apply
    {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {n : ℕ} (b : Module.Basis (Fin n) (ZMod p) V) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    ZS.permMap p b σ (b k) = b (σ k) :=
  Module.Basis.equiv_apply (b := b) (b' := b) (e := σ) (i := k)

end CFSG.StandardType

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Module.Finite (ZMod p) U]

omit [Module.Finite (ZMod p) U] in
public theorem exists_isRefl_of_ne_bot {J : Subgroup (U ≃ₗ[ZMod p] U)} (hgen : ReflGen p J)
    (hnonbot : J ≠ ⊥) : ∃ r ∈ J, IsRefl p r := by
  by_contra h
  push Not at h
  have hset : {t : U ≃ₗ[ZMod p] U | t ∈ J ∧ IsRefl p t} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact h t
  exact hnonbot (by rw [hgen, hset]; simp)

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS

public theorem owR34_classRefl_smul_gen {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) (c u : ZMod 3) (hu : u ≠ 0) :
    ClassRefl 3 Q c = ClassRefl 3 (u • Q) (u * c) := by
  ext t
  simp only [ClassRefl, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hr, hiso, a, ha, hta⟩
    refine ⟨hr, ?_, a, ?_, hta⟩
    · intro v
      show (u • Q) (t v) = (u • Q) v
      simp only [_root_.smul_apply, smul_eq_mul]
      rw [hiso v]
    · show (u • Q) a = u * c
      rw [_root_.smul_apply, ha]
      rfl
  · rintro ⟨hr, hiso, a, ha, hta⟩
    refine ⟨hr, ?_, a, ?_, hta⟩
    · intro v
      have h := hiso v
      simp only [_root_.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hu h
    · have h := ha
      simp only [_root_.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hu h

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS

public theorem wMon_diagMap_apply {p : ℕ} {U : Type} [AddCommGroup U] [Module (ZMod p) U]
    {n : ℕ} (f : Module.Basis (Fin n) (ZMod p) U) (d : Fin n → (ZMod p)ˣ) (i : Fin n) :
    diagMap p f d (f i) = ((d i : (ZMod p)ˣ) : ZMod p) • f i := by
  unfold diagMap
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have hX : (LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfUnit (d j))
      (f.equivFun (f i)) = Pi.single i ((d i : (ZMod p)ˣ) : ZMod p) := by
    funext j
    rw [LinearEquiv.piCongrRight_apply]
    by_cases h : i = j
    · subst h
      simp [Module.Basis.equivFun_self, LinearEquiv.smulOfUnit, Units.smul_def, smul_eq_mul,
        mul_one]
    · simp [Module.Basis.equivFun_self, LinearEquiv.smulOfUnit, h]
  rw [hX, Module.Basis.equivFun_symm_apply, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

end CFSG.StandardType.ZS

namespace CFSG.StandardType.HdRo7C

public lemma hdRo7CGenAux_permMap_apply {p : ℕ} {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) V)
    (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    ZS.permMap p b σ (b k) = b (σ k) :=
  Module.Basis.equiv_apply (b := b) (b' := b) (e := σ) (i := k)

end CFSG.StandardType.HdRo7C

namespace CFSG.StandardType.ZS.NFourData
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Module.Finite (ZMod p) U]

omit [Module.Finite (ZMod p) U] in
public lemma zs4n4_reflGen {x y z : U ≃ₗ[ZMod p] U} (hx : IsRefl p x) (hy : IsRefl p y)
    (hz : IsRefl p z) : ReflGen p (Subgroup.closure ({x, y, z} : Set (U ≃ₗ[ZMod p] U))) := by
  unfold ReflGen
  refine le_antisymm (Subgroup.closure_mono ?_) ((Subgroup.closure_le _).mpr fun w hw => hw.1)
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨Subgroup.subset_closure (by simp), hx⟩
  · exact ⟨Subgroup.subset_closure (by simp), hy⟩
  · exact ⟨Subgroup.subset_closure (by simp), hz⟩

end CFSG.StandardType.ZS.NFourData

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] {n : ℕ}

public theorem permMap_one (f : Module.Basis (Fin n) (ZMod p) U) : permMap p f 1 = 1 := by
  show f.equiv f 1 = 1
  rw [show (1 : Equiv.Perm (Fin n)) = Equiv.refl (Fin n) from rfl, Module.Basis.equiv_refl]
  rfl

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

public theorem _root_.CFSG.StandardType.ZS.ImpExtStd.zsnc_reflGen_closure_insert {H : Subgroup (U ≃ₗ[ZMod p] U)}
    {a : U ≃ₗ[ZMod p] U} (hH : ReflGen p H) (ha : IsRefl p a) :
    ReflGen p (Subgroup.closure (insert a (H : Set (U ≃ₗ[ZMod p] U)))) := by
  unfold ReflGen
  set F := Subgroup.closure (insert a (H : Set (U ≃ₗ[ZMod p] U))) with hFdef
  have hmem : a ∈ F := by
    rw [hFdef]
    exact Subgroup.subset_closure (Set.mem_insert a _)
  have hHmem : H ≤ F := by
    intro h hh
    rw [hFdef]
    exact Subgroup.subset_closure (Set.mem_insert_of_mem a hh)
  have hS : H ≤ Subgroup.closure {t : U ≃ₗ[ZMod p] U | t ∈ F ∧ IsRefl p t} := by
    rw [hH]
    refine (Subgroup.closure_le _).mpr ?_
    rintro t ⟨htH, htr⟩
    exact Subgroup.subset_closure ⟨hHmem htH, htr⟩
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr fun _ hx => hx.1)
  rw [hFdef]
  refine (Subgroup.closure_le _).mpr ?_
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact Subgroup.subset_closure ⟨hmem, ha⟩
  · exact hS hx

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

public theorem isIsom_inv {Q : QuadraticForm (ZMod p) U} {g : U ≃ₗ[ZMod p] U}
    (hg : IsIsom p Q g) : IsIsom p Q g⁻¹ := by
  intro v
  have h := hg (g⁻¹ v)
  simpa using h.symm

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

public theorem isIsom_mul {Q : QuadraticForm (ZMod p) U} {g h : U ≃ₗ[ZMod p] U}
    (hg : IsIsom p Q g) (hh : IsIsom p Q h) : IsIsom p Q (g * h) := by
  intro v
  rw [mul_apply_eq_comp, hg, hh]

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

public theorem zs4d_reflGen_sup {A B : Subgroup (U ≃ₗ[ZMod p] U)} (hA : ReflGen p A)
    (hB : ReflGen p B) : ReflGen p (A ⊔ B) :=
  le_antisymm (sup_le
      ((Eq.le hA).trans (Subgroup.closure_mono fun _ ht => ⟨Subgroup.mem_sup_left ht.1, ht.2⟩))
      ((Eq.le hB).trans (Subgroup.closure_mono fun _ ht => ⟨Subgroup.mem_sup_right ht.1, ht.2⟩)))
    ((Subgroup.closure_le _).mpr fun _ ht => ht.1)

end CFSG.StandardType.ZS
