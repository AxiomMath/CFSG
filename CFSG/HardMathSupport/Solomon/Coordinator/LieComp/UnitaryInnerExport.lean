module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.SLFacts
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.SUFacts
public import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.UnitaryInner
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.CentralQuotient
import CFSG.LocalAnalysis.ComponentInitial.TwoPrimeSolvable
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
  CFSG.RankThree.PartOne.KCUnitaryModel

section Helpers

open Polynomial CFSG.ClassicalGroups.UnitaryFlag CFSG.RankThree.PartOne.KCUnitary
  CFSG.RankThree.PartOne.KCPrimary CFSG.RankThree.PartOne
  CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple CFSG.Open

section Abstract

universe u

variable {ℓ f : ℕ} {K : Type} [Field K] {hK : UnitaryFieldData ℓ f K} {V : Type u}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {B : V →ₛₗ[hK.bar] V →ₗ[K] K}
  {x : LinearMap.GeneralLinearGroup K V}

end Abstract

section Concrete

variable {ℓ f : ℕ} {K : Type} [Field K]

private theorem primaryData_toLin' {n : ℕ} (h : UnitaryFieldData ℓ f K) {P : GL (Fin n) K}
    (hP : P ∈ primeFormUnitary h (idGram K n)) {c : Kˣ} {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (hap : P ^ p = Matrix.GeneralLinearGroup.scalar (Fin n) c) :
    UnitaryPrimaryData h.bar (idForm h n) (Matrix.GeneralLinearGroup.toLin P) := by
  have : CharP K ℓ := h.charP
  have hpK : (p : K) ≠ 0 := by
    intro h0
    have := (CharP.cast_eq_zero_iff K ℓ p).mp h0
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq h.prime hp).mp this).symm
  have hsq := Dickson.Sec6.Up34Chev2.squarefree_minpoly_toLin_of_pow_scalar hpK hap
  have hX : ((Matrix.GeneralLinearGroup.toLin P : LinearMap.GeneralLinearGroup K (Fin n → K)) :
      Module.End K (Fin n → K)) = Matrix.toLin' (P : Matrix (Fin n) (Fin n) K) :=
    (Matrix.toLin'_apply' _).symm
  refine ⟨h.bar_bar, idForm_isSymm h n, idForm_separatingLeft h n,
    (toLin_mem_sesqUnitaryGroup_iff P).mpr hP, ?_⟩
  rw [hX]
  exact hsq

variable (h : UnitaryFieldData ℓ f K) (n : ℕ)

noncomputable def toLinSU :
    ↥(gramSU h (idGram K n)) →* LinearMap.GeneralLinearGroup K (Fin n → K) :=
  (Matrix.GeneralLinearGroup.toLin : GL (Fin n) K ≃* LinearMap.GeneralLinearGroup K (Fin n → K)
    ).toMonoidHom.comp (gramSU h (idGram K n)).subtype

variable {h n}

private theorem toLinSU_injective : Function.Injective (toLinSU h n) := fun _ _ e =>
  Subtype.ext (Matrix.GeneralLinearGroup.toLin.injective e)

private theorem toLinSU_mem_sesqSpecialUnitaryGroup (g : ↥(gramSU h (idGram K n))) :
    toLinSU h n g ∈ sesqSpecialUnitaryGroup (idForm h n) :=
  (toLin_mem_sesqSpecialUnitaryGroup_iff h (idGram K n) (g : GL (Fin n) K)).mpr g.2

private theorem mem_range_toLinSU {g' : LinearMap.GeneralLinearGroup K (Fin n → K)}
    (hg' : g' ∈ sesqSpecialUnitaryGroup (idForm h n)) : g' ∈ (toLinSU h n).range := by
  have hmem : Matrix.GeneralLinearGroup.toLin.symm g' ∈ gramSU h (idGram K n) := by
    rw [← toLin_mem_sesqSpecialUnitaryGroup_iff h (idGram K n), MulEquiv.apply_symm_apply]
    exact hg'
  exact ⟨⟨Matrix.GeneralLinearGroup.toLin.symm g', hmem⟩, by
    show Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.toLin.symm g') = g'
    exact MulEquiv.apply_symm_apply _ _⟩

private theorem mem_fixSubgroup_primeFormConjSU_iff (A : primeFormUnitary h (idGram K n))
    {x : LinearMap.GeneralLinearGroup K (Fin n → K)}
    (hx : x = Matrix.GeneralLinearGroup.toLin (A : GL (Fin n) K))
    (g : ↥(gramSU h (idGram K n))) :
    g ∈ fixSubgroup (primeFormConjSU h (idGram K n) A) ↔ toLinSU h n g ∈ gl_centralizer x := by
  subst hx
  rw [mem_fixSubgroup, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
  have e : toLinSU h n g * Matrix.GeneralLinearGroup.toLin (A : GL (Fin n) K) =
      Matrix.GeneralLinearGroup.toLin (A : GL (Fin n) K) * toLinSU h n g ↔
      (g : GL (Fin n) K) * (A : GL (Fin n) K) = (A : GL (Fin n) K) * (g : GL (Fin n) K) := by
    change Matrix.GeneralLinearGroup.toLin (g : GL (Fin n) K) *
      Matrix.GeneralLinearGroup.toLin (A : GL (Fin n) K) =
        Matrix.GeneralLinearGroup.toLin (A : GL (Fin n) K) *
          Matrix.GeneralLinearGroup.toLin (g : GL (Fin n) K) ↔ _
    rw [← map_mul, ← map_mul]
    exact Matrix.GeneralLinearGroup.toLin.injective.eq_iff
  rw [e]
  constructor
  · intro hα
    have h1 : (A : GL (Fin n) K) * g * (A : GL (Fin n) K)⁻¹ = g := congrArg Subtype.val hα
    calc (g : GL (Fin n) K) * (A : GL (Fin n) K)
        = ((A : GL (Fin n) K) * g * (A : GL (Fin n) K)⁻¹) * (A : GL (Fin n) K) := by rw [h1]
      _ = (A : GL (Fin n) K) * g := by group
  · intro hc
    apply Subtype.ext
    change (A : GL (Fin n) K) * g * (A : GL (Fin n) K)⁻¹ = g
    rw [mul_inv_eq_iff_eq_mul]
    exact hc.symm

private theorem toLinSU_mem_unitaryCentralizer (A : primeFormUnitary h (idGram K n))
    {x : LinearMap.GeneralLinearGroup K (Fin n → K)}
    (hx : x = Matrix.GeneralLinearGroup.toLin (A : GL (Fin n) K))
    {g : ↥(gramSU h (idGram K n))} (hg : g ∈ fixSubgroup (primeFormConjSU h (idGram K n) A)) :
    toLinSU h n g ∈ unitaryCentralizer (idForm h n) x :=
  Subgroup.mem_inf.mpr ⟨sesqSpecialUnitaryGroup_le _ (toLinSU_mem_sesqSpecialUnitaryGroup g),
    (mem_fixSubgroup_primeFormConjSU_iff A hx g).mp hg⟩

theorem exists_good_primaryFactor_of_component (hq : 2 ≤ ℓ ^ f)
    (A : primeFormUnitary h (idGram K n)) {x : LinearMap.GeneralLinearGroup K (Fin n → K)}
    (hx : x = Matrix.GeneralLinearGroup.toLin (A : GL (Fin n) K))
    (H : UnitaryPrimaryData h.bar (idForm h n) x)
    (T : Subgroup (primeFormP h (idGram K n)))
    (hT : IsComponentOf T (fixSubgroup (primeFormConjHom h (idGram K n) A))) :
    ∃ a : {a : primaryFactors (x : Module.End K (Fin n → K)) // IsGoodBlock h x a},
      T = ((specialBlock (idForm h n) x (a.1 : K[X])).comap (toLinSU h n)).map
        (QuotientGroup.mk' (normOneScalars h (gramSU h (idGram K n)) n)) := by
  classical
  have := h.finite
  let α : MulAut ↥(gramSU h (idGram K n)) := primeFormConjSU h (idGram K n) A
  let φ : ↥(fixSubgroup α) →* gl_centralizer x :=
    ((toLinSU h n).comp (fixSubgroup α).subtype).codRestrict (gl_centralizer x) fun g =>
      (mem_fixSubgroup_primeFormConjSU_iff A hx g.1).mp g.2
  have hφU : ∀ g, (φ g : LinearMap.GeneralLinearGroup K (Fin n → K)) ∈
      unitaryCentralizer (idForm h n) x := fun g => toLinSU_mem_unitaryCentralizer A hx g.2
  let ρ : (b : {b : primaryFactors (x : Module.End K (Fin n → K)) // ¬ IsGoodBlock h x b}) →
      ↥(fixSubgroup α) →* blockGL (x : Module.End K (Fin n → K)) (b.1 : K[X]) :=
    fun b => (blockRestrict x (b.1 : K[X])).comp φ
  have : ∀ b, Group.IsSolvable ↥(ρ b).range := fun b =>
    LieSemisimple.isSolvable_range_blockRestrict_of_not_good hq H b.1 b.2 φ hφU
  have : Group.IsSolvable ((b : {b : primaryFactors (x : Module.End K (Fin n → K)) //
      ¬ IsGoodBlock h x b}) → ↥(ρ b).range) := isSolvable_pi_of_finite
  have : Group.IsSolvable ((b : primaryFactors (x : Module.End K (Fin n → K))) →
      (AdjoinRoot (b : K[X]))ˣ) := inferInstance
  let ψ : ↥(fixSubgroup α) →* ((b : primaryFactors (x : Module.End K (Fin n → K))) →
      (AdjoinRoot (b : K[X]))ˣ) × ((b : {b : primaryFactors (x : Module.End K (Fin n → K)) //
      ¬ IsGoodBlock h x b}) → ↥(ρ b).range) :=
    MonoidHom.prod (MonoidHom.pi fun b => (blockDetHom x (b : K[X])).comp φ)
      (MonoidHom.pi fun b => (ρ b).rangeRestrict)
  have hSBle : ∀ a : {a : primaryFactors (x : Module.End K (Fin n → K)) // IsGoodBlock h x a},
      specialBlock (idForm h n) x (a.1 : K[X]) ≤ (toLinSU h n).range := fun a g hg =>
    mem_range_toLinSU (specialBlock_le_sesqSpecialUnitaryGroup_of_good H hq a.1 a.2 hg)
  let F : {a : primaryFactors (x : Module.End K (Fin n → K)) // IsGoodBlock h x a} →
      Subgroup ↥(gramSU h (idGram K n)) :=
    fun a => (specialBlock (idForm h n) x (a.1 : K[X])).comap (toLinSU h n)
  have hFmap : ∀ a, (F a).map (toLinSU h n) = specialBlock (idForm h n) x (a.1 : K[X]) :=
    fun a => Subgroup.map_comap_eq_self (hSBle a)
  have : Finite ↥(gramSU h (idGram K n)) := inferInstance
  have : Finite (primeFormP h (idGram K n)) := inferInstance
  refine components_of_centralQuotient
    (QuotientGroup.mk' (normOneScalars h (gramSU h (idGram K n)) n))
    (QuotientGroup.mk'_surjective _) ?_ α (primeFormConjHom h (idGram K n) A) ?_ F ?_ ?_ ?_ ψ ?_
    T hT
  · rw [QuotientGroup.ker_mk']
    exact normOneScalars_le_center h _ n
  · intro g
    exact (primeFormConjHom_mk h (idGram K n) A g).symm
  · intro a g hg
    exact (mem_fixSubgroup_primeFormConjSU_iff A hx g).mpr
      (specialBlock_le_unitaryCentralizer (Subgroup.mem_comap.mp hg)).2
  · intro a c' hc g hg
    have hcU := toLinSU_mem_unitaryCentralizer A hx hc
    have := conj_mem_specialBlock hcU (Subgroup.mem_comap.mp hg)
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact this
  · intro a
    have e : ↥(F a) ≃* ↥(specialBlock (idForm h n) x (a.1 : K[X])) :=
      (Subgroup.equivMapOfInjective (F a) (toLinSU h n) toLinSU_injective).trans
        (MulEquiv.subgroupCongr (hFmap a))
    exact CFSG.LocalCores.isQuasisimple_of_mulEquiv e.symm
      ((specialBlockFacts_of_good H hq a.1 a.2).quasisimple a.2.1)
  · intro g hg
    have hy := hφU g
    have hdet : ∀ b : primaryFactors (x : Module.End K (Fin n → K)),
        blockDetHom x (b : K[X]) ⟨toLinSU h n g, hy.2⟩ = 1 := fun b =>
      congrFun (congrArg Prod.fst hg) b
    have hbad : ∀ b : primaryFactors (x : Module.End K (Fin n → K)), ¬ IsGoodBlock h x b →
        blockRestrict x (b : K[X]) ⟨toLinSU h n g, hy.2⟩ = 1 := fun b hb =>
      congrArg Subtype.val (congrFun (congrArg Prod.snd hg) ⟨b, hb⟩)
    have hmem := LieSemisimple.mem_iSup_specialBlock_of_blocks H hy hdet hbad
    have hmapsup : (⨆ a, F a).map (toLinSU h n) =
        ⨆ a : {a : primaryFactors (x : Module.End K (Fin n → K)) // IsGoodBlock h x a},
          specialBlock (idForm h n) x (a.1 : K[X]) := by
      rw [Subgroup.map_iSup]
      exact iSup_congr hFmap
    have hk : toLinSU h n g ∈ (⨆ a, F a).map (toLinSU h n) := by
      rw [hmapsup]
      exact hmem
    obtain ⟨s, hs, hs'⟩ := hk
    have : s = g := toLinSU_injective hs'
    rw [← this]
    exact hs

end Concrete

section Block

variable {ℓ f : ℕ} {K : Type} [Field K] {hK : UnitaryFieldData ℓ f K}
  {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : V →ₛₗ[hK.bar] V →ₗ[K] K} {x : LinearMap.GeneralLinearGroup K V}

omit [FiniteDimensional K V] in
private theorem specialBlock_eq_kerImage' {a : K[X]} {Ω : Type*} [Group Ω]
    (φ : orbitFactor B x a ≃* Ω) (ι : Ω →* blockGL (x : Module.End K V) a)
    (D : Ω →* (AdjoinRoot a)ˣ) (hD : ∀ w, D w = blockGLDet (x : Module.End K V) a (ι w))
    (hcompat : ∀ s : orbitFactor B x a,
      ι (φ s) = blockRestrict x a ⟨s.1, orbitFactor_le_gl_centralizer s.2⟩) :
    specialBlock B x a = kerImage (orbitFactor B x a) φ D := by
  ext g
  rw [mem_specialBlock, mem_kerImage]
  constructor
  · rintro ⟨hs, hg, h⟩
    refine ⟨hs, ?_⟩
    rw [hD, hcompat ⟨g, hs⟩]
    exact h
  · rintro ⟨hs, h⟩
    refine ⟨hs, orbitFactor_le_gl_centralizer hs, ?_⟩
    rw [hD, hcompat ⟨g, hs⟩] at h
    exact h

private theorem nonempty_specialBlock_mulEquiv_SL {a : primaryFactors (x : Module.End K V)}
    (hP : PairedPrimaryBlock hK B x a) :
    Nonempty (↥(specialBlock B x (a : K[X])) ≃*
      Matrix.SpecialLinearGroup (Fin (primaryMultiplicity (x : Module.End K V) (a : K[X])))
        (AdjoinRoot (a : K[X]))) := by
  obtain ⟨φ, hφ, -⟩ := exists_pairedFactor hP
  have hspec := specialBlock_eq_kerImage' φ (MonoidHom.id _)
    (blockGLDet (x : Module.End K V) (a : K[X])) (fun _ => rfl)
    (fun s => blockGL_ext fun v hv => hφ s v hv)
  obtain ⟨e1⟩ := nonempty_kerImage_mulEquiv (orbitFactor B x (a : K[X])) φ
    (blockGLDet (x : Module.End K V) (a : K[X]))
  obtain ⟨e2⟩ := nonempty_specialLinearGroup_mulEquiv_ker_det (E := AdjoinRoot (a : K[X]))
    (W := primaryComponent (x : Module.End K V) (a : K[X]))
  exact ⟨((MulEquiv.subgroupCongr hspec).trans e1).trans e2.symm⟩

private theorem nonempty_specialBlock_mulEquiv_sesqSU {a : primaryFactors (x : Module.End K V)}
    (hself : dualPoly hK.bar (a : K[X]) = a) (hS : SelfDualPrimaryBlock hK B x a) :
    ∃ (hE : UnitaryFieldData ℓ (f * (a : K[X]).natDegree) (AdjoinRoot (a : K[X])))
      (Hf : primaryComponent (x : Module.End K V) (a : K[X]) →ₛₗ[hE.bar]
        primaryComponent (x : Module.End K V) (a : K[X]) →ₗ[AdjoinRoot (a : K[X])]
          AdjoinRoot (a : K[X])),
      Hf.IsSymm ∧ Hf.SeparatingLeft ∧
        Nonempty (↥(specialBlock B x (a : K[X])) ≃* ↥(sesqSpecialUnitaryGroup Hf)) := by
  obtain ⟨hE, Hf, hHf, hHfl, φ, hφ, -⟩ := exists_selfDualFactor hself hS
  refine ⟨hE, Hf, hHf, hHfl, ?_⟩
  let D : sesqUnitaryGroup Hf →* (AdjoinRoot (a : K[X]))ˣ :=
    (blockGLDet (x : Module.End K V) (a : K[X])).comp (sesqUnitaryGroup Hf).subtype
  have hspec := specialBlock_eq_kerImage' φ (sesqUnitaryGroup Hf).subtype D (fun _ => rfl)
    (fun s => blockGL_ext fun v hv => hφ s v hv)
  have hker : D.ker = (sesqSpecialUnitaryGroup Hf).subgroupOf (sesqUnitaryGroup Hf) := by
    ext δ
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_sesqSpecialUnitaryGroup]
    constructor
    · intro h
      refine ⟨δ.2, ?_⟩
      have := congrArg Units.val h
      simpa [D, blockGLDet] using this
    · rintro ⟨-, h⟩
      apply Units.ext
      simpa [D, blockGLDet] using h
  obtain ⟨e1⟩ := nonempty_kerImage_mulEquiv (orbitFactor B x (a : K[X])) φ D
  exact ⟨((MulEquiv.subgroupCongr hspec).trans e1).trans
    ((MulEquiv.subgroupCongr hker).trans
      (Subgroup.subgroupOfEquivOfLe (sesqSpecialUnitaryGroup_le Hf)))⟩

end Block

section Factor

variable {ℓ f : ℕ} {K : Type} [Field K] {hK : UnitaryFieldData ℓ f K}
  {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : V →ₛₗ[hK.bar] V →ₗ[K] K} {x : LinearMap.GeneralLinearGroup K V}

private theorem ringChar_eq_three_of_card_eq_nine {E : Type*} [Field E] [Fintype E]
    (h9 : Fintype.card E = 9) : ringChar E = 3 := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card E (ringChar E)
  have hdvd : ringChar E ∣ 3 ^ 2 := by
    have : ringChar E ∣ ringChar E ^ (n : ℕ) := dvd_pow_self _ n.ne_zero
    rw [← hn, h9] at this
    simpa using this
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow hdvd)

theorem exists_field_factor_of_good (hq : 2 ≤ ℓ ^ f) (H : UnitaryPrimaryData hK.bar B x)
    (a : primaryFactors (x : Module.End K V)) (ha : IsGoodBlock hK x a) :
    (∃ (F : Type) (_ : Field F) (_ : Fintype F), ringChar F = ℓ ∧
        Fintype.card F = ℓ ^ (f * (a : K[X]).natDegree) ∧ 4 ≤ Fintype.card F ∧
        Nonempty (↥(specialBlock B x (a : K[X])) ≃*
          Matrix.SpecialLinearGroup (Fin 2) F)) ∨
      (∃ (E : Type) (_ : Field E) (_ : Fintype E) (m : ℕ), ringChar E = ℓ ∧
        Fintype.card E = (ℓ ^ (f * (a : K[X]).natDegree)) ^ 2 ∧ 3 ≤ m ∧
        (m, ℓ ^ (f * (a : K[X]).natDegree)) ≠ (3, 2) ∧
        Nonempty (↥(specialBlock B x (a : K[X])) ≃*
          ↥(StatedSU m (ℓ ^ (f * (a : K[X]).natDegree)) E))) ∨
      (∃ (E : Type) (_ : Field E) (_ : Fintype E) (m : ℕ), ringChar E = ℓ ∧
        Fintype.card E = ℓ ^ (2 * (f * (a : K[X]).natDegree)) ∧ 2 ≤ m ∧
        4 ≤ Fintype.card E ∧
        Nonempty (↥(specialBlock B x (a : K[X])) ≃*
          Matrix.SpecialLinearGroup (Fin m) E)) := by
  have := hK.finite
  have : CharP K ℓ := hK.charP
  have hd : 1 ≤ (a : K[X]).natDegree :=
    Irreducible.natDegree_pos (irreducible_of_mem_primaryFactors a.2)
  have hfd : 1 ≤ f * (a : K[X]).natDegree := Nat.mul_pos hK.one_le hd
  have : Finite (AdjoinRoot (a : K[X])) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot (a : K[X])) := Fintype.ofFinite _
  have hcharE : ringChar (AdjoinRoot (a : K[X])) = ℓ :=
    (Algebra.ringChar_eq K (AdjoinRoot (a : K[X]))).symm.trans (ringChar.eq K ℓ)
  have hm2 : 2 ≤ primaryMultiplicity (x : Module.End K V) (a : K[X]) := ha.1
  by_cases hself : dualPoly hK.bar (a : K[X]) = a
  · obtain ⟨hE, Hf, hHf, hHfl, ⟨e⟩⟩ :=
      nonempty_specialBlock_mulEquiv_sesqSU hself (selfDualPrimaryBlock H a hself)
    have hnum := isGoodBlock_numeric hq hself ha
    have hcardE : Fintype.card (AdjoinRoot (a : K[X])) =
        (ℓ ^ (f * (a : K[X]).natDegree)) ^ 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact hE.card_eq_sq
    rcases Nat.lt_or_ge (primaryMultiplicity (x : Module.End K V) (a : K[X])) 3 with hm | hm
    · have hV : Module.finrank (AdjoinRoot (a : K[X]))
          (primaryComponent (x : Module.End K V) (a : K[X])) = 2 := by
        have : primaryMultiplicity (x : Module.End K V) (a : K[X]) = 2 := by omega
        exact this
      obtain ⟨e2⟩ :=
        CFSG.RankThree.Classical.nonempty_sesqSpecialUnitaryGroup_mulEquiv_SL2 hE hHf hHfl hV
      have : Finite hE.fixedField := inferInstance
      let : Fintype hE.fixedField := Fintype.ofFinite _
      have hcardF : Fintype.card hE.fixedField = ℓ ^ (f * (a : K[X]).natDegree) := by
        rw [← Nat.card_eq_fintype_card]
        exact hE.card_fixedField
      have : Fact ℓ.Prime := ⟨hK.prime⟩
      have : CharP hE.fixedField ℓ := charP_of_card_eq_prime_pow hcardF
      have hcharF : ringChar hE.fixedField = ℓ := ringChar.eq _ _
      have h4 : 4 ≤ Fintype.card hE.fixedField := by
        rw [hcardF]
        exact (hnum.1 (by omega))
      exact Or.inl ⟨hE.fixedField, inferInstance, inferInstance, hcharF, hcardF, h4,
        ⟨e.trans e2⟩⟩
    · obtain ⟨b, hb⟩ := hE.exists_orthonormal_basis hHf hHfl
      obtain ⟨e3⟩ :=
        CFSG.RankThree.CentralLift.nonempty_sesqSpecialUnitaryGroup_mulEquiv_gramSU hE b
          (G := (1 : Matrix (Fin (Module.finrank (AdjoinRoot (a : K[X]))
            (primaryComponent (x : Module.End K V) (a : K[X]))))
            (Fin (Module.finrank (AdjoinRoot (a : K[X]))
            (primaryComponent (x : Module.End K V) (a : K[X])))) (AdjoinRoot (a : K[X]))))
          (fun i j => by rw [hb i j, Matrix.one_apply])
      let e4 := (e.trans e3).trans (MulEquiv.subgroupCongr (unitarySU_eq_gramSU hE _).symm)
      have hne : (primaryMultiplicity (x : Module.End K V) (a : K[X]),
          ℓ ^ (f * (a : K[X]).natDegree)) ≠ (3, 2) := by
        intro hc
        have h1 := congrArg Prod.fst hc
        have h2 := congrArg Prod.snd hc
        simp only at h1 h2
        have := hnum.2 h1
        omega
      exact Or.inr (Or.inl ⟨AdjoinRoot (a : K[X]), inferInstance, inferInstance,
        primaryMultiplicity (x : Module.End K V) (a : K[X]), hcharE, hcardE, hm, hne, ⟨e4⟩⟩)
  · obtain ⟨e⟩ := nonempty_specialBlock_mulEquiv_SL (pairedPrimaryBlock H a (Ne.symm hself))
    have hcard : Nat.card (AdjoinRoot (a : K[X])) = ℓ ^ (2 * (f * (a : K[X]).natDegree)) :=
      natCard_adjoinRoot hK
    have hcard' : Fintype.card (AdjoinRoot (a : K[X])) =
        ℓ ^ (2 * (f * (a : K[X]).natDegree)) := by
      rw [← Nat.card_eq_fintype_card]
      exact hcard
    have h4 : 4 ≤ Fintype.card (AdjoinRoot (a : K[X])) := by
      rw [hcard']
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ ℓ ^ 2 := Nat.pow_le_pow_left hK.prime.two_le 2
        _ ≤ ℓ ^ (2 * (f * (a : K[X]).natDegree)) :=
          Nat.pow_le_pow_right hK.prime.pos (by omega)
    exact Or.inr (Or.inr ⟨AdjoinRoot (a : K[X]), inferInstance, inferInstance,
      primaryMultiplicity (x : Module.End K V) (a : K[X]), hcharE, hcard', hm2, h4, ⟨e⟩⟩)

private theorem exists_lieFactor_of_good (hSL : SLFactorFacts) (hSU : SUFactorFacts)
    (hq : 2 ≤ ℓ ^ f) (H : UnitaryPrimaryData hK.bar B x)
    (a : primaryFactors (x : Module.End K V)) (ha : IsGoodBlock hK x a) :
    ∃ (X : Type) (_ : Group X), LieFactorData ℓ X ∧
      (SLAltSixFacts → SUAltSixFacts → ℓ ≠ 3 →
        ¬ Nonempty ((X ⧸ Subgroup.center X) ≃* alternatingGroup (Fin 6))) ∧
      Nonempty (X ≃* ↥(specialBlock B x (a : K[X]))) := by
  have : Fact ℓ.Prime := ⟨hK.prime⟩
  rcases exists_field_factor_of_good hq H a ha with
      ⟨F, hF, hFt, hcharF, hcardF, h4, ⟨e⟩⟩ |
      ⟨E, hE, hEt, m, hcharE, hcardE, hm, hne, ⟨e⟩⟩ |
      ⟨E, hE, hEt, m, hcharE, hcardE, hm2, h4, ⟨e⟩⟩
  · let : Field F := hF
    let : Fintype F := hFt
    have hX : LieFactorData ℓ (Matrix.SpecialLinearGroup (Fin 2) F) := by
      have := hSL F 2 le_rfl (fun _ => h4)
      rwa [hcharF] at this
    refine ⟨Matrix.SpecialLinearGroup (Fin 2) F, inferInstance, hX, ?_, ⟨e.symm⟩⟩
    rintro hA6 - hℓ3 ⟨e'⟩
    obtain ⟨-, h9⟩ := hA6 F 2 le_rfl ⟨e'⟩
    exact hℓ3 (hcharF.symm.trans (ringChar_eq_three_of_card_eq_nine h9))
  · let : Field E := hE
    let : Fintype E := hEt
    have hX : LieFactorData ℓ ↥(StatedSU m (ℓ ^ (f * (a : K[X]).natDegree)) E) := by
      have := hSU E m _ hcardE hm hne
      rwa [hcharE] at this
    refine ⟨↥(StatedSU m (ℓ ^ (f * (a : K[X]).natDegree)) E), inferInstance, hX, ?_, ⟨e.symm⟩⟩
    exact fun _ hSU6 _ ⟨e'⟩ => (hSU6 E m _ hcardE hm).false e'
  · let : Field E := hE
    let : Fintype E := hEt
    have hX : LieFactorData ℓ (Matrix.SpecialLinearGroup (Fin m) E) := by
      have := hSL E m hm2 (fun _ => h4)
      rwa [hcharE] at this
    refine ⟨Matrix.SpecialLinearGroup (Fin m) E, inferInstance, hX, ?_, ⟨e.symm⟩⟩
    rintro hA6 - hℓ3 ⟨e'⟩
    obtain ⟨-, h9⟩ := hA6 E m hm2 ⟨e'⟩
    exact hℓ3 (hcharE.symm.trans (ringChar_eq_three_of_card_eq_nine h9))

end Factor

section Assembly

variable {ℓ f n : ℕ} {K : Type} [Field K] {h : UnitaryFieldData ℓ f K}

private theorem exists_surjective_specialBlock (hq : 2 ≤ ℓ ^ f)
    {x : LinearMap.GeneralLinearGroup K (Fin n → K)}
    (H : UnitaryPrimaryData h.bar (idForm h n) x)
    (a : {a : primaryFactors (x : Module.End K (Fin n → K)) // IsGoodBlock h x a})
    (T : Subgroup (primeFormP h (idGram K n)))
    (haT : T = ((specialBlock (idForm h n) x (a.1 : K[X])).comap (toLinSU h n)).map
      (QuotientGroup.mk' (normOneScalars h (gramSU h (idGram K n)) n))) :
    ∃ g : ↥(specialBlock (idForm h n) x (a.1 : K[X])) →* ↥T,
      Function.Surjective g ∧
        g.ker ≤ Subgroup.center ↥(specialBlock (idForm h n) x (a.1 : K[X])) := by
  classical
  have := h.finite
  have : Finite ↥(gramSU h (idGram K n)) := inferInstance
  have hSle : specialBlock (idForm h n) x (a.1 : K[X]) ≤ (toLinSU h n).range := fun g hg =>
    mem_range_toLinSU (specialBlock_le_sesqSpecialUnitaryGroup_of_good H hq a.1 a.2 hg)
  let F : Subgroup ↥(gramSU h (idGram K n)) :=
    (specialBlock (idForm h n) x (a.1 : K[X])).comap (toLinSU h n)
  have hFmap : F.map (toLinSU h n) = specialBlock (idForm h n) x (a.1 : K[X]) :=
    Subgroup.map_comap_eq_self hSle
  let ε : ↥(specialBlock (idForm h n) x (a.1 : K[X])) ≃* ↥F :=
    ((Subgroup.equivMapOfInjective F (toLinSU h n) toLinSU_injective).trans
      (MulEquiv.subgroupCongr hFmap)).symm
  let π := QuotientGroup.mk' (normOneScalars h (gramSU h (idGram K n)) n)
  subst haT
  refine ⟨(π.subgroupMap F).comp ε.toMonoidHom,
    (MonoidHom.subgroupMap_surjective π F).comp ε.surjective, ?_⟩
  intro u hu
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at hu
  have h1 : π (ε u : ↥(gramSU h (idGram K n))) = 1 := congrArg Subtype.val hu
  have h2 : ((ε u : ↥F) : ↥(gramSU h (idGram K n))) ∈
      normOneScalars h (gramSU h (idGram K n)) n := (QuotientGroup.eq_one_iff _).1 h1
  have h3 := normOneScalars_le_center h _ n h2
  rw [Subgroup.mem_center_iff]
  intro w
  apply ε.injective
  rw [map_mul, map_mul]
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul]
  exact Subgroup.mem_center_iff.1 h3 _

theorem exists_field_factor_of_component_primeFormConjHom {p : ℕ} (hp : p.Prime)
    (hpℓ : p ≠ ℓ) (A : primeFormUnitary h (idGram K n)) {c : Kˣ}
    (hA : (A : GL (Fin n) K) ^ p = Matrix.GeneralLinearGroup.scalar (Fin n) c)
    (T : Subgroup (primeFormP h (idGram K n)))
    (hT : IsComponentOf T (fixSubgroup (primeFormConjHom h (idGram K n) A))) :
    ∃ d : ℕ, 1 ≤ d ∧
      ((∃ (F : Type) (_ : Field F) (_ : Fintype F), ringChar F = ℓ ∧
          Fintype.card F = ℓ ^ (f * d) ∧ 4 ≤ Fintype.card F ∧
          ∃ g : Matrix.SpecialLinearGroup (Fin 2) F →* ↥T, Function.Surjective g ∧
            g.ker ≤ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) ∨
        (∃ (E : Type) (_ : Field E) (_ : Fintype E) (m : ℕ), ringChar E = ℓ ∧
          Fintype.card E = (ℓ ^ (f * d)) ^ 2 ∧ 3 ≤ m ∧ (m, ℓ ^ (f * d)) ≠ (3, 2) ∧
          ∃ g : ↥(StatedSU m (ℓ ^ (f * d)) E) →* ↥T, Function.Surjective g ∧
            g.ker ≤ Subgroup.center ↥(StatedSU m (ℓ ^ (f * d)) E)) ∨
        (∃ (E : Type) (_ : Field E) (_ : Fintype E) (m : ℕ), ringChar E = ℓ ∧
          Fintype.card E = ℓ ^ (2 * (f * d)) ∧ 2 ≤ m ∧ 4 ≤ Fintype.card E ∧
          ∃ g : Matrix.SpecialLinearGroup (Fin m) E →* ↥T, Function.Surjective g ∧
            g.ker ≤ Subgroup.center (Matrix.SpecialLinearGroup (Fin m) E))) := by
  classical
  have := h.finite
  have hq : 2 ≤ ℓ ^ f := by
    have := Nat.one_lt_pow (by have := h.one_le; omega : f ≠ 0) h.prime.one_lt
    omega
  have H := primaryData_toLin' h A.2 hp hpℓ hA
  obtain ⟨a, ha⟩ := exists_good_primaryFactor_of_component hq A rfl H T hT
  obtain ⟨g, hg, hker⟩ := exists_surjective_specialBlock hq H a T ha
  have : Finite (LinearMap.GeneralLinearGroup K (Fin n → K)) := Dickson.Sec6.Up34Chev2.finite_gl_of_unitaryFieldData h
  have : Finite ↥(specialBlock (idForm h n)
    (Matrix.GeneralLinearGroup.toLin (A : GL (Fin n) K)) (a.1 : K[X])) := inferInstance
  have hd : 1 ≤ (a.1 : K[X]).natDegree :=
    Irreducible.natDegree_pos (irreducible_of_mem_primaryFactors a.1.2)
  refine ⟨(a.1 : K[X]).natDegree, hd, ?_⟩
  rcases exists_field_factor_of_good hq H a.1 a.2 with
      ⟨F, hF, hFt, hcharF, hcardF, h4, ⟨e⟩⟩ |
      ⟨E, hE, hEt, m, hcharE, hcardE, hm, hne, ⟨e⟩⟩ |
      ⟨E, hE, hEt, m, hcharE, hcardE, hm2, h4, ⟨e⟩⟩
  · let : Field F := hF
    let : Fintype F := hFt
    refine Or.inl ⟨F, hF, hFt, hcharF, hcardF, h4, g.comp e.symm.toMonoidHom,
      hg.comp e.symm.surjective, ?_⟩
    rw [← MonoidHom.comap_ker]
    exact (Subgroup.comap_mono hker).trans
      (Subgroup.comap_center_le_center (f := e.symm.toMonoidHom) e.symm.injective)
  · let : Field E := hE
    let : Fintype E := hEt
    refine Or.inr (Or.inl ⟨E, hE, hEt, m, hcharE, hcardE, hm, hne,
      g.comp e.symm.toMonoidHom, hg.comp e.symm.surjective, ?_⟩)
    rw [← MonoidHom.comap_ker]
    exact (Subgroup.comap_mono hker).trans
      (Subgroup.comap_center_le_center (f := e.symm.toMonoidHom) e.symm.injective)
  · let : Field E := hE
    let : Fintype E := hEt
    refine Or.inr (Or.inr ⟨E, hE, hEt, m, hcharE, hcardE, hm2, h4,
      g.comp e.symm.toMonoidHom, hg.comp e.symm.surjective, ?_⟩)
    rw [← MonoidHom.comap_ker]
    exact (Subgroup.comap_mono hker).trans
      (Subgroup.comap_center_le_center (f := e.symm.toMonoidHom) e.symm.injective)

theorem exists_lieFactor_of_component_primeFormConjHom (hSL : SLFactorFacts)
    (hSU : SUFactorFacts) {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (A : primeFormUnitary h (idGram K n)) {c : Kˣ}
    (hA : (A : GL (Fin n) K) ^ p = Matrix.GeneralLinearGroup.scalar (Fin n) c)
    (T : Subgroup (primeFormP h (idGram K n)))
    (hT : IsComponentOf T (fixSubgroup (primeFormConjHom h (idGram K n) A))) :
    ∃ (X : Type) (_ : Group X) (_ : Finite X), LieFactorData ℓ X ∧
      (SLAltSixFacts → SUAltSixFacts → ℓ ≠ 3 →
        ¬ Nonempty ((X ⧸ Subgroup.center X) ≃* alternatingGroup (Fin 6))) ∧
      ∃ g : X →* ↥T, Function.Surjective g ∧ g.ker ≤ Subgroup.center X := by
  classical
  have := h.finite
  have hq : 2 ≤ ℓ ^ f := by
    have := Nat.one_lt_pow (by have := h.one_le; omega : f ≠ 0) h.prime.one_lt
    omega
  have H := primaryData_toLin' h A.2 hp hpℓ hA
  obtain ⟨a, ha⟩ := exists_good_primaryFactor_of_component hq A rfl H T hT
  obtain ⟨X, _, hX, hnA6, ⟨e⟩⟩ := exists_lieFactor_of_good hSL hSU hq H a.1 a.2
  obtain ⟨g, hg, hker⟩ := exists_surjective_specialBlock hq H a T ha
  have : Finite (LinearMap.GeneralLinearGroup K (Fin n → K)) := Dickson.Sec6.Up34Chev2.finite_gl_of_unitaryFieldData h
  have : Finite ↥(specialBlock (idForm h n)
    (Matrix.GeneralLinearGroup.toLin (A : GL (Fin n) K)) (a.1 : K[X])) := inferInstance
  refine ⟨X, inferInstance, Finite.of_equiv _ e.symm.toEquiv, hX, hnA6,
    g.comp e.toMonoidHom, hg.comp e.surjective, ?_⟩
  rw [← MonoidHom.comap_ker]
  exact (Subgroup.comap_mono hker).trans
    (Subgroup.comap_center_le_center (f := e.toMonoidHom) e.injective)

end Assembly

end Helpers

theorem lieCompExport_primeFormConjHom (hSL : SLFactorFacts) (hA6 : SLAltSixFacts)
    (hSU : SUFactorFacts) (hSU6 : SUAltSixFacts) {ℓ f n : ℕ} {K : Type} [Field K]
    (h : UnitaryFieldData ℓ f K) (hℓ : ℓ ≠ 3) (A : primeFormUnitary h (idGram K n)) {c : Kˣ}
    (hA : (A : GL (Fin n) K) ^ 3 = Matrix.GeneralLinearGroup.scalar (Fin n) c) :
    LieCompExport ℓ (primeFormConjHom h (idGram K n) A) := by
  refine ⟨LieSemisimple.perfectInLayer_primeFormConjHom h Nat.prime_three (Ne.symm hℓ) A hA,
    fun T hT => ?_, fun ⟨T, hT, ⟨a⟩⟩ => ?_⟩
  · obtain ⟨X, _, _, hX, -, g, hg, hker⟩ := exists_lieFactor_of_component_primeFormConjHom hSL hSU
      Nat.prime_three (Ne.symm hℓ) A hA T hT
    exact ⟨X, inferInstance, inferInstance, hX, g, hg, hker⟩
  · exfalso
    obtain ⟨X, _, _, hX, hnA6, g, hg, hker⟩ := exists_lieFactor_of_component_primeFormConjHom hSL
      hSU Nat.prime_three (Ne.symm hℓ) A hA T hT
    obtain ⟨e⟩ := nonempty_centralQuotient_mulEquiv hX.perfect g hg hker
    exact hnA6 hA6 hSU6 hℓ ⟨e.trans a⟩

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
