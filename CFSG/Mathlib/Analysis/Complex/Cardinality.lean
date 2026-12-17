module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.NeZero
public import Init.Data.Rat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Analysis.Complex.Cardinality`

Lemmas about notions from `Mathlib.Analysis.Complex.Cardinality` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

theorem complex_galois_aut_pow_on_roots_pf59
    {n e : ℕ} (hn : n ≠ 0) (he : e.Coprime n) :
    ∃ τ : Gal(ℂ/ℚ), ∀ z : ℂ, z ^ n = 1 → τ z = z ^ e := by
  classical
  let : NeZero n := ⟨hn⟩
  have : NeZero (n : ℚ) := ⟨by exact_mod_cast hn⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := by
    dsimp [ζ]
    exact Complex.isPrimitiveRoot_exp n hn
  have hζalg : IsAlgebraic ℚ ζ := by
    refine ⟨Polynomial.cyclotomic n ℚ, Polynomial.cyclotomic_ne_zero n ℚ, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.map_cyclotomic, ← Polynomial.IsRoot.def,
      Polynomial.isRoot_cyclotomic_iff]
    exact hζ
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have hFcyc : IsCyclotomicExtension {n} ℚ F := by
    change IsCyclotomicExtension {n} ℚ F.toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζalg]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  have : IsCyclotomicExtension {n} ℚ F := hFcyc
  have : IsCyclotomicExtension {n} ℚ F.toSubalgebra := by
    change IsCyclotomicExtension {n} ℚ F
    exact hFcyc
  have : NumberField F := IsCyclotomicExtension.numberField {n} ℚ F
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime e he
  let σF : Gal(F/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod n F).symm u
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F ℂ
  let x : s → ℂ := fun a => (a : ℂ)
  have hsx : IsTranscendenceBasis F x := by
    simpa [x] using hs
  let B := Algebra.adjoin F (Set.range x)
  let ae : MvPolynomial s F ≃ₐ[F] B := hsx.1.aevalEquiv
  have hrepr_const (y : F) : ae.symm (algebraMap F B y) = MvPolynomial.C y := by
    apply ae.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (ae.commutes y).symm
  have hmap_const (y : F) :
      (MvPolynomial.mapAlgEquiv (σ := s) (R := ℚ) σF) (MvPolynomial.C y) =
        MvPolynomial.C (σF y) := by
    rw [MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_C]
    rfl
  let baseAut : B ≃+* B :=
    (ae.symm.toRingEquiv.trans
      (MvPolynomial.mapAlgEquiv (σ := s) (R := ℚ) σF).toRingEquiv).trans
        ae.toRingEquiv
  have hbase_const (y : F) :
      baseAut (algebraMap F B y) = algebraMap F B (σF y) := by
    dsimp [baseAut]
    change ae ((MvPolynomial.mapAlgEquiv (σ := s) (R := ℚ) σF)
      (ae.symm (algebraMap F B y))) = algebraMap F B (σF y)
    rw [hrepr_const y]
    rw [hmap_const y]
    exact ae.commutes (σF y)
  have hbase_Q (q : ℚ) :
      baseAut (algebraMap ℚ B q) = algebraMap ℚ B q := by
    have hq : algebraMap ℚ B q = algebraMap F B (algebraMap ℚ F q) := by
      exact (IsScalarTower.algebraMap_apply ℚ F B q).symm
    rw [hq, hbase_const]
    simp
  let baseAlgAut : B ≃ₐ[ℚ] B := AlgEquiv.ofCommutes _ hbase_Q
  have hbaseAlg_const (y : F) :
      baseAlgAut (algebraMap F B y) = algebraMap F B (σF y) := by
    exact hbase_const y
  have hclosure : IsAlgClosure B ℂ := by
    dsimp [B]
    exact IsAlgClosed.isAlgClosure_of_transcendence_basis x hsx
  let τR : ℂ ≃+* ℂ := by
    letI : IsAlgClosure B ℂ := hclosure
    exact IsAlgClosure.equivOfEquiv ℂ ℂ baseAlgAut.toRingEquiv
  have hτR_Q (q : ℚ) : τR (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q := by
    let : IsAlgClosure B ℂ := hclosure
    have hB := IsAlgClosure.equivOfEquiv_algebraMap (L := ℂ) (M := ℂ)
      baseAlgAut.toRingEquiv (algebraMap ℚ B q)
    simp [τR, baseAlgAut] at hB ⊢
  let τ : Gal(ℂ/ℚ) := AlgEquiv.ofCommutes _ hτR_Q
  have hτ_on_F (y : F) : τ (y : ℂ) = (σF y : ℂ) := by
    let : IsAlgClosure B ℂ := hclosure
    have hB := IsAlgClosure.equivOfEquiv_algebraMap (L := ℂ) (M := ℂ)
      baseAlgAut.toRingEquiv (algebraMap F B y)
    change (IsAlgClosure.equivOfEquiv ℂ ℂ baseAlgAut.toRingEquiv)
        (algebraMap B ℂ (algebraMap F B y)) =
      algebraMap B ℂ (baseAlgAut (algebraMap F B y)) at hB
    rw [hbaseAlg_const y] at hB
    simpa [τ, τR, baseAlgAut] using hB
  refine ⟨τ, ?_⟩
  intro z hz
  have hzFmem : z ∈ F := by
    exact IsCyclotomicExtension.mem_of_pow_eq_one F.toSubalgebra
      (S := ({n} : Set ℕ)) (by simp) hn hz
  let zF : F := ⟨z, hzFmem⟩
  have hzFpow : zF ^ n = 1 := by
    ext
    exact hz
  have hσu : IsCyclotomicExtension.Rat.galEquivZMod n F σF = u := by
    exact MulEquiv.apply_symm_apply (IsCyclotomicExtension.Rat.galEquivZMod n F) u
  have hmodeq : ((u : ZMod n).val : ℕ) ≡ e [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    calc
      (((u : ZMod n).val : ℕ) : ZMod n) = (u : ZMod n) := ZMod.natCast_zmod_val _
      _ = e := ZMod.coe_unitOfCoprime e he
  have hpow_eq :
      zF ^ (IsCyclotomicExtension.Rat.galEquivZMod n F σF).val.val = zF ^ e := by
    rw [hσu]
    exact pow_eq_pow_of_modEq hmodeq hzFpow
  have hσFz : σF zF = zF ^ e := by
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq n F σF hzFpow]
    exact hpow_eq
  calc
    τ z = τ (zF : ℂ) := rfl
    _ = (σF zF : ℂ) := hτ_on_F zF
    _ = ((zF ^ e : F) : ℂ) := by rw [hσFz]
    _ = z ^ e := by rfl

end CFSG
