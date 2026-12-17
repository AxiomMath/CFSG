module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
public import CFSG.RankThree.Classical.SteinbergBJSymplecticCrossPrimeBlocks

namespace CFSG.StandardType.ClassicalBlocks
open CFSG
open CFSG.Open
open CFSG.StandardType
open CFSG.StandardType.ClassicalPosition
open Matrix
open CFSG.RankThree.Classical
open CFSG.RankThree.PartOne.KCPrimary
open CFSG.RankThree.PartOne.KCUnitary
open Polynomial

public lemma ggJS1_blockDegree_eq_natDegree {K : Type} [Field K] [CharP K 2] {n : ℕ}
    (β : StatedSp n K) (hodd : Odd (orderOf β))
    {a : K[X]} (ha : a ∈ primaryFactors (spEnd β))
    {e : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K}
    (hae : Matrix.toLinAlgEquiv' e = primaryProjection (spEnd β) a) :
    blockDegree (Algebra.adjoin K (Units.val '' ({(β : GL (Fin n ⊕ Fin n) K)} :
      Set (GL (Fin n ⊕ Fin n) K)))) e = a.natDegree := by
  classical
  have : Fact (Irreducible a) := ⟨irreducible_of_mem_primaryFactors ha⟩
  have hsq : Squarefree (minpoly K (spEnd β)) := ggJS1_squarefree_minpoly_spEnd β hodd
  let bm : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := (β : GL (Fin n ⊕ Fin n) K)
  let A : Subalgebra K (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :=
    Algebra.adjoin K (Units.val '' ({(β : GL (Fin n ⊕ Fin n) K)} : Set (GL (Fin n ⊕ Fin n) K)))
  let x : Module.End K (Fin n ⊕ Fin n → K) := spEnd β
  let P : Module.End K (Fin n ⊕ Fin n → K) := primaryProjection x a
  let εa : K[X] := primaryIdempotent x a
  let T : K[X] →ₗ[K] Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
    (LinearMap.mulRight K e).comp (aeval bm).toLinearMap
  have hT : ∀ f : K[X], T f = aeval bm f * e := by
    intro f
    change (LinearMap.mulRight K e) (aeval bm f) = aeval bm f * e
    exact LinearMap.mulRight_apply K e (aeval bm f)
  have hA : A = Algebra.adjoin K ({bm} : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) := by
    change Algebra.adjoin K (Units.val '' ({(β : GL (Fin n ⊕ Fin n) K)} :
      Set (GL (Fin n ⊕ Fin n) K))) = _
    rw [Set.image_singleton]
  have hφβ : Matrix.toLinAlgEquiv' bm = x := by
    rw [ggOmegaBlk_toLinAlgEquiv'_eq_toLin']
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    exact (spEnd_apply β v).symm
  have hTφ : ∀ f : K[X], Matrix.toLinAlgEquiv' (T f) = aeval x f * P := by
    intro f
    rw [hT f, map_mul, hae, ← aeval_algHom_apply, hφβ]
  have hmul_iff : ∀ f : K[X], minpoly K x ∣ f * εa ↔ a ∣ f := by
    intro f
    constructor
    · intro h
      have h1 : a ∣ f * εa := dvd_trans (mem_primaryFactors.mp ha).2.2 h
      have h2 : a ∣ f * (1 - εa) := by
        convert dvd_mul_of_dvd_right (dvd_neg.mpr (primaryIdempotent_spec hsq ha).1) f
          using 1
        ring
      have h3 : a ∣ f * εa + f * (1 - εa) := dvd_add h1 h2
      convert h3 using 1
      ring
    · intro h
      obtain ⟨g, rfl⟩ := h
      rw [show a * g * εa = g * (a * εa) by ring]
      exact dvd_mul_of_dvd_right (primaryIdempotent_spec hsq ha).2.2 g
  have habs : ∀ f : K[X], T f = 0 ↔ a ∣ f := by
    intro f
    constructor
    · intro hf
      have hφ : aeval x f * P = 0 := by
        have h := hTφ f
        rw [hf, map_zero] at h
        exact h.symm
      have hmem : aeval x (f * εa) = 0 := by
        rw [aeval_mul]
        change aeval x f * primaryProjection x a = 0
        exact hφ
      exact (hmul_iff f).1 (minpoly.dvd K x hmem)
    · intro hf
      obtain ⟨g, rfl⟩ := hf
      have hdvd : minpoly K x ∣ (a * g) * εa := by
        rw [show (a * g) * εa = g * (a * εa) by ring]
        exact dvd_mul_of_dvd_right (primaryIdempotent_spec hsq ha).2.2 g
      have hzero : aeval x ((a * g) * εa) = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, map_mul, minpoly.aeval, zero_mul]
      have hφ : aeval x (a * g) * P = 0 := by
        rw [show P = aeval x εa from rfl, ← aeval_mul]
        exact hzero
      apply Matrix.toLinAlgEquiv'.injective
      rw [hTφ (a * g), hφ, map_zero]
  have hker : LinearMap.ker T = (Ideal.span {a}).restrictScalars K := by
    ext f
    rw [LinearMap.mem_ker]
    change T f = 0 ↔ f ∈ Ideal.span {a}
    rw [Ideal.mem_span_singleton]
    exact habs f
  have hrange : LinearMap.range T =
      (Subalgebra.toSubmodule A).map (LinearMap.mulRight K e) := by
    ext y
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨aeval bm f, ?_, ?_⟩
      · rw [hA]
        change aeval bm f ∈ Algebra.adjoin K ({bm} : Set (Matrix (Fin n ⊕ Fin n)
          (Fin n ⊕ Fin n) K))
        rw [Algebra.adjoin_singleton_eq_range_aeval]
        exact ⟨f, rfl⟩
      · rw [hT f]
        exact LinearMap.mulRight_apply K e (aeval bm f)
    · rintro ⟨z, hz, rfl⟩
      rw [hA, Algebra.adjoin_singleton_eq_range_aeval] at hz
      obtain ⟨f, rfl⟩ := hz
      refine ⟨f, ?_⟩
      rw [hT f]
      exact (LinearMap.mulRight_apply K e (aeval bm f)).symm
  have hdeg : blockDegree A e = a.natDegree := by
    show Module.finrank K ((Subalgebra.toSubmodule A).map (LinearMap.mulRight K e)) =
      a.natDegree
    rw [← hrange, ← (LinearMap.quotKerEquivRange T).finrank_eq, hker]
    show Module.finrank K (AdjoinRoot a) = a.natDegree
    exact finrank_adjoinRoot
  exact hdeg

end CFSG.StandardType.ClassicalBlocks
