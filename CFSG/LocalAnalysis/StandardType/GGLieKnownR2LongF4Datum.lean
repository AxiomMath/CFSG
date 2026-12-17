module

public import CFSG.LieType.Steinberg.Adjoint.Presentation
public import CFSG.LieType.HighestRoot.Defs
public import CFSG.LieType.HighestRoot.RootsBasic
public import CFSG.LocalAnalysis.SeitzReduction.LongRootPairsRoots
public import CFSG.LieType.TitsSimplicity.Unipotent
import CFSG.Shared.Blueprint.Chevalley

public section

namespace CFSG.StandardType.LieKnownR2.Short

open CFSG.Open CFSG.StandardType CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.LieType.CurtisTits CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Adjoint
  CFSG.LieType.HighestRoot CFSG.LieType.TitsSimplicity CFSG.Blueprint.Chevalley
  CFSG.SeitzReduction
open scoped commutatorElement

private theorem eq_highRoot_of_isRoot_maxHeight
    {γ : Fin 4 → ℤ} (hγ : IsRoot .F4 γ) (h : ht (highRoot .F4) ≤ ht γ) :
    γ = highRoot .F4 := by
  obtain ⟨k, hk, rfl⟩ := (RootCertificate.isRoot_iff (Tag.rootCertificate_check .F4)).1 hγ
  have hall : (List.range Tag.F4.rootCertificate.roots.length).all fun k =>
      decide (ht (highRoot .F4) ≤ ht (Tag.F4.rootCertificate.root k) →
        Tag.F4.rootCertificate.root k = highRoot .F4) := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
  exact hall k hk h

theorem isHighestRoot_F4
    (K : Type) [Field K]
    : IsHighestRoot (f4Datum K) (highRoot .F4) := by
  have hrank : 0 < (f4Datum K).rank := by
    have h : (f4Datum K).rank = 4 := rfl
    omega
  obtain ⟨r, hr⟩ :=
    exists_isHighestRoot (f4Datum K) isIrreducible_cartan_F4 rfl hrank
  have hθ : IsRoot .F4 (highRoot .F4) := isRoot_highRoot .F4
  have hθmem : highRoot .F4 ∈ (f4Datum K).roots := mem_adjDatum_roots.2 hθ
  have hEq : r = highRoot .F4 :=
    eq_highRoot_of_isRoot_maxHeight (mem_adjDatum_roots.1 hr.mem_roots)
      (hr.height_le (highRoot .F4) hθmem)
  rwa [hEq] at hr

theorem eq_highRoot_of_maxHeight_F4
    (K : Type) [Field K]
    {γ₀ : Fin (f4Datum K).rank → ℤ} (hγ₀ : γ₀ ∈ (f4Datum K).roots)
    (hmax : ∀ δ ∈ (f4Datum K).roots, ht δ ≤ ht γ₀) : γ₀ = highRoot .F4 := by
  have hθ : IsRoot .F4 (highRoot .F4) := isRoot_highRoot .F4
  exact eq_highRoot_of_isRoot_maxHeight (mem_adjDatum_roots.1 hγ₀)
    (hmax (highRoot .F4) (mem_adjDatum_roots.2 hθ))

end CFSG.StandardType.LieKnownR2.Short
