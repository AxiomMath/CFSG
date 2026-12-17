module

public import CFSG.Quasithin.EmptyFaithful.S1421QA17GenMap
public import CFSG.LocalAnalysis.QuasithinUnique.GammaFamiliesBasic
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin

open CFSG.QuasithinUnique

namespace S1421QA17

theorem outerInvolutionData_of_concrete {Y A : Type} [Group Y] [Group A] [Finite A]
    (φ : Y ≃* A) {T₀ J : Subgroup A} (hT₀ : IsSylowTwoOf T₀ ⊤) (hJ : J.Normal)
    (hJi : J.index = 2) (hdata : OuterInvolutionData T₀ J) {T N : Subgroup Y}
    (hT : IsSylowTwoOf T ⊤) (hN : ⁅N, N⁆ = N) : OuterInvolutionData T N := by
  obtain ⟨c, -, hc⟩ := hT₀.exists_conj (H13.F431.U42.isSylowTwoOf_top_map' φ hT)
  have hJc : J.map (MulAut.conj c).toMonoidHom = J := Subgroup.normal_iff_map_conj_eq.mp hJ c
  have h1 : OuterInvolutionData (T.map φ.toMonoidHom) J := by
    have h := OuterInvolutionData.map (MulAut.conj c) hdata
    rwa [← hc, hJc] at h
  have hNJ : N.map φ.toMonoidHom ≤ J := by
    refine cbo_perfect_le_of_index_two hJi ?_
    rw [← Subgroup.map_commutator, hN]
  have h2 := OuterInvolutionData.map φ.symm (OuterInvolutionData.mono h1 hNJ)
  rwa [map_symm_map_mulEquiv, map_symm_map_mulEquiv] at h2

end S1421QA17

end CFSG.Quasithin
