module

public import CFSG.Quasithin.Vol2.GoldschmidtF431U42F45Poly
public import CFSG.Quasithin.Vol2.GoldschmidtF431U42F45Lay
import CFSG.Mathlib.Combinatorics.SimpleGraph.Finite

public section

namespace CFSG.Quasithin.H13.F431.U42

open CFSG.Quasithin U42F431 CFSG.Quasithin.H13.F45Ru

theorem zero_mem_lnF_one : (0 : Fin 45) ∈ lnF 1 := by
  have h := p_spec.2.2.1
  have h1 : (1 : ℕ) ∈ (List.range 27).filter (fun k => (lnTab.getD k []).contains 0) := by
    rw [h]
    decide
  have := (List.mem_filter.1 h1).2
  exact List.contains_iff_mem.1 this

theorem valence (v : Vtx) :
    2 ≤ (incGraph.neighborSet v).encard := by
  obtain ⟨g, hg | hg⟩ := cover v
  · rw [← hg, F45Ru.encard_neighborSet_smul]
    refine two_le_encard (w₀ := Sum.inr 0) (w₁ := Sum.inr 1) ?_ ?_ (by simp)
    · rw [adj_inl_inr]
      show (0 : Fin 45) ∈ lnS 0
      rw [lnS_zero]
      exact zero_mem_L0S
    · rw [adj_inl_inr]
      exact zero_mem_lnF_one
  · rw [← hg, F45Ru.encard_neighborSet_smul]
    refine two_le_encard (w₀ := Sum.inl 0) (w₁ := Sum.inl 15) ?_ ?_ (by simp)
    · rw [adj_inr_inl]
      show (0 : Fin 45) ∈ lnS 0
      rw [lnS_zero]
      exact zero_mem_L0S
    · rw [adj_inr_inl]
      show (15 : Fin 45) ∈ lnS 0
      rw [lnS_zero, L0S_eq]
      simp

theorem isGenPolygon_incGraph :
    IsGenPolygon incGraph 4 :=
  isGenPolygon_of_layers (by norm_num) (fun x => x.isRight)
    (fun a b hab => by
      rcases a with p | k <;> rcases b with q | l
      · exact absurd hab (not_adj_inl_inl p q)
      · simp
      · simp
      · exact absurd hab (not_adj_inr_inr k l))
    (layers_of_cover layers_pt layers_ln cover)
    ⟨Sum.inl 0, layFun layPt0 layLn0, Sum.inl ⟨b01, by decide⟩, layers_pt, by decide⟩
    cycV cycV_adj cycV_ne cycV_per valence

end CFSG.Quasithin.H13.F431.U42
