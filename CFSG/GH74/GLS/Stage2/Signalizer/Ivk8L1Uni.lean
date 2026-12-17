module

public import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8L1Norm
public import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8L1Swap

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L1

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

section Uni

variable {A : Type} [Group A] [Finite A]

end Uni

theorem cellAbs_of_uniform {F : (Y : Type) → [Group Y] → Prop}
    (hrank : ∀ (Y : Type) [Group Y] [Finite Y], F Y →
      ∀ E : Subgroup (MulAut Y), IsElementaryAbelian 2 ↥E → Nat.card ↥E ≤ 8)
    (hfour : ∀ (Y : Type) [Group Y] [Finite Y], F Y → ∃ U : Subgroup Y, IVK.IsFourSubgroup U)
    (hcard : ∀ (Y : Type) [Group Y] [Finite Y], F Y → ¬ (Nat.card Y) ^ 2 ∣ Nat.factorial 11) :
    CellAbs F := by
  intro A _ _ zb Sb Vb J hfr hJ _ hY
  exfalso
  by_cases hsw : Sb ≤ normalizer (J : Set A)
  · obtain ⟨E, hE, hE16⟩ := exists_elemAbelian_aut_of_normalizes hfr hJ hsw
    have := hrank _ hY E hE
    omega
  · obtain ⟨s, -, hsN⟩ := Set.not_subset.mp hsw
    have hs : cs s J ≠ J := fun h => hsN (cs_eq_iff_mem_normalizer.mp h)
    by_cases hZ : center ↥J = ⊥
    · obtain ⟨U, hUJ, hU⟩ := exists_four_le_of_quot hZ (hfour _ hY)
      exact hs (hfr.comp_unique_of_four hJ hUJ hU _ (isComponent_cs hJ s))
    · exact hcard _ hY (swap_card_sq hfr hJ hZ hsw)

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L1
