module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.GlobBalance
public import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.H35Comp

public section

namespace CFSG.EvenSporadicStandard.Induction

open Subgroup Relation CFSG.EvenSporadicStandard.Solomon78

variable {H : Type} [Group H]

@[expose] def layerIn (X : Subgroup H) : Subgroup H :=
  sSup {M : Subgroup H | IsCompIn M X}

@[expose] def conjClosure (L S : Subgroup H) : Subgroup H :=
  ⨆ g ∈ S, L.map (MulAut.conj g).toMonoidHom

@[expose] def InLF (K : Subgroup H) : Prop :=
  ∃ t : H, orderOf t = 2 ∧ IsCompIn K (centralizer ({t} : Set H))

@[expose] def LtF (K L : Subgroup H) : Prop :=
  ∃ s t : H, orderOf s = 2 ∧ orderOf t = 2 ∧ s * t = t * s ∧
    IsCompIn K (centralizer ({s} : Set H)) ∧ IsCompIn L (centralizer ({t} : Set H)) ∧
    K ≤ L ⊔ L.map (MulAut.conj s).toMonoidHom

@[expose] def MaximalF (K : Subgroup H) : Prop :=
  InLF K ∧ ∀ L : Subgroup H, TransGen LtF K L → Nonempty (↥K ≃* ↥L)

@[expose] def InL (K : Subgroup H) : Prop :=
  ∃ T : Subgroup H, T ≠ ⊥ ∧ IsPGroup 2 T ∧ IsCompIn K (centralizer (T : Set H))

@[expose] def Lt (K L : Subgroup H) : Prop :=
  ∃ S T : Subgroup H, S ≠ ⊥ ∧ T ≠ ⊥ ∧ IsPGroup 2 S ∧ IsPGroup 2 T ∧ ⁅S, T⁆ ≤ S ⊓ T ∧
    IsCompIn K (centralizer (S : Set H)) ∧ IsCompIn L (centralizer (T : Set H)) ∧
    K ≤ conjClosure L S

@[expose] def Maximal (K : Subgroup H) : Prop :=
  InL K ∧ ∀ L : Subgroup H, TransGen Lt K L → Nonempty ((↥K ⧸ center ↥K) ≃* (↥L ⧸ center ↥L))

theorem InLF.isQuasisimple {K : Subgroup H} (h : InLF K) : CFSG.IsQuasisimple ↥K := by
  obtain ⟨t, -, ht⟩ := h
  exact ht.isQuasisimple

theorem InL.isQuasisimple {K : Subgroup H} (h : InL K) : CFSG.IsQuasisimple ↥K := by
  obtain ⟨T, -, -, ht⟩ := h
  exact ht.isQuasisimple

end CFSG.EvenSporadicStandard.Induction

end

namespace CFSG.EvenSporadicStandard.Induction.ThmU
open Subgroup
open CFSG.EvenSporadicStandard.Solomon78
open CFSG.EvenSporadicStandard.Induction
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem layerIn_le_normalizer [Finite G] {L X : Subgroup G} (h : IsCompIn L X) :
    layerIn X ≤ normalizer (L : Set G) := by
  refine sSup_le fun K hK => ?_
  by_cases hKL : K = L
  · rw [hKL]
    exact Subgroup.le_normalizer
  · intro x hx
    refine Subgroup.centralizer_le_normalizer (L : Set G)
      (mem_centralizer_iff.2 fun b hb => ?_)
    exact (hK.commute_of_ne h hKL x hx b hb).symm

end CFSG.EvenSporadicStandard.Induction.ThmU

namespace CFSG.EvenSporadicStandard.Induction.ThmU
open Subgroup
open CFSG.EvenSporadicStandard.Solomon78
open CFSG.EvenSporadicStandard.Induction
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem IsCompIn.le_layerIn {M X : Subgroup G} (h : IsCompIn M X) : M ≤ layerIn X :=
  le_sSup h

end CFSG.EvenSporadicStandard.Induction.ThmU

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer
open Subgroup
open CFSG.EvenSporadicStandard
open CFSG.EvenSporadicStandard.Induction
open CFSG.EvenSporadicStandard.Solomon78
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem layerIn_le_map_layer (X : Subgroup G) :
    layerIn X ≤ (CFSG.layer ↥X).map X.subtype := by
  refine sSup_le fun M hM => ?_
  have h1 : (M.subgroupOf X).map X.subtype = M := map_subgroupOf_eq_of_le hM.1
  rw [← h1]
  exact map_mono (CFSG.LocalCores.component_le_layer hM.2)

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer
