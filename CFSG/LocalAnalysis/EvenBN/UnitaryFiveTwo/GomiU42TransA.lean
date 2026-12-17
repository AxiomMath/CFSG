module

public import CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.GomiU42Transport
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo

open Subgroup

variable {G : Type} [Group G] {Bs : Subgroup G} {e t : G} {J₀ : Subgroup G}

theorem lieModel_subgroupOf_PSU (hJ : J₀ ≤ Bs) (h : CFSG.Blueprint.LieModel ↥J₀ .PSU 4 2 1) :
    CFSG.Blueprint.LieModel ↥(J₀.subgroupOf Bs) .PSU 4 2 1 :=
  lieModel_of_mulEquiv_classical (Subgroup.subgroupOfEquivOfLe hJ) (by decide) h

theorem inf_e_subgroupOf (he : e ∈ Bs) (_hJ : J₀ ≤ Bs) (h : zpowers e ⊓ J₀ = ⊥) :
    zpowers (⟨e, he⟩ : ↥Bs) ⊓ J₀.subgroupOf Bs = ⊥ := by
  rw [gomiTA_zpowers_subgroupOf he, ← inf_subgroupOf_eq, h, Subgroup.bot_subgroupOf]

theorem centralizer_eq_subgroupOf (he : e ∈ Bs) (ht : t ∈ Bs) (hJ : J₀ ≤ Bs)
    (h : Bs ⊓ centralizer ({t} : Set G) = zpowers t ⊔ (zpowers e ⊔ J₀)) :
    centralizer ({(⟨t, ht⟩ : ↥Bs)} : Set ↥Bs) =
      zpowers (⟨t, ht⟩ : ↥Bs) ⊔ (zpowers (⟨e, he⟩ : ↥Bs) ⊔ J₀.subgroupOf Bs) := by
  rw [centralizer_singleton_subgroupOf ht,
    ← Subgroup.inf_subgroupOf_left (centralizer ({t} : Set G)) Bs, h,
    Subgroup.subgroupOf_sup (Subgroup.zpowers_le.2 ht) (sup_le (Subgroup.zpowers_le.2 he) hJ),
    Subgroup.subgroupOf_sup (Subgroup.zpowers_le.2 he) hJ, gomiTA_zpowers_subgroupOf ht,
    gomiTA_zpowers_subgroupOf he]

theorem inf_t_subgroupOf (he : e ∈ Bs) (ht : t ∈ Bs) (hJ : J₀ ≤ Bs)
    (h : zpowers t ⊓ (zpowers e ⊔ J₀) = ⊥) :
    zpowers (⟨t, ht⟩ : ↥Bs) ⊓ (zpowers (⟨e, he⟩ : ↥Bs) ⊔ J₀.subgroupOf Bs) = ⊥ := by
  rw [gomiTA_zpowers_subgroupOf ht, gomiTA_zpowers_subgroupOf he,
    ← Subgroup.subgroupOf_sup (Subgroup.zpowers_le.2 he) hJ, ← inf_subgroupOf_eq, h,
    Subgroup.bot_subgroupOf]

theorem le_centralizer_subgroupOf (ht : t ∈ Bs) (h : J₀ ≤ centralizer ({t} : Set G)) :
    J₀.subgroupOf Bs ≤ centralizer ({(⟨t, ht⟩ : ↥Bs)} : Set ↥Bs) := by
  rw [centralizer_singleton_subgroupOf ht]
  exact Subgroup.subgroupOf_mono Bs h

end CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo
