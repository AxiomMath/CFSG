module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec3PocketLemmas
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem sec4FCl_inFStar_of_l43 {X : Subgroup G} (hX : IsQuasisimple X)
    (h : LieModel (X ⧸ oddCore X) .PSL 4 3 1) : InFStar X := by
  refine Or.inl ⟨hX, Or.inl ?_⟩
  exact Or.inr (Or.inl h)

theorem sec4FCl_isComponentIn_pair [Finite G] {t s : G} {L X : Subgroup G}
    (hL : IsComponentIn L (centralizer ({t} : Set G)))
    (hX : IsComponentIn X (L ⊓ centralizer ({s} : Set G))) :
    IsComponentIn X (centralizer ({t, s} : Set G)) := by
  let W := centralizer ({t, s} : Set G)
  let M := L ⊓ centralizer ({s} : Set G)
  have hWCs : W ≤ centralizer ({s} : Set G) := centralizer_pair_le t s
  have hMW : M ≤ W := le_centralizer_pair_clB (inf_le_left.trans hL.le) inf_le_right
  have hXW : X ≤ W := hX.le.trans hMW
  have hMW_eq : M.subgroupOf W = L.subgroupOf W := by
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun h => h.1, fun h => ⟨h, hWCs x.2⟩⟩
  have hLsub : (L.subgroupOf W).IsSubnormal :=
    isSubnormal_inf_subgroupOf hL.2.2 (centralizer_pair_le_left' t s)
  have hMsub : (M.subgroupOf W).IsSubnormal := by
    rw [hMW_eq]
    exact hLsub
  have hXsub : ((X.subgroupOf W).subgroupOf (M.subgroupOf W)).IsSubnormal := by
    have h := hX.2.2.comap (Subgroup.subgroupOfEquivOfLe hMW).toMonoidHom
    convert h using 1
    ext y
    simp [Subgroup.mem_subgroupOf]
  have hsub : (X.subgroupOf W).IsSubnormal :=
    Subgroup.IsSubnormal.trans (Subgroup.subgroupOf_mono W hX.le) hXsub hMsub
  exact isComponentIn_of_subnormal hXW hX.isQuasisimple hsub

theorem sec4FCl_component_le [Finite G] (h36 : Asc82Lemma36) {t s : G} {L L' X : Subgroup G}
    (hS : Sec3SettingLB G t L) (hS' : Sec3SettingLB G s L') (hts : t * s = s * t)
    (hX : IsComponentIn X (L ⊓ centralizer ({s} : Set G))) (hXF : InFStar X) : X ≤ L' := by
  have ht2 : orderOf t = 2 := hS.involution
  have hs2 : orderOf s = 2 := hS'.involution
  have hXp : IsComponentIn X (centralizer ({t, s} : Set G)) :=
    sec4FCl_isComponentIn_pair hS.component hX
  obtain ⟨K, hK, hXle⟩ := hS.lBalance t s ht2 hs2 hts X hXp
  have hKF : InFStar K := hS.a2 t s ht2 hs2 hts X K hXp hK hXle hXF
  have hKL' : K = L' :=
    (h36 G s L' hS' s L' hs2 hS'.component (Or.inl hS'.inF)).2 K hK hKF
  have htcs : t ∈ centralizer ({s} : Set G) := Subgroup.mem_centralizer_singleton_iff.mpr hts
  have hconj : CFSG.conjugate L' t = L' := conjugate_eq_self_of_lemma36 h36 hS' t htcs
  calc X ≤ K ⊔ CFSG.conjugate K t := hXle
    _ = L' := by rw [hKL', hconj, sup_idem]

end CFSG.OddStandard.SmallF3.Omega
