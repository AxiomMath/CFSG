module

public import CFSG.Open.QuasithinDefs
public import CFSG.LocalAnalysis.QuasithinUnique.QTKECore

public section

namespace CFSG.Quasithin

open CFSG.Open

structure quasithinQTFE14Cat (G : Type) [Group G] [Finite G] (T Mc : Subgroup G) : Prop where
  simple : IsSimpleGroup G
  nonabelian : ∃ a b : G, a * b ≠ b * a
  qtke : QuasithinUnique.quasithinIsQTKECat G
  sylow : quasithinIsSylowTwo T
  faithful_empty : ∀ L : Subgroup G, ¬ quasithinIsFaithfulLocal T L
  mc_max : quasithinIsMaxTwoLocal Mc
  t_le_mc : T ≤ Mc
  centralizer_le_mc : Subgroup.centralizer (quasithinOmegaOneCenter T : Set G) ≤ Mc
  mc_unique : ∀ M : Subgroup G, quasithinIsMaxTwoLocal M →
    Subgroup.centralizer (quasithinOmegaOneCenter T : Set G) ≤ M → M = Mc
  two_maximal : ∃ M : Subgroup G, quasithinIsMaxTwoLocal M ∧ T ≤ M ∧ M ≠ Mc

end CFSG.Quasithin

end

namespace CFSG.Quasithin.S14110
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem centralizer_singleton_le_mc {T Mc : Subgroup G} (h : quasithinQTFE14Cat G T Mc) {z : G}
    (hz : z ∈ quasithinOmegaOneCenter T) (hz1 : z ≠ 1) :
    Subgroup.centralizer ({z} : Set G) ≤ Mc := by
  have hzT : z ∈ T := H13.quasithinOmegaOneCenter_le_self T hz
  set P : Subgroup G := Subgroup.zpowers z with hP
  have hPp : IsPGroup 2 P := h.sylow.1.to_le (Subgroup.zpowers_le.mpr hzT)
  have hP1 : P ≠ ⊥ := by
    intro hb
    exact hz1 ((Subgroup.zpowers_eq_bot).mp hb)
  have hCN : Subgroup.centralizer ({z} : Set G) ≤ Subgroup.normalizer (P : Set G) := by
    have : Subgroup.centralizer ({z} : Set G) = Subgroup.centralizer (P : Set G) := by
      rw [hP, Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
    rw [this]
    exact Subgroup.centralizer_le_normalizer _
  obtain ⟨M'', hM'', hNM''⟩ :=
    H13.NQBlock.exists_maxTwoLocal_ge_of_isTwoLocal (L := Subgroup.normalizer (P : Set G)) ⟨P, hP1, hPp, rfl⟩
  have hCZ : Subgroup.centralizer (quasithinOmegaOneCenter T : Set G) ≤ M'' := by
    refine le_trans ?_ (hCN.trans hNM'')
    exact Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hz)
  have hM''eq : M'' = Mc := h.mc_unique M'' hM'' hCZ
  rw [← hM''eq]
  exact hCN.trans hNM''

end CFSG.Quasithin.S14110
