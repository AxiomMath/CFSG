module

public import CFSG.GH74.E2.ComponentsBasic
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.GH74.GLS.Stage12.Interface
public import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.GH74.GLS.Stage2.Local.Prop28

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Blueprint CFSG.Assembly.LowTwoRank
  CFSG.GH74.GLS.Stage12

variable {G : Type} [Group G]

@[expose] noncomputable def cenConj (x g : G) :
    ↥(centralizer ({x} : Set G)) ≃* ↥(centralizer ({g * x * g⁻¹} : Set G)) :=
  (MulEquiv.subgroupMap (MulAut.conj g) (centralizer ({x} : Set G))).trans
    (MulEquiv.subgroupCongr (map_centralizer_singleton_conj x g))

@[expose] noncomputable def barConj (x g : G) : CentralizerBar x ≃* CentralizerBar (g * x * g⁻¹) :=
  QuotientGroup.congr (pPrimeCore 2 ↥(centralizer ({x} : Set G)))
    (pPrimeCore 2 ↥(centralizer ({g * x * g⁻¹} : Set G))) (cenConj x g)
    (pPrimeCore_map_iso 2 (cenConj x g))

@[expose] def Good (K : Type) [Group K] : Prop := InC2 K ∨ InT2 K

theorem Good.of_mulEquiv {K K' : Type} [Group K] [Group K'] (e : K ≃* K') (h : Good K) : Good K' :=
  h.imp (E2.inC2_of_mulEquiv e) (TwoThin.inT2_of_mulEquiv e)

theorem Good.not_inG2 {K : Type} [Group K] (h : Good K) : ¬ InG2 K := fun hg => by
  rcases h with h | h
  · exact hg.2.1 h
  · exact hg.2.2 h

@[expose] def CompsGood (z : G) : Prop :=
  ∀ K : Subgroup (CentralizerBar z), IsComponent K → Good ↥K

theorem compsGood_conj {z : G} (g : G) (h : CompsGood z) : CompsGood (g * z * g⁻¹) := by
  intro K' hK'
  have hK : IsComponent (K'.map (barConj z g).symm.toMonoidHom) :=
    CFSG.LocalCores.isComponent_map_mulEquiv (barConj z g).symm hK'
  exact (h _ hK).of_mulEquiv
    (K'.equivMapOfInjective (barConj z g).symm.toMonoidHom (barConj z g).symm.injective).symm

theorem compsGood_of_isConj {z x : G} (hzx : IsConj z x) (h : CompsGood z) : CompsGood x := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hzx
  subst hc
  exact compsGood_conj c h

theorem not_l2Meets_inG2_of_reps {z x : G} (hz : CompsGood z) (hx : CompsGood x)
    (hcl : ∀ u : G, orderOf u = 2 → IsConj z u ∨ IsConj x u) : ¬ L2Meets G InG2 := by
  rintro ⟨u, hu, K, hK, hG2⟩
  rcases hcl u hu with h | h
  · exact (compsGood_of_isConj h hz K hK).not_inG2 hG2
  · exact (compsGood_of_isConj h hx K hK).not_inG2 hG2

theorem not_l2Meets_inG2_of_oneClass {z : G} (hz : CompsGood z)
    (hcl : ∀ u : G, orderOf u = 2 → IsConj z u) : ¬ L2Meets G InG2 :=
  not_l2Meets_inG2_of_reps hz hz fun u hu => Or.inl (hcl u hu)

theorem comp_eq_of_le {X : Type} [Group X] [Finite X] {K L : Subgroup X} (hK : IsComponent K)
    (hKL : K ≤ L) (hL : IsQuasisimple ↥L) : K = L := by
  have h2 := isComponent_eq_top_of_isQuasisimple hL (CFSG.LocalCores.component_overgroup hK hKL)
  refine le_antisymm hKL fun x hx => ?_
  have : (⟨x, hx⟩ : L) ∈ K.subgroupOf L := by rw [h2]; trivial
  exact this

end CFSG.GH74.GLS.Stage2.Local.Prop28
