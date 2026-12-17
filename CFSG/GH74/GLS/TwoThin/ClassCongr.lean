module

public import CFSG.GH74.Conclusion
public import CFSG.GH74.GLS.Classes
public import CFSG.GroupTheory.LocalCores.Components

public section

namespace CFSG.GH74.GLS.TwoThin

open Subgroup Blueprint Assembly.LowTwoRank

variable {K K' : Type} [Group K] [Group K']

theorem hasL2Model_of_mulEquiv {P : ℕ → Prop} (e : K ≃* K') (h : HasL2Model K P) :
    HasL2Model K' P := by
  obtain ⟨p, f, hp, hf, hP, hL⟩ := h
  exact ⟨p, f, hp, hf, hP, LieModel.of_mulEquiv e hL⟩

theorem hasSL2Model_of_mulEquiv {P : ℕ → Prop} (e : K ≃* K') (h : HasSL2Model K P) :
    HasSL2Model K' P := by
  obtain ⟨F, hF, hfin, hP, ⟨e'⟩⟩ := h
  exact ⟨F, hF, hfin, hP, ⟨e.symm.trans e'⟩⟩

theorem isL34Quotient_of_mulEquiv (e : K ≃* K') (h : IsL34Quotient K) : IsL34Quotient K' :=
  LieModel.of_mulEquiv
    (QuotientGroup.congr (center K) (center K') e (Subgroup.map_center_eq e)) h

theorem inT2_of_mulEquiv (e : K ≃* K') (h : InT2 K) : InT2 K' := by
  obtain ⟨hq, h⟩ := h
  refine ⟨CFSG.LocalCores.isQuasisimple_of_mulEquiv e hq, ?_⟩
  rcases h with h | h | h | ⟨n, hn7, hn11, h⟩ | ⟨h, hexp⟩
  · exact Or.inl (hasL2Model_of_mulEquiv e h)
  · exact Or.inr (Or.inl (hasSL2Model_of_mulEquiv e h))
  · exact Or.inr (Or.inr (Or.inl (CFSG.GH74.nonempty_alternating_of_mulEquiv e h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn7, hn11, isDoubleCoverOfAlt_of_mulEquiv e h⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨isL34Quotient_of_mulEquiv e h, ?_⟩)))
    rw [← Monoid.exponent_eq_of_mulEquiv (Subgroup.centerCongr e)]
    exact hexp

theorem inB2_of_mulEquiv (e : K ≃* K') (h : InB2 K) : InB2 K' := by
  refine ⟨inT2_of_mulEquiv e h.1, fun hbot => h.2 ?_⟩
  have h1 : (center K).map (e : K →* K') = ⊥ := by
    rw [Subgroup.map_center_eq e]
    exact hbot
  exact (Subgroup.map_eq_bot_iff_of_injective (center K) e.injective).mp h1

end CFSG.GH74.GLS.TwoThin

end

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.K2
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem comps_commute {H J J' : Subgroup G} (hJ : IsCompIn H J) (hJ' : IsCompIn H J')
    (hne : J ≠ J') : ∀ a ∈ J, ∀ b ∈ J', a * b = b * a := by
  rcases CFSG.LocalCores.distinct_components_commute hJ.2 hJ'.2 with h | h
  · exfalso
    apply hne
    have h1 := Subgroup.subgroupOf_inj.mp h
    rwa [inf_eq_left.mpr hJ.1, inf_eq_left.mpr hJ'.1] at h1
  · intro a ha b hb
    have h1 : ⁅(⟨a, hJ.1 ha⟩ : ↥H), (⟨b, hJ'.1 hb⟩ : ↥H)⁆ ∈
        ⁅J.subgroupOf H, J'.subgroupOf H⁆ :=
      Subgroup.commutator_mem_commutator ha hb
    rw [h, Subgroup.mem_bot] at h1
    have h2 : ⁅a, b⁆ = 1 := congrArg Subtype.val h1
    exact commutatorElement_eq_one_iff_mul_comm.mp h2

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.K2

namespace CFSG.GH74.GLS.IVK.Lifted32.Hyp
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement

end CFSG.GH74.GLS.IVK.Lifted32.Hyp

namespace CFSG.RankThree.PartTwo.Sec4.Ronan431

public theorem _root_.CFSG.GH74.GLS.Stage2.Local.Prop28.isComponent_eq_top_of_isQuasisimple {Q : Type} [Group Q] [Finite Q] (hQ : IsQuasisimple Q)
    {K : Subgroup Q} (hK : IsComponent K) : K = ⊤ := by
  have htop : IsComponent (⊤ : Subgroup Q) :=
    ⟨CFSG.LocalCores.isQuasisimple_of_mulEquiv Subgroup.topEquiv.symm hQ,
      Subgroup.IsSubnormal.top⟩
  rcases CFSG.LocalCores.distinct_components_commute hK htop with h | h
  · exact h
  · exfalso
    have : Group.IsPerfect K := hK.1.1
    have : Nontrivial K := CFSG.LocalCores.isQuasisimple_nontrivial hK.1
    have hle : ⁅K, K⁆ ≤ ⁅K, (⊤ : Subgroup Q)⁆ := Subgroup.commutator_mono le_rfl le_top
    rw [h, le_bot_iff, Subgroup.commutator_eq_self] at hle
    exact (Subgroup.nontrivial_iff_ne_bot K).mp inferInstance hle

end CFSG.RankThree.PartTwo.Sec4.Ronan431

namespace CFSG.GH74.GLS.LU.Local
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem isCompIn_map_conj {X L : Subgroup G} (h : IsCompIn X L) (c : G) :
    IsCompIn (X.map (MulAut.conj c).toMonoidHom) (L.map (MulAut.conj c).toMonoidHom) := by
  obtain ⟨hLX, hcomp⟩ := h
  refine ⟨Subgroup.map_mono hLX, ?_⟩
  let e : ↥X ≃* ↥(X.map (MulAut.conj c).toMonoidHom) := (MulAut.conj c).subgroupMap X
  have hmap : (L.subgroupOf X).map e.toMonoidHom =
      (L.map (MulAut.conj c).toMonoidHom).subgroupOf (X.map (MulAut.conj c).toMonoidHom) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, Subgroup.mem_subgroupOf.mp hw, rfl⟩
    · intro hz
      obtain ⟨k, hk, hkz⟩ := Subgroup.mem_subgroupOf.mp hz
      have hkX : k ∈ X := hLX hk
      exact ⟨⟨k, hkX⟩, Subgroup.mem_subgroupOf.mpr hk, Subtype.ext hkz⟩
  have := CFSG.LocalCores.isComponent_map_mulEquiv e hcomp
  rwa [hmap] at this

end CFSG.GH74.GLS.LU.Local
