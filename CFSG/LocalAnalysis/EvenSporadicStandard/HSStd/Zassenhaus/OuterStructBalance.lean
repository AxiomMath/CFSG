module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HSStd.Zassenhaus.OuterGood
public import CFSG.LocalAnalysis.EvenSporadicStandard.HSStd.S5SecOdd
public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.FS79Lemma15Guarded
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.LocalAnalysis.ComponentInitial.EmptyLayerCharTwo

public section

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer

open Subgroup Equiv CFSG.EvenSporadicStandard.HSStd CFSG.EvenSporadicStandard
  CFSG.EvenSporadicStandard.Induction CFSG.EvenSporadicStandard.Solomon78

variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {t : G} {S : Subgroup G}
  {z n v s : G}

omit [Finite G] in
theorem mem_centralizer_tv_iff (x : G) :
    x ∈ centralizer ((zpowers t ⊔ zpowers v : Subgroup G) : Set G) ↔
      x * t = t * x ∧ x * v = v * x := by
  constructor
  · intro hx
    rw [mem_centralizer_iff] at hx
    have ht : t ∈ (zpowers t ⊔ zpowers v : Subgroup G) :=
      (show zpowers t ≤ zpowers t ⊔ zpowers v from le_sup_left) (mem_zpowers t)
    have hv : v ∈ (zpowers t ⊔ zpowers v : Subgroup G) :=
      (show zpowers v ≤ zpowers t ⊔ zpowers v from le_sup_right) (mem_zpowers v)
    exact ⟨(hx t ht).symm, (hx v hv).symm⟩
  · rintro ⟨h1, h2⟩
    have hle : (zpowers t ⊔ zpowers v : Subgroup G) ≤ centralizer ({x} : Set G) := by
      refine sup_le ?_ ?_
      · rw [zpowers_le]
        exact mem_centralizer_singleton_iff.2 h1.symm
      · rw [zpowers_le]
        exact mem_centralizer_singleton_iff.2 h2.symm
    rw [mem_centralizer_iff]
    intro y hy
    exact mem_centralizer_singleton_iff.1 (hle hy)

theorem isCompIn_derived_centralizer_tv (h : HSOuterSetup G L t S z n v s) :
    IsCompIn (derivedCentralizerIn L v)
      (centralizer ((zpowers t ⊔ zpowers v : Subgroup G) : Set G)) := by
  have hle : derivedCentralizerIn L v ≤
      centralizer ((zpowers t ⊔ zpowers v : Subgroup G) : Set G) := by
    intro x hx
    refine (mem_centralizer_tv_iff x).2 ⟨?_, ?_⟩
    · exact mem_centralizer_iff.1 h.t_mem x (derivedCentralizerIn_le L v hx)
    · exact mem_centralizer_singleton_iff.1 (derivedCentralizerIn_le_centralizer L v hx)
  have hq : CFSG.IsQuasisimple ↥(derivedCentralizerIn L v) :=
    (CFSG.Foundations.SteinbergCA.quasisimple_iff _).2.2.1.2
      (isQuasisimple_of_equiv_alt8 (derivedCentralizerIn_equiv h.ctx.v_cls).some)
  have hn : ((derivedCentralizerIn L v).subgroupOf
      (centralizer ((zpowers t ⊔ zpowers v : Subgroup G) : Set G))).Normal := by
    refine ⟨fun a ha g => ?_⟩
    rw [mem_subgroupOf] at ha ⊢
    obtain ⟨hgt, hgv⟩ := (mem_centralizer_tv_iff _).1 g.2
    exact conj_mem_derived' h hgt hgv ha
  exact isCompIn_of_normal hle hq hn

theorem derived_le_layerIn (h15 : FS79Lemma15Sec G) (h : HSOuterSetup G L t S z n v s) :
    derivedCentralizerIn L v ≤ layerIn (centralizer ({v} : Set G)) := by
  set V : Subgroup G := zpowers t ⊔ zpowers v with hV
  have ht2 : t * t = 1 := t_sq h
  have hv2 : v * v = 1 := h.ctx.v_sq
  have hVp : IsPGroup 2 V := isPGroup_two_zpowers_sup ht2 hv2 h.t_comm_v
  have hvp : IsPGroup 2 (zpowers v) := isPGroup_zpowers_of_mul_self hv2
  have hO : CFSG.oddCore G = ⊥ := asm_oddCore_eq_bot h.setting.1.simple h.t_two
  have hcomp := isCompIn_derived_centralizer_tv h
  have h2 : CFSG.IsPComponent 2 ((derivedCentralizerIn L v).subgroupOf
      (centralizer (V : Set G))) :=
    GH74.E2.isPComponent_two_of_component hcomp.2
  have hΛ : derivedCentralizerIn L v ≤ twoLayerIn (centralizer (V : Set G)) := by
    have e1 : ((derivedCentralizerIn L v).subgroupOf (centralizer (V : Set G))).map
        (centralizer (V : Set G)).subtype = derivedCentralizerIn L v :=
      map_subgroupOf_eq_of_le hcomp.1
    rw [← e1]
    exact map_mono (le_sSup h2)
  have hkp := h.setting.1.kProper
  obtain ⟨hV1, -⟩ := h15.at hkp V hVp
  obtain ⟨-, hv2'⟩ := h15.at hkp (zpowers v) hvp
  have e3 := hV1 (zpowers v) (le_sup_right : zpowers v ≤ V)
  have e2 := hv2' hO
  have hcz : centralizer ((zpowers v : Subgroup G) : Set G) = centralizer ({v} : Set G) := by
    refine le_antisymm (Subgroup.centralizer_le ?_) (fun g hg => ?_)
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact mem_zpowers x
    · rw [mem_centralizer_singleton_iff] at hg
      rw [mem_centralizer_iff]
      rintro y ⟨k, rfl⟩
      exact ((Commute.zpow_left (show Commute v g from hg.symm) k)).eq
  rw [hcz] at e2 e3
  exact hΛ.trans (e3.trans e2.le)

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.Outer
