module

public import CFSG.CGT.Foote82.T66.Steps
public import CFSG.CGT.Foote82.T66.Cited
public import CFSG.CGT.Foote82.T66.Overgroup
public import CFSG.CGT.Foote82.T66.Inherit
import CFSG.LocalAnalysis.ComponentClassification.RankTwoClassicalAS76aProofOMinusFacts
import CFSG.LocalAnalysis.GLTheoremB.I2810.AltDegree
import CFSG.LocalAnalysis.GLTheoremB.MovingAround.Proofs.Lemma129j
import CFSG.Quasithin.Background.G11Basic
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Shared.LocalAnalysis.ComponentClassification.RankTwoClassicalAS76aProofOMinusFacts
import CFSG.Shared.LocalAnalysis.GLTheoremB.MovingAround.Proofs.Lemma129j
import CFSG.Shared.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Alternating_2
import CFSG.Shared.RankThree.PartTwo.Sec19.SimsTheoremCOmegaBridge

public section

namespace CFSG.CGT.Foote82

open CFSG.Open CFSG.Quasithin.G11

namespace Climb66Aux

open scoped commutatorElement

section Groups

variable {Γ : Type*} [Group Γ]

end Groups

section Linear

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

end Linear

section Modules

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
private theorem eq_one_of_odd {L L₀ : Subgroup (GLV V)} {W₀ W₁ : Submodule (ZMod 2) V}
    (hLL₀ : L ≤ L₀) (hL₀ : Open.IsQuasisimple ↥L₀) (hperf : ⁅L, L⁆ = L) (hLne : L ≠ ⊥)
    (hirr : HasIrrTildeV L) (hW₁ : Invariant L W₁) (hLW : ∃ l ∈ L, ∃ w ∈ W₁, l w - w ∉ W₀)
    {y : GLV V} (hyL₀ : y ∈ L₀) (hyc : ∀ x ∈ L₀, y * x = x * y)
    (hy₁ : ∀ w ∈ W₁, y w ∈ W₁) (hyW : ∀ w ∈ W₁, y w - w ∈ W₀) (hodd : Odd (orderOf y)) :
    y = 1 := by
  let U : Submodule (ZMod 2) V := LinearMap.range ((y : V →ₗ[ZMod 2] V) - LinearMap.id)
  have hmemU : ∀ u : V, y u - u ∈ U := fun u => ⟨u, by simp⟩
  have hcomm : ∀ x ∈ L₀, ∀ v : V, x (y v) = y (x v) := fun x hx v => by
    have := congrArg (fun g : GLV V => g v) (hyc x hx)
    simp only [mul_apply_eq_comp] at this
    exact this.symm
  have hUinv : Invariant L₀ U := by
    rintro x hx _ ⟨v, rfl⟩
    refine ⟨x v, ?_⟩
    simp [hcomm x hx v]
  rcases trivial_or_commSpace_le_inh hperf hirr (hUinv.mono hLL₀) with htriv | hle
  · have hyU := CaseIClimbAux.trivial_of_trivial hLL₀ hL₀ hperf hLne hUinv htriv y hyL₀
    have hy2 : y ^ 2 = 1 := by
      ext v
      have h := hyU _ (hmemU v)
      rw [map_sub] at h
      rw [pow_two, mul_apply_eq_comp, FunLike.coe_one_eq_id, id]
      have e1 : y (y v) = (y v + y v) - v := by rw [sub_eq_iff_eq_add.1 h]; abel
      rw [e1, add_self_V, zero_sub]
      exact neg_eq_iff_add_eq_zero.2 (add_self_V v)
    have hdvd : orderOf y ∣ 2 := orderOf_dvd_of_pow_eq_one hy2
    have h1 : orderOf y = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h | h
      · exact h
      · rw [h] at hodd; exact absurd hodd (by decide)
    exact orderOf_eq_one_iff.1 h1
  · exfalso
    obtain ⟨l, hl, w, hw, hlw⟩ := hLW
    obtain ⟨u, hu⟩ := hle (sub_mem_commSpace hl (Submodule.mem_top : w ∈ ⊤))
    have hu' : y u - u = l w - w := by simpa using hu
    have h2 : y u - u ∈ W₁ := by rw [hu']; exact W₁.sub_mem (hW₁ l hl w hw) hw
    exact hlw (hu' ▸ CaseIClimbAux.mem_of_sub_mem hy₁ hyW hodd u h2)

omit [Finite V] in
private theorem tilde_sect {L L₀ H : Subgroup (GLV V)} {W₀ W₁ : Submodule (ZMod 2) V}
    (hLL₀ : L ≤ L₀) (hL₀H : L₀ ≤ H) (hnorm : ∀ h ∈ H, ∀ x ∈ L₀, h * x * h⁻¹ ∈ L₀)
    (hL₀ : Open.IsQuasisimple ↥L₀) (hperf : ⁅L, L⁆ = L) (hLne : L ≠ ⊥) (hirr : HasIrrTildeV L)
    (h₀ : Invariant H W₀) (h₁ : Invariant H W₁) (hirrW : IrrSec H W₀ W₁)
    (hLW : ∃ l ∈ L, ∃ w ∈ W₁, l w - w ∉ W₀) :
    HasIrrTildeV L₀ ∧ commSpace L₀ ⊤ ≤ W₁ ∧
      (∀ u ∈ commSpace L₀ ⊤, u ∈ W₀ ↔ u ∈ fixedSpace L₀) ∧
      (∀ w ∈ W₁, ∃ u ∈ commSpace L₀ ⊤, w - u ∈ W₀) := by
  obtain ⟨hperf₀, -⟩ := CaseIClimbAux.perfect_ne_bot hL₀
  have hL₀L₀ : ∀ x ∈ L₀, ∀ y ∈ L₀, x * y * x⁻¹ ∈ L₀ := fun x hx y hy =>
    L₀.mul_mem (L₀.mul_mem hx hy) (L₀.inv_mem hx)
  have hUinv : Invariant L₀ (commSpace L₀ ⊤) := invariant_commSpace hL₀L₀ (invariant_top L₀)
  have hW₀L₀ : Invariant L₀ W₀ := h₀.mono hL₀H
  have hW₁L₀ : Invariant L₀ W₁ := h₁.mono hL₀H
  have hW01 : W₀ ≤ W₁ := hirrW.1.le
  have hirr₀ : HasIrrTildeV L₀ := by
    refine ⟨lt_of_le_of_ne inf_le_right fun heq => ?_, fun J hJ hJ1 hJ2 => ?_⟩
    · have hU : commSpace L₀ ⊤ ≤ fixedSpace L₀ := heq.ge.trans inf_le_left
      have h' : commSpace L ⊤ ≤ tildeVBot L :=
        le_inf ((commSpace_mono hLL₀ le_rfl).trans (hU.trans (fixedSpace_anti hLL₀))) le_rfl
      exact lt_irrefl _ (lt_of_lt_of_le hirr.1 h')
    · rcases trivial_or_commSpace_le_inh hperf hirr (hJ.mono hLL₀) with ht | hle
      · left
        exact le_antisymm (fun j hj =>
          ⟨fun x hx => CaseIClimbAux.trivial_of_trivial hLL₀ hL₀ hperf hLne hJ ht x hx j hj, hJ2 hj⟩) hJ1
      · right
        exact le_antisymm hJ2 (CaseIClimbAux.commSpace_le_of_le hLL₀ hL₀ hperf hLne hJ hle)
  obtain ⟨l₀, hl₀, w₀, hw₀, hlw₀⟩ := hLW
  have hL₀W : ¬ ∀ x ∈ L₀, ∀ w ∈ W₁, x w - w ∈ W₀ := fun h => hlw₀ (h l₀ (hLL₀ hl₀) w₀ hw₀)
  have hJ1 : commSpace L₀ W₁ ⊔ W₀ = W₁ := by
    have hinv : Invariant H (commSpace L₀ W₁ ⊔ W₀) := (invariant_commSpace hnorm h₁).sup h₀
    rcases hirrW.2 _ hinv le_sup_right (sup_le (commSpace_le_of_invariant hW₁L₀) hW01) with h | h
    · exfalso
      exact hL₀W fun x hx w hw => h.le (le_sup_left (a := commSpace L₀ W₁) (b := W₀)
        (sub_mem_commSpace hx hw))
    · exact h
  have hJ2 : ∀ w ∈ W₁, (∀ x ∈ L₀, x w - w ∈ W₀) → w ∈ W₀ := by
    let J : Submodule (ZMod 2) V :=
      { carrier := {w | w ∈ W₁ ∧ ∀ x ∈ L₀, x w - w ∈ W₀}
        add_mem' := fun {a b} ha hb => ⟨W₁.add_mem ha.1 hb.1, fun x hx => by
          rw [map_add, show x a + x b - (a + b) = (x a - a) + (x b - b) by abel]
          exact W₀.add_mem (ha.2 x hx) (hb.2 x hx)⟩
        zero_mem' := ⟨W₁.zero_mem, fun x _ => by simp⟩
        smul_mem' := fun c a ha => ⟨W₁.smul_mem c ha.1, fun x hx => by
          rw [map_smul, ← smul_sub]
          exact W₀.smul_mem c (ha.2 x hx)⟩ }
    have hJinv : Invariant H J := by
      intro h hh w hw
      refine ⟨h₁ h hh w hw.1, fun x hx => ?_⟩
      have e : x (h w) - h w = h ((h⁻¹ * x * h) w - w) := by
        simp only [mul_apply_eq_comp, map_sub]
        simp
      rw [e]
      have hx' : h⁻¹ * x * h ∈ L₀ := by
        have := hnorm h⁻¹ (H.inv_mem hh) x hx
        simpa using this
      exact h₀ h hh _ (hw.2 _ hx')
    have hW₀J : W₀ ≤ J := fun w hw => ⟨hW01 hw, fun x hx => W₀.sub_mem (hW₀L₀ x hx w hw) hw⟩
    rcases hirrW.2 J hJinv hW₀J (fun w hw => hw.1) with h | h
    · intro w hw hfix
      have hwJ : w ∈ J := ⟨hw, hfix⟩
      rwa [h] at hwJ
    · exfalso
      exact hL₀W fun x hx w hw => (h.ge hw).2 x hx
  have hUW₁ : commSpace L₀ ⊤ ≤ W₁ := by
    rcases trivial_or_commSpace_le_inh hperf₀ hirr₀ (hUinv.inf hW₁L₀) with ht | hle
    · exfalso
      apply hL₀W
      intro x hx w hw
      have hw' : w ∈ commSpace L₀ W₁ ⊔ W₀ := by rw [hJ1]; exact hw
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hw'
      have hc' : x c = c :=
        ht x hx c ⟨commSpace_mono le_rfl le_top hc, commSpace_le_of_invariant hW₁L₀ hc⟩
      rw [map_add, hc', show c + x d - (c + d) = x d - d by abel]
      exact W₀.sub_mem (hW₀L₀ x hx d hd) hd
    · exact hle.trans inf_le_right
  have hUW₀ : ∀ u ∈ commSpace L₀ ⊤, u ∈ W₀ → u ∈ fixedSpace L₀ := by
    rcases trivial_or_commSpace_le_inh hperf₀ hirr₀ (hUinv.inf hW₀L₀) with ht | hle
    · exact fun u hu hu0 x hx => ht x hx u ⟨hu, hu0⟩
    · exfalso
      have h1 : commSpace L₀ W₁ ≤ W₀ :=
        (commSpace_mono le_rfl le_top).trans (hle.trans inf_le_right)
      have h2 : W₁ ≤ W₀ := by rw [← hJ1]; exact sup_le h1 le_rfl
      exact lt_irrefl _ (lt_of_lt_of_le hirrW.1 h2)
  refine ⟨hirr₀, hUW₁, fun u hu => ⟨hUW₀ u hu, fun hfix => hJ2 u (hUW₁ hu) fun x hx => ?_⟩,
    fun w hw => ?_⟩
  · rw [hfix x hx, sub_self]
    exact W₀.zero_mem
  · have hw' : w ∈ commSpace L₀ W₁ ⊔ W₀ := by rw [hJ1]; exact hw
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hw'
    exact ⟨c, commSpace_mono le_rfl le_top hc, by simpa using hd⟩

end Modules

section Config

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

private theorem conf_G₀ {G S L L₀ : Subgroup (GLV V)} {r : GLV V} (h : Extremal G S L)
    (hrG : r ∈ G) (hr2 : orderOf r = 2) (hLL₀ : L ≤ L₀)
    (hL₀comp : IsComponentOf L₀ (G ⊓ Subgroup.centralizer ({r} : Set (GLV V))))
    (hirr₀ : HasIrrTildeV L₀) (hfmod : IsFPrimeModule L₀) :
    Conf66 (layerIn G ⊔ Subgroup.zpowers r) (Subgroup.zpowers r) L₀ := by
  have hzG : Subgroup.zpowers r ≤ G := (Subgroup.zpowers_le).2 hrG
  have hp : IsPGroup 2 ↥(Subgroup.zpowers r) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hr2, pow_one])
  have hC := CaseIClimbAux.centralizer_zpowers' r
  have hs6 : Setup6 G (Subgroup.zpowers r) L₀ := ⟨hzG, hp, hC ▸ hL₀comp, hirr₀⟩
  have hL₀E : L₀ ≤ layerIn G := hs6.le_layerIn
  have hG₀G : layerIn G ⊔ Subgroup.zpowers r ≤ G := sup_le (Subgroup.map_subtype_le _) hzG
  have hL₀G₀ : L₀ ≤ layerIn G ⊔ Subgroup.zpowers r := hL₀E.trans le_sup_left
  refine ⟨CFSG.ComponentClassification.CatalogueKProper.of_injective h.kProper
    (Subgroup.inclusion hG₀G) (Subgroup.inclusion_injective hG₀G), ?_, hfmod⟩
  refine ⟨⟨le_sup_right, hp, ?_, hirr₀⟩, h.setup.isIrr_of_layerIn_le le_sup_left, ?_⟩
  · rw [hC]
    have hle : (layerIn G ⊔ Subgroup.zpowers r) ⊓ Subgroup.centralizer ({r} : Set (GLV V)) ≤
        G ⊓ Subgroup.centralizer ({r} : Set (GLV V)) := inf_le_inf_right _ hG₀G
    have hL₀le : L₀ ≤ (layerIn G ⊔ Subgroup.zpowers r) ⊓
        Subgroup.centralizer ({r} : Set (GLV V)) := le_inf hL₀G₀ (hL₀comp.1.trans inf_le_right)
    refine ⟨hL₀le, ?_, hL₀comp.2.2⟩
    have := hL₀comp.2.1.inf_of_le hle
    rwa [inf_eq_left.2 hL₀le] at this
  · refine le_antisymm (sup_le_sup_right ?_ _) (sup_le (CaseIClimbAux.normalClosure_le_of_le' le_rfl hL₀G₀)
      le_sup_right)
    calc layerIn G = normalClosure (layerIn G) L := h.setup.normalClosure_layerIn.symm
      _ ≤ normalClosure (layerIn G ⊔ Subgroup.zpowers r) L₀ := CaseIClimbAux.normalClosure_mono' le_sup_left hLL₀

private theorem concl_of_le {G S L G₀ S₀ L₀ : Subgroup (GLV V)} (h : Extremal G S L)
    (hG₀G : G₀ ≤ G) (hlt : Nat.card L < Nat.card L₀) (hc : Conf66 G₀ S₀ L₀)
    (hf : FaithfulTildeV L₀) : Concl66 G₀ L₀ := by
  rcases eq_or_lt_of_le hG₀G with heq | hlt'
  · exact h.max V G₀ S₀ L₀ (heq ▸ rfl) hlt hc hf
  · exact h.min V G₀ S₀ L₀ (Subgroup.card_lt_of_lt hlt') hc hf

private theorem false_of_eq_sup {G S L L₀ : Subgroup (GLV V)} {r : GLV V} (h : Extremal G S L)
    (hrG : r ∈ G) (hr2 : orderOf r = 2)
    (hL₀C : L₀ ≤ Subgroup.centralizer ({r} : Set (GLV V)))
    (heq : L₀ = layerIn G ⊔ Subgroup.zpowers r) : False := by
  refine not_mem_of_orderOf_two hr2 h.setup.odd_card_centralizer_layerIn
    ⟨hrG, Subgroup.mem_centralizer_iff.2 fun g hg => ?_⟩
  have hg' : g ∈ L₀ := by
    rw [heq]
    exact (le_sup_left : layerIn G ≤ layerIn G ⊔ Subgroup.zpowers r) hg
  exact Subgroup.mem_centralizer_singleton_iff.1 (hL₀C hg')

private instance instFiniteSectClimb (W₀ W₁ : Submodule (ZMod 2) V) : Finite (Sect W₀ W₁) :=
  Module.finite_of_finite (ZMod 2)

end Config

end Climb66Aux

open scoped commutatorElement in
open Climb66Aux in
theorem climb66 (hSA : SchurAltLift) (hSU : SchurU42Lift) : Climb66 := by
  intro V _ _ _ G S L R r h hR hRG hcomp hrR hrC hr2
  have h' : Extremal G R L := h.of_isComponentOf hR hRG hcomp
  have hs : Setup6 G R L := h'.setup.toSetup6
  have hrG : r ∈ G := hRG hrR
  set H₀ : Subgroup (GLV V) := G ⊓ Subgroup.centralizer ({r} : Set (GLV V)) with hH₀def
  have hH₀G : H₀ ≤ G := inf_le_left
  have hLH₀ : L ≤ H₀ := fun x hx => ⟨(hcomp.1 hx).1, Subgroup.mem_centralizer_singleton_iff.2
    (Subgroup.mem_centralizer_iff.1 (hcomp.1 hx).2 r hrR).symm⟩
  have hRH₀ : R ≤ H₀ := fun x hx => ⟨hRG hx, Subgroup.mem_centralizer_singleton_iff.2
    (Subgroup.mem_centralizer_iff.1 hrC x hx)⟩
  have hLR : L ⊔ R ≤ H₀ := sup_le hLH₀ hRH₀
  set L₀ : Subgroup (GLV V) := normalClosure (layerIn H₀) L with hL₀def
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (GLV V), H = L₀ ⊔ R := ⟨_, rfl⟩
  have hLL₀ : L ≤ L₀ := le_normalClosure _ _
  have hL₀H : L₀ ≤ H := by rw [hH]; exact le_sup_left
  have hLH : L ≤ H := hLL₀.trans hL₀H
  have hL₀H₀ : L₀ ≤ H₀ := CaseIClimbAux.normalClosure_le_of_le' (Subgroup.map_subtype_le _) hLH₀
  have hHH₀ : H ≤ H₀ := by rw [hH]; exact sup_le hL₀H₀ hRH₀
  obtain ⟨hLperf, hLne⟩ := CaseIClimbAux.perfect_ne_bot hcomp.2.2
  obtain ⟨W₀, W₁, h₀, h₁, hirr, hnt⟩ := exists_irrSec_nontrivial_of_perfect hLH hLperf hLne
  obtain ⟨hconf, hfaith, hinj⟩ :=
    h'.toConf66.conf66_sect h'.faithful hs hH₀G hLR hH h₀ h₁ hirr hnt
  obtain ⟨-, hmapE, hcent⟩ := lemma63 hs hH₀G hLR hH h₀ h₁ hirr hnt
  have hEH : layerIn H = L₀ := layerIn_eq_normalClosure hs hH₀G hLR hH
  rw [hEH] at hmapE hcent
  set φH := sectHom H h₀ h₁ with hφH
  set Hb := φH.range with hHb
  set Lb := (L.subgroupOf H).map φH with hLb
  set Rb := (R.subgroupOf H).map φH with hRb
  have hLW : ∃ l ∈ L, ∃ w ∈ W₁, l w - w ∉ W₀ := by
    obtain ⟨l, hl1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hLne
    by_contra hcon
    push Not at hcon
    apply hl1
    have h1 := hinj ⟨l, hLH l.2⟩ l.2 ((Lemma63.sectHom_eq_one_iff h₀ h₁ _).2 (hcon l l.2))
    exact Subtype.ext (congrArg (fun x : ↥H => (x : GLV V)) h1)
  have eLb : ↥L ≃* ↥Lb := by
    refine (Subgroup.subgroupOfEquivOfLe hLH).symm.trans
      (MulEquiv.ofBijective (φH.subgroupMap (L.subgroupOf H))
        ⟨?_, φH.subgroupMap_surjective _⟩)
    rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : φH x = 1 := congrArg Subtype.val hx
    exact Subtype.ext (hinj x x.2 h1)
  have hH₀ne : H₀ ≠ G := by
    intro heq
    refine not_mem_of_orderOf_two hr2 h.setup.odd_card_center
      ⟨hrG, Subgroup.mem_centralizer_iff.2 fun g hg => ?_⟩
    have hg' : g ∈ H₀ := by rw [heq]; exact hg
    exact Subgroup.mem_centralizer_singleton_iff.1 hg'.2
  have hcard : Nat.card Hb < Nat.card G :=
    calc Nat.card Hb ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos (Subgroup.card_range_dvd φH)
      _ ≤ Nat.card H₀ := Subgroup.card_le_of_le hHH₀
      _ < Nat.card G := Subgroup.card_lt_of_lt (lt_of_le_of_ne hH₀G hH₀ne)
  have hconcl : Concl66 Hb Lb := h.min _ Hb Rb Lb hcard hconf hfaith
  have hsb : Setup6Irr Hb Rb Lb := hconf.setup
  have hLbE : Lb ≤ layerIn Hb := hsb.toSetup6.le_layerIn
  have hLbq : Open.IsQuasisimple ↥Lb := hsb.component.2.2
  have hq : CFSG.IsQuasisimple ↥(layerIn Hb) := by
    rcases hconcl with h1 | ⟨n, k, hn, hk, -, φ, -, -⟩ | ⟨-, φ, -, -⟩
    · have he : layerIn Hb = Lb := le_antisymm ((Subgroup.map_subtype_le _).trans h1.ge) hLbE
      rw [he]
      exact Quasithin.B1Red.isQuasisimple_of_open hLbq
    · exact Quasithin.B1Red.isQuasisimple_of_open (Open.IsQuasisimple.of_mulEquiv φ (LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen.isQuasisimple_alternatingGroup (by omega)))
    · exact Quasithin.B1Red.isQuasisimple_of_open (Open.IsQuasisimple.of_mulEquiv φ BranchB.isQuasisimple_omegaMinusTwo_two)
  have hL₀comp : IsComponentOf L₀ H₀ :=
    isComponentOf_normalClosure hs hH₀G hLR hH h₀ h₁ hirr hnt hq
  by_cases hL₀L : L₀ = L
  · rw [← hL₀L]
    exact hL₀comp
  exfalso
  have hL₀q : Open.IsQuasisimple ↥L₀ := hL₀comp.2.2
  obtain ⟨hL₀perf, -⟩ := CaseIClimbAux.perfect_ne_bot hL₀q
  have hL₀top : ⁅(⊤ : Subgroup ↥L₀), ⊤⁆ = ⊤ := hL₀q.1
  have hLlt : Nat.card L < Nat.card L₀ :=
    Subgroup.card_lt_of_lt (lt_of_le_of_ne hLL₀ (Ne.symm hL₀L))
  have hL₀norm : ∀ x ∈ H, ∀ y ∈ L₀, x * y * x⁻¹ ∈ L₀ := by
    intro x hx y hy
    rw [← hEH] at hy ⊢
    exact (Subgroup.mem_normalizer_iff.1 (burnsideA315y_le_normalizer_map (CFSG.layer ↥H) hx) y).1 hy
  have hτmem : ∀ x : ↥L₀, φH (Subgroup.inclusion hL₀H x) ∈ layerIn Hb := fun x => by
    rw [← hmapE]
    exact ⟨Subgroup.inclusion hL₀H x, x.2, rfl⟩
  set τ : ↥L₀ →* ↥(layerIn Hb) :=
    (φH.comp (Subgroup.inclusion hL₀H)).codRestrict _ hτmem with hτdef
  have hτapply : ∀ x : ↥L₀,
      ((τ x : ↥(layerIn Hb)) : GLV (Sect W₀ W₁)) = φH (Subgroup.inclusion hL₀H x) :=
    fun x => rfl
  have hτsurj : Function.Surjective τ := by
    rintro ⟨e, he⟩
    rw [← hmapE] at he
    obtain ⟨y, hy, rfl⟩ := he
    exact ⟨⟨y, hy⟩, Subtype.ext rfl⟩
  have hτker : ∀ x : ↥L₀, τ x = 1 ↔ φH (Subgroup.inclusion hL₀H x) = 1 := fun x => by
    rw [← hτapply]
    exact ⟨fun h1 => by rw [h1]; rfl, fun h1 => Subtype.ext h1⟩
  have hτcent : τ.ker ≤ Subgroup.center ↥L₀ := by
    intro x hx
    have h2 := hcent (Subgroup.inclusion hL₀H x) x.2 ((hτker x).1 hx)
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext (Subgroup.mem_centralizer_iff.1 h2 g g.2)
  have hτ2 : IsPGroup 2 ↥τ.ker := by
    intro g
    set y : GLV V := ((g : ↥L₀) : GLV V) with hy
    have hgL₀ : y ∈ L₀ := (g : ↥L₀).2
    obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos y).ne'
    refine ⟨a, ?_⟩
    have hgker : φH (Subgroup.inclusion hL₀H (g : ↥L₀)) = 1 := (hτker _).1 g.2
    have hzord : orderOf (y ^ 2 ^ a) = b := by
      rw [orderOf_pow_of_dvd (by positivity) (hab ▸ dvd_mul_right _ _), hab,
        Nat.mul_div_cancel_left _ (by positivity)]
    have hz1 : y ^ 2 ^ a = 1 := by
      refine eq_one_of_odd hLL₀ hL₀q hLperf hLne hs.irrTilde (h₁.mono hLH) hLW
        (L₀.pow_mem hgL₀ _) (fun x hx => ?_) (fun w hw => h₁ _ (H.pow_mem (hL₀H hgL₀) _) w hw)
        (fun w hw => ?_) (hzord ▸ hb)
      · have hc : y * x = x * y := (congrArg Subtype.val
          (Subgroup.mem_center_iff.1 (hτcent g.2) ⟨x, hx⟩)).symm
        exact (Commute.pow_left hc _).eq
      · have hz : (⟨y ^ 2 ^ a, H.pow_mem (hL₀H hgL₀) _⟩ : ↥H) =
            (Subgroup.inclusion hL₀H (g : ↥L₀)) ^ 2 ^ a := Subtype.ext (by simp [hy])
        have h1 : φH ⟨y ^ 2 ^ a, H.pow_mem (hL₀H hgL₀) _⟩ = 1 := by
          rw [hz, map_pow, hgker, one_pow]
        exact (Lemma63.sectHom_eq_one_iff h₀ h₁ _).1 h1 w hw
    apply Subtype.ext
    apply Subtype.ext
    simpa [hy] using hz1
  have hLmap : (L.subgroupOf L₀).map τ = Lb.subgroupOf (layerIn Hb) := by
    ext e
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Subgroup.inclusion hL₀H x, hx, rfl⟩
    · intro he
      obtain ⟨y, hy, hye⟩ := he
      refine ⟨⟨y, hLL₀ hy⟩, hy, Subtype.ext ?_⟩
      rw [hτapply]
      exact hye
  have hLτ : ∀ x ∈ L.subgroupOf L₀, τ x = 1 → x = 1 := by
    intro x hx h1
    have h2 := hinj (Subgroup.inclusion hL₀H x) hx ((hτker x).1 h1)
    exact Subtype.ext (congrArg (fun x : ↥H => (x : GLV V)) h2)
  obtain ⟨hirr₀, hUW₁, hUW₀, hsurjW⟩ :=
    tilde_sect hLL₀ hL₀H hL₀norm hL₀q hLperf hLne hs.irrTilde h₀ h₁ hirr hLW
  have hG₀G : layerIn G ⊔ Subgroup.zpowers r ≤ G :=
    sup_le (Subgroup.map_subtype_le _) ((Subgroup.zpowers_le).2 hrG)
  have hL₀C : L₀ ≤ Subgroup.centralizer ({r} : Set (GLV V)) := hL₀comp.1.trans inf_le_right
  rcases hconcl with h1 | ⟨n, k, hn, hk, ⟨eL⟩, φ, ψ, hφψ⟩ | ⟨⟨eL⟩, φ, ψ, hφψ⟩
  ·
    apply hL₀L
    refine le_antisymm ?_ hLL₀
    have hdec : ∀ a ∈ L₀, ∃ l ∈ L, ∃ z ∈ L₀, a = l * z ∧ ∀ w ∈ L₀, z * w = w * z := by
      intro a ha
      have hmem : φH (Subgroup.inclusion hL₀H ⟨a, ha⟩) ∈ Lb := by
        rw [h1]
        exact ⟨_, rfl⟩
      obtain ⟨l, hl, hle⟩ := hmem
      set z : ↥H := l⁻¹ * Subgroup.inclusion hL₀H ⟨a, ha⟩ with hz
      have hz1 : φH z = 1 := by rw [hz, map_mul, map_inv, hle, inv_mul_cancel]
      have hzL₀ : (z : GLV V) ∈ L₀ := L₀.mul_mem (L₀.inv_mem (hLL₀ hl)) ha
      have hzc := hcent z hzL₀ hz1
      refine ⟨(l : GLV V), hl, (z : GLV V), hzL₀, ?_,
        fun w hw => (Subgroup.mem_centralizer_iff.1 hzc w hw).symm⟩
      simp [hz]
    rw [← hL₀perf, Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨l₁, hl₁, z₁, hz₁, rfl, hc₁⟩ := hdec a ha
    obtain ⟨l₂, hl₂, z₂, hz₂, rfl, hc₂⟩ := hdec b hb
    have e1 : z₁ * (l₂ * z₂) = (l₂ * z₂) * z₁ := hc₁ _ (L₀.mul_mem (hLL₀ hl₂) hz₂)
    have e2 : z₂ * l₁⁻¹ = l₁⁻¹ * z₂ := hc₂ _ (L₀.inv_mem (hLL₀ hl₁))
    have e : ⁅l₁ * z₁, l₂ * z₂⁆ = ⁅l₁, l₂⁆ := by
      rw [commutatorElement_def, commutatorElement_def]
      calc l₁ * z₁ * (l₂ * z₂) * (l₁ * z₁)⁻¹ * (l₂ * z₂)⁻¹
          = l₁ * (z₁ * (l₂ * z₂)) * z₁⁻¹ * l₁⁻¹ * z₂⁻¹ * l₂⁻¹ := by group
        _ = l₁ * ((l₂ * z₂) * z₁) * z₁⁻¹ * l₁⁻¹ * z₂⁻¹ * l₂⁻¹ := by rw [e1]
        _ = l₁ * l₂ * (z₂ * l₁⁻¹) * z₂⁻¹ * l₂⁻¹ := by group
        _ = l₁ * l₂ * (l₁⁻¹ * z₂) * z₂⁻¹ * l₂⁻¹ := by rw [e2]
        _ = l₁ * l₂ * l₁⁻¹ * l₂⁻¹ := by group
    rw [e, ← hLperf]
    exact Subgroup.commutator_mem_commutator hl₁ hl₂
  ·
    have hM8 : 8 ≤ (n + 2 * k) := by omega
    set φ' : ↥(layerIn Hb) →* Equiv.Perm (Fin (n + 2 * k)) :=
      (alternatingGroup (Fin (n + 2 * k))).subtype.comp φ.toMonoidHom with hφ'
    have hφ'inj : Function.Injective φ' := Subtype.val_injective.comp φ.injective
    set π : ↥L₀ →* Equiv.Perm (Fin (n + 2 * k)) := φ'.comp τ with hπ
    have hπker : π.ker = τ.ker := by
      ext x
      simp only [MonoidHom.mem_ker, hπ, MonoidHom.comp_apply]
      exact ⟨fun h2 => hφ'inj (h2.trans (map_one φ').symm), fun h2 => by rw [h2, map_one]⟩
    have hπrange : π.range = alternatingGroup (Fin (n + 2 * k)) := by
      ext σ
      constructor
      · rintro ⟨x, rfl⟩
        exact (φ (τ x)).2
      · intro hσ
        obtain ⟨x, hx⟩ := hτsurj (φ.symm ⟨σ, hσ⟩)
        exact ⟨x, by simp [hπ, hφ', hx]⟩
    obtain ⟨F, hF5, hF⟩ := CaseIClimbAux.exists_altOn (by omega) φ (Subgroup.map_subtype_le _)
      (burnsideA315y_le_normalizer_map (CFSG.layer ↥Hb)) hsb.isPGroup hsb.S_le hsb.component hLbE
    have hπL : (L.subgroupOf L₀).map π = altOn F := by
      rw [hπ, ← Subgroup.map_map, hLmap, hF]
    have hLinj : ∀ x ∈ L.subgroupOf L₀, π x = 1 → x = 1 := fun x hx hπx =>
      hLτ x hx (by rw [← MonoidHom.mem_ker, ← hπker]; exact hπx)
    have hker : π.ker = ⊥ := hSA ↥L₀ (n + 2 * k) hM8 π hπrange hL₀top (hπker ▸ hτcent) (hπker ▸ hτ2)
      (L.subgroupOf L₀) F (by omega) hπL hLinj
    have hτinj : Function.Injective τ := (MonoidHom.ker_eq_bot_iff τ).1 (hπker ▸ hker)
    have hτker1 : ∀ x : ↥L₀, φH (Subgroup.inclusion hL₀H x) = 1 → x = 1 := fun x hx =>
      hτinj (((hτker x).2 hx).trans (map_one τ).symm)
    have eL₀ : ↥L₀ ≃* alternatingGroup (Fin (n + 2 * k)) :=
      (MulEquiv.ofBijective τ ⟨hτinj, hτsurj⟩).trans φ
    have hcardL₀ : Nat.card ↥L₀ = (n + 2 * k).factorial / 2 :=
      (Nat.card_congr eL₀.toEquiv).trans (card_altGroup (by omega))
    have hfaith₀ : FaithfulTildeV L₀ := CaseIClimbAux.faithfulTildeV_of_sect hL₀H h₀ h₁ hUW₀ hsurjW hτker1
    have hfmod₀ : IsFPrimeModule L₀ := Or.inl ⟨n + 2 * k, by omega,
      CaseIClimbAux.tildeVWitness_of_sect hL₀H h₀ h₁ hUW₁ hUW₀ hsurjW _ (φ.toMonoidHom.comp τ)
        (φ.surjective.comp hτsurj) ψ.toAddMonoidHom ψ.bijective
        (fun ℓ q x hx => hφψ (τ ℓ) q x hx)⟩
    have hconf₀ := conf_G₀ h hrG hr2 hLL₀ hL₀comp hirr₀ hfmod₀
    rcases concl_of_le h hG₀G hLlt hconf₀ hfaith₀ with h1 | ⟨n', k', hn', hk', ⟨eL₀'⟩, hheart'⟩ |
      ⟨⟨e6⟩, -⟩
    · exact false_of_eq_sup h hrG hr2 hL₀C h1
    ·
      have hn'M : n' = (n + 2 * k) := by
        have h1 : n'.factorial / 2 = (n + 2 * k).factorial / 2 := by
          rw [← card_altGroup (by omega), ← hcardL₀]
          exact (Nat.card_congr eL₀'.toEquiv).symm
        have h2 : n'.factorial = (n + 2 * k).factorial :=
          (Nat.div_left_inj (Nat.dvd_factorial (by norm_num) (by omega))
            (Nat.dvd_factorial (by norm_num) (by omega))).1 h1
        exact (Nat.factorial_inj (by omega)).1 h2
      apply h.not_concl
      refine Or.inr (Or.inl ⟨n, k + k', hn, by omega, ⟨eLb.trans eL⟩, ?_⟩)
      have hE : layerIn (layerIn G ⊔ Subgroup.zpowers r) = layerIn G :=
        h.setup.layerIn_eq_of_le le_sup_left hG₀G
      rw [hE] at hheart'
      have e : n + 2 * (k + k') = n' + 2 * k' := by omega
      rw [e]
      exact hheart'
    ·
      have h360 : Nat.card ↥L₀ = Nat.factorial 6 / 2 :=
        (Nat.card_congr e6.toEquiv).trans (card_altGroup (by norm_num))
      have h8 : Nat.factorial 8 ≤ (n + 2 * k).factorial := Nat.factorial_le hM8
      have h8' : Nat.factorial 8 = 40320 := by decide
      have h6' : Nat.factorial 6 = 720 := by decide
      omega
  ·
    set π : ↥L₀ →* ↥(CFSG.RankThree.PartTwo.omegaMinusTwo 2) := φ.toMonoidHom.comp τ with hπ
    have hπker : π.ker = τ.ker := by
      ext x
      simp only [MonoidHom.mem_ker, hπ, MonoidHom.comp_apply]
      exact ⟨fun h2 => φ.injective (h2.trans (map_one φ).symm), fun h2 => by rw [h2, map_one]⟩
    have hπsurj : Function.Surjective π := φ.surjective.comp hτsurj
    have hLπ : Nonempty (↥((L.subgroupOf L₀).map π) ≃* alternatingGroup (Fin 6)) := by
      rw [hπ, ← Subgroup.map_map, hLmap]
      exact ⟨((Lb.subgroupOf (layerIn Hb)).equivMapOfInjective φ.toMonoidHom φ.injective).symm.trans
        ((Subgroup.subgroupOfEquivOfLe hLbE).trans eL)⟩
    have hLinj : ∀ x ∈ L.subgroupOf L₀, π x = 1 → x = 1 := fun x hx hπx =>
      hLτ x hx (by rw [← MonoidHom.mem_ker, ← hπker]; exact hπx)
    have hker : π.ker = ⊥ := hSU ↥L₀ π hπsurj hL₀top (hπker ▸ hτcent) (hπker ▸ hτ2)
      (L.subgroupOf L₀) hLπ hLinj
    have hτinj : Function.Injective τ := (MonoidHom.ker_eq_bot_iff τ).1 (hπker ▸ hker)
    have hτker1 : ∀ x : ↥L₀, φH (Subgroup.inclusion hL₀H x) = 1 → x = 1 := fun x hx =>
      hτinj (((hτker x).2 hx).trans (map_one τ).symm)
    have eL₀ : ↥L₀ ≃* ↥(CFSG.RankThree.PartTwo.omegaMinusTwo 2) :=
      (MulEquiv.ofBijective τ ⟨hτinj, hτsurj⟩).trans φ
    have hcardL₀ : Nat.card ↥L₀ = 25920 := (Nat.card_congr eL₀.toEquiv).trans MC2.card_omegaMinusTwo_two
    have hcardL : Nat.card ↥L = 360 :=
      (Nat.card_congr (eLb.trans eL).toEquiv).trans (by rw [card_altGroup (by norm_num)]; decide)
    have hfaith₀ : FaithfulTildeV L₀ := CaseIClimbAux.faithfulTildeV_of_sect hL₀H h₀ h₁ hUW₀ hsurjW hτker1
    have hfmod₀ : IsFPrimeModule L₀ := Or.inr (Or.inr (Or.inr (Or.inl
      (CaseIClimbAux.tildeVWitness_of_sect hL₀H h₀ h₁ hUW₁ hUW₀ hsurjW _ (φ.toMonoidHom.comp τ)
        (φ.surjective.comp hτsurj) ψ.toAddEquiv.toAddMonoidHom ψ.bijective
        (fun ℓ q => hφψ (τ ℓ) q)))))
    have hconf₀ := conf_G₀ h hrG hr2 hLL₀ hL₀comp hirr₀ hfmod₀
    rcases concl_of_le h hG₀G hLlt hconf₀ hfaith₀ with h1 | ⟨n', k', hn', hk', ⟨eL₀'⟩, -⟩ |
      ⟨⟨e6⟩, -⟩
    · exact false_of_eq_sup h hrG hr2 hL₀C h1
    ·
      have h1 : n'.factorial / 2 = 25920 := by
        rw [← card_altGroup (by omega), ← hcardL₀]
        exact (Nat.card_congr eL₀'.toEquiv).symm
      exact CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.AltDegree.factorial_div_two_ne
        (by omega) h1
    ·
      have h360 : Nat.card ↥L₀ = 360 :=
        (Nat.card_congr e6.toEquiv).trans (by rw [card_altGroup (by norm_num)]; decide)
      omega

end CFSG.CGT.Foote82
