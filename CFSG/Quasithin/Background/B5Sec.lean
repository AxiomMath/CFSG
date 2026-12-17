module

public import CFSG.LocalAnalysis.ComponentClassification.GeneralizedFitting
import CFSG.Quasithin.EmptyFaithful.S14113bFStar
public import CFSG.Quasithin.Background.B1MoreElevenD
public import CFSG.Quasithin.Background.B4Models
import CFSG.Shared.Open.Defs

public section

namespace CFSG.Quasithin

open CFSG.Open
open scoped commutatorElement

namespace B5

section SecHom

variable {V : Type*} [CommGroup V] {W U : Subgroup V} (X : Subgroup (MulAut V))
  (hXW : X ≤ stabSub W) (hXU : X ≤ stabSub U)

@[expose] def secRho : ↥X →* ↥(stabSub (U.subgroupOf W)) :=
  ((resHom W).comp (Subgroup.inclusion hXW)).codRestrict (stabSub (U.subgroupOf W))
    (fun g => autSub_le_stabSub_subgroupOf hXU (mem_autSub.2 ⟨⟨g, hXW g.2⟩, g.2, rfl⟩))

@[expose] def secHom : ↥X →* MulAut (Sec W U) :=
  (quotHom (U.subgroupOf W)).comp (secRho X hXW hXU)

theorem secHom_mk (g : ↥X) (w : ↥W) :
    secHom X hXW hXU g (QuotientGroup.mk w) = QuotientGroup.mk ⟨(g : MulAut V) (w : V), (hXW g.2 w).2 w.2⟩ :=
  rfl


theorem map_secHom_eq_autSec {L : Subgroup (MulAut V)} (hLX : L ≤ X) :
    (L.subgroupOf X).map (secHom X hXW hXU) = autSec L W U := by
  ext φ
  rw [Subgroup.mem_map, autSec, mem_autQuot]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨secRho X hXW hXU g, ?_, rfl⟩
    exact mem_autSub.2 ⟨⟨g, hXW g.2⟩, hg, rfl⟩
  · rintro ⟨g', hg', rfl⟩
    obtain ⟨g₀, hg₀, hg₀'⟩ := mem_autSub.1 hg'
    refine ⟨⟨g₀, hLX hg₀⟩, hg₀, ?_⟩
    have : secRho X hXW hXU ⟨g₀, hLX hg₀⟩ = g' := by
      apply Subtype.ext
      exact hg₀'
    rw [secHom, MonoidHom.comp_apply, this]

theorem range_secHom : (secHom X hXW hXU).range = autSec X W U := by
  rw [← map_secHom_eq_autSec X hXW hXU (le_refl X), Subgroup.subgroupOf_self, MonoidHom.range_eq_map]

theorem mem_ker_secHom (g : ↥X) :
    g ∈ (secHom X hXW hXU).ker ↔ (g : MulAut V) ∈ centSec W U := by
  rw [MonoidHom.mem_ker, mem_centSec]
  constructor
  · intro h
    refine ⟨hXW g.2, fun w hw => ?_⟩
    have := congrArg (fun φ : MulAut (Sec W U) => φ (QuotientGroup.mk ⟨w, hw⟩)) h
    simp only [secHom_mk, MulAut.one_apply] at this
    have h2 := (mk_eq_mk_iff (U := U.subgroupOf W) _ _).1 this
    rw [Subgroup.mem_subgroupOf] at h2
    simpa using h2
  · rintro ⟨-, h⟩
    refine MulEquiv.ext fun x => ?_
    induction x using QuotientGroup.induction_on with
    | H w =>
      rw [secHom_mk]
      refine (mk_eq_mk_iff (U := U.subgroupOf W) _ _).2 ?_
      rw [Subgroup.mem_subgroupOf]
      simpa using h w w.2


theorem ker_secHom_eq_bot (hfaith : X ⊓ centSec W U = ⊥) : (secHom X hXW hXU).ker = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_ker_secHom] at hg
  have : (g : MulAut V) ∈ X ⊓ centSec W U := ⟨g.2, hg⟩
  rw [hfaith, Subgroup.mem_bot] at this
  exact Subgroup.mem_bot.2 (Subtype.ext this)

@[expose] noncomputable def secEquiv (hfaith : X ⊓ centSec W U = ⊥) : ↥X ≃* ↥(autSec X W U) :=
  (MonoidHom.ofInjective (f := secHom X hXW hXU)
    ((MonoidHom.ker_eq_bot_iff _).1 (ker_secHom_eq_bot X hXW hXU hfaith))).trans
    (MulEquiv.subgroupCongr (range_secHom X hXW hXU))

theorem secEquiv_apply (hfaith : X ⊓ centSec W U = ⊥) (g : ↥X) :
    (((secEquiv X hXW hXU hfaith g : ↥(autSec X W U)) : MulAut (Sec W U))) = secHom X hXW hXU g :=
  rfl

end SecHom

section GenFitting

end GenFitting

section GenFittingSec

variable {V : Type*} [CommGroup V] {W U : Subgroup V}

theorem genFitting_autSec {M L : Subgroup (MulAut V)} (hLM : L ≤ M) (hMW : M ≤ stabSub W)
    (hMU : M ≤ stabSub U) (hfaith : M ⊓ centSec W U = ⊥) (hF : quasithinGenFitting M = L) :
    quasithinGenFitting (autSec M W U) = autSec L W U := by
  set e := secEquiv M hMW hMU hfaith with he
  have h1 : (CFSG.ComponentClassification.GeneralizedFitting.subgroup ↥M).map M.subtype = L := by
    rw [← quasithinGenFitting_eq_map_subtype, hF]
  have h2 : CFSG.ComponentClassification.GeneralizedFitting.subgroup ↥M = L.subgroupOf M := by
    rw [← h1]
    exact (Subgroup.comap_map_eq_self_of_injective M.subtype_injective _).symm
  rw [quasithinGenFitting_eq_map_subtype, ← genFitting_map_equiv e, h2, Subgroup.map_map]
  have h3 : (autSec M W U).subtype.comp e.toMonoidHom = secHom M hMW hMU := by
    ext g
    rfl
  rw [h3]
  exact map_secHom_eq_autSec M hMW hMU hLM

end GenFittingSec

section Transport

variable {V : Type} [CommGroup V] [Finite V] {W U : Subgroup V} {L : Subgroup (MulAut V)}
  (hLW : L ≤ stabSub W) (hLU : L ≤ stabSub U) (hfaith : L ⊓ centSec W U = ⊥)

include hLW hLU hfaith

omit [Finite V] in
theorem isQuasisimple_autSec (hq : CFSG.IsQuasisimple ↥L) :
    CFSG.IsQuasisimple ↥(autSec L W U) := by
  have e := secEquiv L hLW hLU hfaith
  exact B1Red.isQuasisimple_of_open
    (Open.IsQuasisimple.of_mulEquiv e.symm
      (LocalAnalysis.GLTheoremA.T263.DX.open_of_native hq))

theorem sqtk_autSec (hM : SQTKGroup ↥L) : SQTKGroup ↥(autSec L W U) := by
  have e := secEquiv L hLW hLU hfaith
  refine ⟨fun p hp hp2 => ?_, hM.2.of_mulEquiv e.symm⟩
  show CFSG.Open.pRank p (⊤ : Subgroup ↥(autSec L W U)) ≤ 2
  rw [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv hp.one_lt e]
  exact hM.1 p hp hp2

omit [Finite V] hLW hLU hfaith in
theorem secHom_symm (hLW : L ≤ stabSub W) (hLU : L ≤ stabSub U) (hfaith : L ⊓ centSec W U = ⊥)
    (x : ↥(autSec L W U)) :
    ((x : ↥(autSec L W U)) : MulAut (Sec W U)) =
      secHom L hLW hLU ((secEquiv L hLW hLU hfaith).symm x) := by
  have := secEquiv_apply L hLW hLU hfaith ((secEquiv L hLW hLU hfaith).symm x)
  rw [MulEquiv.apply_symm_apply] at this
  exact this

end Transport

section Realizes

variable {V : Type} [CommGroup V] {W U : Subgroup V} {L : Subgroup (MulAut V)}
  (hUW : U ≤ W) (hLW : L ≤ stabSub W) (hLU : L ≤ stabSub U) (hfaith : L ⊓ centSec W U = ⊥)

include hUW hLW hLU hfaith

theorem realizesVia_of_autSec {D : FFModel} {π' : D.Gam →* ↥(autSec L W U)}
    (h : D.RealizesVia (autSec L W U) (⊤ : Subgroup (Sec W U)) ⊥ π') :
    D.RealizesVia L W U ((secEquiv L hLW hLU hfaith).symm.toMonoidHom.comp π') := by
  obtain ⟨hsurj, -, hkerle, -, -, hsec, hkerinv, β', hβs, hβk, hβe⟩ := h
  set e := secEquiv L hLW hLU hfaith with he
  let q : ↥W →* ↥(⊤ : Subgroup (Sec W U)) :=
    (Subgroup.topEquiv (G := Sec W U)).symm.toMonoidHom.comp (QuotientGroup.mk' (U.subgroupOf W))
  have hq_surj : Function.Surjective q := by
    intro y
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (y : Sec W U)
    exact ⟨w, Subtype.ext hw⟩
  refine ⟨e.symm.surjective.comp hsurj, hUW, hkerle, fun g u hu => (hLW g.2 u).2 hu,
    fun g z hz => (hLU g.2 z).2 hz, hsec, hkerinv, β'.comp q, hβs.comp hq_surj, ?_, ?_⟩
  · intro u
    rw [MonoidHom.comp_apply, hβk]
    simp only [Subgroup.mem_bot]
    show (QuotientGroup.mk u : Sec W U) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  · intro γ u m hu hm hum
    have hπ : (((π' γ : ↥(autSec L W U))) : MulAut (Sec W U)) =
        secHom L hLW hLU (e.symm (π' γ)) := secHom_symm hLW hLU hfaith (π' γ)
    have key := hβe γ (q u) m (by trivial) hm hum
    have hqu : (⟨(((π' γ : ↥(autSec L W U))) : MulAut (Sec W U)) ((q u : ↥(⊤ : Subgroup (Sec W U))) : Sec W U),
        by trivial⟩ : ↥(⊤ : Subgroup (Sec W U))) = q ⟨((e.symm (π' γ) : ↥L) : MulAut V) (u : V), hu⟩ := by
      apply Subtype.ext
      rw [hπ]
      rfl
    show β' (q ⟨((e.symm (π' γ) : ↥L) : MulAut V) (u : V), hu⟩) = _
    rw [← hqu]
    exact key

end Realizes

section Irr

variable {V : Type*} [CommGroup V] {W C : Subgroup V} {L : Subgroup (MulAut V)}

theorem isIrrSec_autSec (hCW : C < W)
    (hirr : ∀ J : Subgroup V, (∀ x ∈ L, ∀ w ∈ J, x w ∈ J) → C ≤ J → J ≤ W → J = C ∨ J = W)
    (hLW : L ≤ stabSub W) (hLC : L ≤ stabSub C) :
    XMod.IsIrrSec ↥(autSec L W C) (⊥ : Subgroup (Sec W C)) ⊤ := by
  refine ⟨?_, fun J' hJ' _ _ => ?_⟩
  ·
    obtain ⟨w, hwW, hwC⟩ := exists_mem_notMem_of_lt hCW
    refine lt_of_le_of_ne bot_le fun h => ?_
    have : (QuotientGroup.mk (⟨w, hwW⟩ : ↥W) : Sec W C) ∈ (⊤ : Subgroup (Sec W C)) := trivial
    rw [← h, Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at this
    exact hwC this
  · set π : ↥W →* Sec W C := QuotientGroup.mk' (C.subgroupOf W) with hπ
    set J : Subgroup V := (J'.comap π).map W.subtype with hJ
    have hJinv : ∀ x ∈ L, ∀ w ∈ J, x w ∈ J := by
      intro x hx w hw
      obtain ⟨w', hw', rfl⟩ := Subgroup.mem_map.1 hw
      have hxW : x ∈ stabSub W := hLW hx
      refine Subgroup.mem_map.2 ⟨⟨x (w' : V), (hxW _).2 w'.2⟩, ?_, rfl⟩
      have hx' : secHom L hLW hLC ⟨x, hx⟩ ∈ autSec L W C := by
        rw [← range_secHom L hLW hLC]
        exact ⟨⟨x, hx⟩, rfl⟩
      have := hJ' ⟨_, hx'⟩ (π w') hw'
      exact this
    have hCJ : C ≤ J := by
      intro c hc
      refine Subgroup.mem_map.2 ⟨⟨c, hCW.le hc⟩, ?_, rfl⟩
      show π ⟨c, hCW.le hc⟩ ∈ J'
      have : π ⟨c, hCW.le hc⟩ = 1 := by
        rw [hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        exact hc
      rw [this]
      exact J'.one_mem
    have hJW : J ≤ W := Subgroup.map_subtype_le _
    rcases hirr J hJinv hCJ hJW with hJC | hJW'
    · left
      rw [eq_bot_iff]
      intro s hs
      obtain ⟨w', rfl⟩ := QuotientGroup.mk_surjective s
      have hw : (w' : V) ∈ J := Subgroup.mem_map.2 ⟨w', hs, rfl⟩
      rw [hJC] at hw
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact hw
    · right
      rw [eq_top_iff]
      intro s _
      obtain ⟨w', rfl⟩ := QuotientGroup.mk_surjective s
      have hw : (w' : V) ∈ J := by rw [hJW']; exact w'.2
      obtain ⟨w2, hw2, hw3⟩ := Subgroup.mem_map.1 hw
      have : w2 = w' := Subtype.ext hw3
      rw [this] at hw2
      exact hw2

end Irr

end B5

end CFSG.Quasithin

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public theorem s16h_mem_autSec_range {L : Subgroup (MulAut W)} {Z U : Subgroup W}
    (hLU : L ≤ stabSub U) (hLZ : L ≤ stabSub Z) {g : MulAut (Sec U Z)} :
    g ∈ autSec L U Z ↔ ∃ a : ↥L, CFSG.Quasithin.B5.secHom L hLU hLZ a = g := by
  rw [← CFSG.Quasithin.B5.map_secHom_eq_autSec L hLU hLZ (le_refl L),
    Subgroup.subgroupOf_self, ← MonoidHom.range_eq_map, MonoidHom.mem_range]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.B69
variable {V : Type} [CommGroup V]

public theorem autSec_sup_conj {L A : Subgroup (MulAut V)} {W U : Subgroup V}
    (hAnL : A ≤ Subgroup.normalizer (L : Set (MulAut V))) (hMW : L ⊔ A ≤ stabSub W)
    (hMU : L ⊔ A ≤ stabSub U) {ψ φ : MulAut (Sec W U)} (hψ : ψ ∈ autSec (L ⊔ A) W U)
    (hφ : φ ∈ autSec L W U) : ψ * φ * ψ⁻¹ ∈ autSec L W U := by
  have hmapL := B5.map_secHom_eq_autSec (L ⊔ A) hMW hMU (le_sup_left : L ≤ L ⊔ A)
  rw [← B5.range_secHom (L ⊔ A) hMW hMU] at hψ
  obtain ⟨m, rfl⟩ := hψ
  rw [← hmapL] at hφ ⊢
  obtain ⟨l₀, hl₀, rfl⟩ := Subgroup.mem_map.1 hφ
  refine Subgroup.mem_map.2 ⟨m * l₀ * m⁻¹, ?_, by simp only [map_mul, map_inv]⟩
  rw [Subgroup.mem_subgroupOf] at hl₀ ⊢
  have hmN : (m : MulAut V) ∈ Subgroup.normalizer (L : Set (MulAut V)) :=
    (sup_le Subgroup.le_normalizer hAnL) m.2
  exact (Subgroup.mem_normalizer_iff.1 hmN _).1 hl₀

end CFSG.Quasithin.B69

namespace CFSG.Quasithin.H13.A6.SzSec
open CFSG.Quasithin
variable {W : Type} [CommGroup W]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16h_autSec_le_normalizer {L Y : Subgroup (MulAut W)} {V C : Subgroup W}
    (hLV : L ≤ stabSub V) (hLC : L ≤ stabSub C) (hYV : Y ≤ stabSub V) (hYC : Y ≤ stabSub C)
    (hYL : Y ≤ Subgroup.normalizer (L : Set (MulAut W))) :
    autSec Y V C ≤ Subgroup.normalizer ((autSec L V C : Subgroup (MulAut (Sec V C))) :
      Set (MulAut (Sec V C))) := by
  set X' : Subgroup (MulAut W) := stabSub V ⊓ stabSub C with hX'
  have hX'V : X' ≤ stabSub V := inf_le_left
  have hX'C : X' ≤ stabSub C := inf_le_right
  rw [← B5.map_secHom_eq_autSec X' hX'V hX'C (le_inf hYV hYC),
    ← B5.map_secHom_eq_autSec X' hX'V hX'C (le_inf hLV hLC)]
  refine le_trans (Subgroup.map_mono ?_) (Subgroup.le_normalizer_map _)
  intro y hy
  rw [Subgroup.mem_normalizer_iff]
  intro g
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  exact Subgroup.mem_normalizer_iff.mp (hYL (Subgroup.mem_subgroupOf.mp hy)) (g : MulAut W)

end CFSG.Quasithin.H13.A6.SzSec

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public theorem s16h_secIncl_image_stable {L : Subgroup (MulAut W)} (Z I U : Subgroup W)
    (_hIU : I ≤ U) (hLI : L ≤ stabSub I) (hLZ : L ≤ stabSub Z) (hLU : L ≤ stabSub U) :
    ∀ g ∈ autSec L U Z, ∀ x ∈ (I.subgroupOf U).map (QuotientGroup.mk' (Z.subgroupOf U)),
      g x ∈ (I.subgroupOf U).map (QuotientGroup.mk' (Z.subgroupOf U)) := by
  intro g hg x hx
  obtain ⟨a, rfl⟩ := (s16h_mem_autSec_range hLU hLZ).mp hg
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hx
  have huI : (u : W) ∈ I := Subgroup.mem_subgroupOf.mp hu
  have haU : (a : MulAut W) (u : W) ∈ U := (hLU a.2 (u : W)).2 u.2
  have haI : (a : MulAut W) (u : W) ∈ I := (hLI a.2 (u : W)).2 huI
  rw [show QuotientGroup.mk' (Z.subgroupOf U) u = QuotientGroup.mk u from rfl,
    CFSG.Quasithin.B5.secHom_mk]
  exact Subgroup.mem_map.mpr ⟨⟨_, haU⟩, Subgroup.mem_subgroupOf.mpr haI, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
