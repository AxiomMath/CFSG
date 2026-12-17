module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5Cfg
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5Quot
public import CFSG.Quasithin.Background.B5Sec
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Shared.Mathlib.Basic.Finite.Prod

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement

variable {W : Type} [CommGroup W]

theorem s16h_realizes_autSec_of_realizes [Finite W] {U Z : Subgroup W} {L : Subgroup (MulAut W)}
    (_hZU : Z ≤ U) (hLU : L ≤ stabSub U) (hLZ : L ≤ stabSub Z)
    (hfaith : L ⊓ centSec U Z = ⊥) {D : FFModel} (h : D.Realizes L U Z) :
    D.Realizes (autSec L U Z) (⊤ : Subgroup (Sec U Z)) ⊥ := by
  obtain ⟨π, hsurj, -, hkersec, -, -, hsecinv, hkerinv, β, hβsurj, hβker, hβeq⟩ := h
  let e : ↥L ≃* ↥(autSec L U Z) := CFSG.Quasithin.B5.secEquiv L hLU hLZ hfaith
  refine ⟨e.toMonoidHom.comp π, e.surjective.comp hsurj, bot_le, hkersec, ?_, ?_,
    hsecinv, hkerinv, ?_⟩
  · exact fun _ _ _ => Subgroup.mem_top _
  · intro hh z hz
    rw [Subgroup.mem_bot] at hz ⊢
    rw [hz, map_one]
  · have hle : Z.subgroupOf U ≤ β.ker := by
      intro u hu
      rw [MonoidHom.mem_ker]
      exact (hβker u).mpr (Subgroup.mem_subgroupOf.mp hu)
    let β₀ : Sec U Z →* ↥D.sec ⧸ D.ker.subgroupOf D.sec :=
      QuotientGroup.lift (Z.subgroupOf U) β hle
    let β' : ↥(⊤ : Subgroup (Sec U Z)) →* ↥D.sec ⧸ D.ker.subgroupOf D.sec :=
      β₀.comp (Subgroup.topEquiv (G := Sec U Z)).toMonoidHom
    refine ⟨β', ?_, ?_, ?_⟩
    · intro y
      obtain ⟨u, hu⟩ := hβsurj y
      refine ⟨⟨QuotientGroup.mk u, Subgroup.mem_top _⟩, ?_⟩
      change β₀ (QuotientGroup.mk u) = y
      rw [QuotientGroup.lift_mk' (Z.subgroupOf U) hle u]
      exact hu
    · intro u
      have hβ₀inj : ∀ x : Sec U Z, β₀ x = 1 → x = 1 := by
        intro x hx
        induction x using QuotientGroup.induction_on with
        | H v =>
          rw [QuotientGroup.lift_mk' (Z.subgroupOf U) hle v] at hx
          have hvZ : (v : W) ∈ Z := (hβker v).mp hx
          rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
          exact hvZ
      constructor
      · intro h1
        rw [Subgroup.mem_bot]
        change β₀ (u : Sec U Z) = 1 at h1
        exact hβ₀inj _ h1
      · intro h1
        rw [Subgroup.mem_bot] at h1
        rw [show u = 1 from Subtype.ext h1, map_one]
    · intro γ u m hu hm hum
      obtain ⟨u0, hu0⟩ := QuotientGroup.mk_surjective (u : Sec U Z)
      have hum' : β u0 = QuotientGroup.mk m := by
        change β₀ (u : Sec U Z) = QuotientGroup.mk m at hum
        rw [← hu0] at hum
        rwa [QuotientGroup.lift_mk' (Z.subgroupOf U) hle u0] at hum
      have huU : ((π γ : ↥L) : MulAut W) (u0 : W) ∈ U :=
        (hLU (π γ).2 (u0 : W)).2 u0.2
      have key := hβeq γ u0 m huU hm hum'
      have hπγ : (((e.toMonoidHom.comp π) γ : ↥(autSec L U Z)) : MulAut (Sec U Z))
          = CFSG.Quasithin.B5.secHom L hLU hLZ (π γ) :=
        CFSG.Quasithin.B5.secEquiv_apply L hLU hLZ hfaith (π γ)
      have hact : (((e.toMonoidHom.comp π) γ : ↥(autSec L U Z)) : MulAut (Sec U Z))
            (u : Sec U Z)
          = QuotientGroup.mk ⟨((π γ : ↥L) : MulAut W) (u0 : W), huU⟩ := by
        rw [← hu0, hπγ]
        exact CFSG.Quasithin.B5.secHom_mk L hLU hLZ (π γ) u0
      rw [show β' ⟨(((e.toMonoidHom.comp π) γ : ↥(autSec L U Z)) : MulAut (Sec U Z))
            (u : Sec U Z), hu⟩
          = β₀ ((((e.toMonoidHom.comp π) γ : ↥(autSec L U Z)) : MulAut (Sec U Z))
            (u : Sec U Z)) from rfl]
      rw [hact]
      rw [QuotientGroup.lift_mk' (Z.subgroupOf U) hle
        ⟨((π γ : ↥L) : MulAut W) (u0 : W), huU⟩]
      exact key

theorem s16h_H5_card_autSub_eq_autSec [Finite W] {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t) {E : Subgroup (MulAut W)}
    (hE : E ≤ A ⊓ normalizer (L : Set (MulAut W))) :
    Nat.card ↥(autSub E (commSub ⊤ L)) =
      Nat.card ↥(autSec E (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L)) := by
  have : Finite (MulAut W) := instFiniteMulAut_cFSG
  set U : Subgroup W := commSub ⊤ L with hU
  set Z : Subgroup W := commSub ⊤ L ⊓ fixV L with hZ
  have hEN : E ≤ normalizer (L : Set (MulAut W)) :=
    fun e he => (Subgroup.mem_inf.mp (hE he)).2
  have hEU : E ≤ stabSub U := by
    rw [hU]
    exact fun e he => s16h_zresGroup_commSub_stab (L := L) (hEN he)
  have hEZ : E ≤ stabSub Z := by
    rw [hZ]
    exact fun e he => s16h_le_stabSub_commSub_fixV (L := L) (hEN he)
  have hcent : E ⊓ centSec U Z = E ⊓ centSub U := by
    refine le_antisymm ?_ ?_
    · intro e he
      rw [Subgroup.mem_inf] at he ⊢
      refine ⟨he.1, ?_⟩
      rw [mem_centSub]
      intro w hw
      exact s16h_H5_triv_of_triv_quot hc.comp (hEN he.1) (mem_centSec.mp he.2).2 w hw
    · intro e he
      rw [Subgroup.mem_inf] at he ⊢
      exact ⟨he.1, centSub_le_centSec U Z he.2⟩
  have h1 := card_autSub_mul (A := E) (U := U) hEU
  have h2 := card_autSec_mul (A := E) (W := U) (U := Z) hEU hEZ
  rw [hcent] at h2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)

theorem s16h_H5_faithful_on_quotient [Finite W] {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t) (hcenter : Subgroup.center ↥L = ⊥) :
    L ⊓ centSec (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) = ⊥ := by
  set U : Subgroup W := commSub ⊤ L with hU
  set Z : Subgroup W := commSub ⊤ L ⊓ fixV L with hZ
  have hLq : CFSG.Open.IsQuasisimple ↥L := hc.comp.2.2
  have hLperf : commutator ↥L = ⊤ := hLq.1
  have hLU : L ≤ stabSub U := by
    rw [hU]
    intro l hl
    exact s16h_zresGroup_commSub_stab (L := L) (Subgroup.le_normalizer hl)
  let φ : ↥L →* MulAut U := (resHom U).comp (Subgroup.inclusion hLU)
  have hKmem : ∀ l : ↥L, l ∈ φ.ker ↔ ∀ u : U, (l : MulAut W) (u : W) = u := by
    intro l
    rw [MonoidHom.mem_ker]
    constructor
    · intro h u
      have h' : resHom U (Subgroup.inclusion hLU l) = 1 := h
      have hh := congrArg (fun g : MulAut U => ((g u : U) : W)) h'
      rw [resHom_apply] at hh
      simpa [Subgroup.coe_inclusion] using hh
    · intro h
      ext u
      change (((resHom U (Subgroup.inclusion hLU l)) u : U) : W) = (u : W)
      rw [resHom_apply]
      simpa [Subgroup.coe_inclusion] using h u
  have hKne : φ.ker ≠ ⊤ := by
    intro hKtop
    have hfixU : ∀ l : ↥L, ∀ u : U, (l : MulAut W) (u : W) = u := fun l u =>
      (hKmem l).mp (by rw [hKtop]; exact Subgroup.mem_top l) u
    have hcomm_bot : commSub U L = ⊥ := by
      rw [commSub_eq_bot_iff]
      intro u hu
      rw [mem_fixV]
      intro l hl
      exact hfixU ⟨l, hl⟩ ⟨u, hu⟩
    have h4 : commSub U L = U := s16h_commSub_commSub_eq L hLperf
    have hUbot : U = ⊥ := by rw [← h4, hcomm_bot]
    have hLbot : L = ⊥ := by
      rw [eq_bot_iff]
      intro l hl
      rw [Subgroup.mem_bot]
      exact MulEquiv.ext (fun w =>
        mem_fixV.mp ((commSub_eq_bot_iff.mp (by rw [← hU]; exact hUbot))
          (Subgroup.mem_top w)) l hl)
    have : Nontrivial (↥L ⧸ Subgroup.center ↥L) := hLq.2.toNontrivial
    have hnt : Nontrivial ↥L :=
      (QuotientGroup.mk'_surjective (Subgroup.center ↥L)).nontrivial
    exact (Subgroup.nontrivial_iff_ne_bot L).mp hnt hLbot
  have hKcenter : φ.ker ≤ Subgroup.center ↥L :=
    CFSG.ComponentClassification.Quasisimple.normal_le_center_of_ne_top hLq φ.ker hKne
  have hKbot : φ.ker = ⊥ := le_bot_iff.mp (hcenter ▸ hKcenter)
  rw [eq_bot_iff]
  intro l hl
  rw [Subgroup.mem_inf] at hl
  rw [Subgroup.mem_bot]
  have htriv : ∀ w ∈ U, l w = w :=
    s16h_H5_triv_of_triv_quot hc.comp (Subgroup.le_normalizer hl.1) (mem_centSec.mp hl.2).2
  have hKl : (⟨l, hl.1⟩ : ↥L) ∈ φ.ker := (hKmem ⟨l, hl.1⟩).mpr (fun u => htriv u.1 u.2)
  rw [hKbot, Subgroup.mem_bot] at hKl
  simpa using congrArg Subtype.val hKl

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
