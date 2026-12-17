module

public import CFSG.Quasithin.H13.VolIAltCoverSix
public import CFSG.Quasithin.H13.VolII16Restrict
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC11E3V1SixHyp
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC11V1HardTrans
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenSeven2Irr
public import CFSG.Quasithin.Background.B1MoreIrr
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Shared.LocalAnalysis.UniquenessCase.PartTwo.DefsModule

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

section Helpers

variable {W : Type} [CommGroup W]

end Helpers

variable {W W' : Type} [CommGroup W] [Finite W] [CommGroup W'] [Finite W']
  {M L : Subgroup (MulAut W)} {L' : Subgroup (MulAut W')} {κ : W →* W'} {e : ↥L' →* ↥L}

theorem s1611e3_six_cover (h : SixHyp M L L' κ e) {I : Subgroup W'}
    (hI : AlternatingNatural L' I ⊥ 6) :
    ∃ (Wj : Subgroup W) (hW : ∀ ℓ ∈ L, ∀ w ∈ Wj, (ℓ : MulAut W) w ∈ Wj),
      Wj = commSub (I.comap κ) L ∧ (∀ i ∈ I, ∃ w ∈ Wj, κ w = i) ∧ (∀ w ∈ Wj, κ w ∈ I) ∧
      (Wj ⊓ κ.ker = ⊥ ∨ (Nat.card ↥(Wj ⊓ κ.ker) = 2 ∧ Nat.card ↥Wj = 2 ^ 5 ∧
        FFModel.Realizes (CFSG.Quasithin.H13.altCoreModel 6)
          (CFSG.Quasithin.H13.VolI.resHom L Wj hW).range ⊤ ⊥)) := by
  classical
  have hIinv : ∀ (b : ↥L') (u : W'), u ∈ I → (b : MulAut W') u ∈ I := by
    obtain ⟨π, hπ⟩ := hI
    exact hπ.2.2.2.1
  let U : Subgroup W := I.comap κ
  let Wj : Subgroup W := commSub U L
  have hUi : StableUnder L U := by
    intro ℓ hℓ w hw
    obtain ⟨b, hb⟩ := h.esurj ⟨ℓ, hℓ⟩
    have hb' : (e b : MulAut W) = ℓ := congrArg Subtype.val hb
    have hmem : (b : MulAut W') (κ w) ∈ I := hIinv b (κ w) hw
    have heq : κ ((ℓ : MulAut W) w) = (b : MulAut W') (κ w) := by
      rw [← hb']
      exact h.equiv b w
    show κ ((ℓ : MulAut W) w) ∈ I
    rw [heq]
    exact hmem
  have hW : StableUnder L Wj := s16t3_stableUnder_commSub hUi
  have hle : Wj ≤ U := commSub_le_of_invariant hUi
  have hperf : ⁅L, L⁆ = L := by
    obtain ⟨eL⟩ := h.isAlt
    have : Group.IsPerfect ↥(alternatingGroup (Fin 6)) :=
      Group.isPerfect_def.mpr (commutator_alternatingGroup_eq_top (α := Fin 6) (by simp))
    have : Group.IsPerfect ↥L :=
      Group.IsPerfect.ofSurjective (f := eL.symm.toMonoidHom) eL.symm.surjective
    exact Subgroup.isPerfect_iff.mp inferInstance
  have hWj_eq : commSub Wj L = Wj := by
    simpa [Wj] using s16c11_v1_commSub_commSub (A := L) hperf (Y := U) hUi
  have hmap : Wj.map κ = I := by
    have hAB : ∀ a ∈ L, ∃ b ∈ L', ∀ w, κ (a w) = b (κ w) := by
      intro a ha
      obtain ⟨b, hb⟩ := h.esurj ⟨a, ha⟩
      refine ⟨(b : MulAut W'), b.2, ?_⟩
      have hb' : (e b : MulAut W) = a := congrArg Subtype.val hb
      intro w
      rw [← hb']
      exact h.equiv b w
    have hBA : ∀ b ∈ L', ∃ a ∈ L, ∀ w, κ (a w) = b (κ w) := by
      intro b hb
      refine ⟨((e ⟨b, hb⟩ : ↥L) : MulAut W), (e ⟨b, hb⟩).2, ?_⟩
      intro w
      exact h.equiv ⟨b, hb⟩ w
    have h1 := s16e_twoLf_commSub_map (κ := κ) hAB hBA U
    have hUm : U.map κ = I := Subgroup.map_comap_eq_self_of_surjective h.surj I
    rw [hUm, (s16c167_mem_irrSet_alt (n := 6) (by norm_num) hI).1] at h1
    simpa [Wj] using h1
  have honto : ∀ i ∈ I, ∃ w ∈ Wj, κ w = i := by
    intro i hi
    have hi' : i ∈ Wj.map κ := by rw [hmap]; exact hi
    obtain ⟨w, hw, hwκ⟩ := Subgroup.mem_map.mp hi'
    exact ⟨w, hw, hwκ⟩
  have hinto : ∀ w ∈ Wj, κ w ∈ I := fun w hw => hle hw
  let q : ↥Wj →* ↥I := ((κ.comp Wj.subtype).codRestrict I) fun w => hle w.2
  have hs : Function.Surjective q := by
    intro i
    have hi' : (i : W') ∈ Wj.map κ := by rw [hmap]; exact i.2
    obtain ⟨w, hw, hwκ⟩ := Subgroup.mem_map.mp hi'
    refine ⟨⟨w, hw⟩, ?_⟩
    apply Subtype.ext
    show κ w = (i : W')
    exact hwκ
  have hqker : q.ker = (Wj ⊓ κ.ker).subgroupOf Wj := by
    ext u
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    constructor
    · intro hu
      refine ⟨u.2, ?_⟩
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp hu)
    · intro hu
      exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hu.2))
  have hqker_map : (q.ker).map Wj.subtype = Wj ⊓ κ.ker := by
    rw [hqker, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr inf_le_left]
  have hequiv : ∀ (b : ↥L') (u : ↥Wj),
      ((q ⟨((e b : ↥L) : MulAut W) (u : W), hW _ (e b).2 (u : W) u.2⟩ : ↥I) : W') =
        (b : MulAut W') ((q u : ↥I) : W') := by
    intro b u
    show κ (((e b : ↥L) : MulAut W) (u : W)) = (b : MulAut W') (κ (u : W))
    exact h.equiv b (u : W)
  have hcomp : (FFModel.altDn 6).Realizes L Wj (Wj ⊓ κ.ker) := by
    have hR := s16c11_v1_realizes_comp (A := L) (B := L') e h.esurj (U := Wj) hW q hs hequiv hI
    rwa [hqker_map] at hR
  have hker_le : κ.ker ≤ fixV L := fun w hw => h.ker w (MonoidHom.mem_ker.mp hw)
  have hfixZ : Wj ⊓ κ.ker ≤ fixV L := inf_le_right.trans hker_le
  have hZ' : (Wj ⊓ κ.ker).subgroupOf Wj ≤
      fixV (CFSG.Quasithin.H13.VolI.resHom L Wj hW).range :=
    CFSG.Quasithin.H13.VolI.subgroupOf_le_fixV_resHom_range (L := L) (U := Wj) hW
      (Z := Wj ⊓ κ.ker) hfixZ
  have hcommOf : XMod.commOf ↥L Wj = Wj := by
    rw [commOf_eq_commSub]
    exact hWj_eq
  have hcommV : commV (CFSG.Quasithin.H13.VolI.resHom L Wj hW).range = ⊤ :=
    CFSG.Quasithin.H13.VolI.commV_resHom_range (L := L) (U := Wj) hW hcommOf
  have hcomp_res : (FFModel.altDn 6).Realizes
      (CFSG.Quasithin.H13.VolI.resHom L Wj hW).range ⊤
      ((Wj ⊓ κ.ker).subgroupOf Wj) :=
    CFSG.Quasithin.H13.VolI.realizes_resHom_range (L := L) (U := Wj) hW (D := FFModel.altDn 6)
      (Z := Wj ⊓ κ.ker) hcomp
  have hdich := CFSG.Quasithin.H13.VolI.altNaturalCoverSix_holds (V := ↥Wj)
    (fun v : ↥Wj => CFSG.Quasithin.H13.VolI.sq_eq_one_of_subgroup (V := W) (U := Wj) h.sq v)
    (CFSG.Quasithin.H13.VolI.resHom L Wj hW).range ((Wj ⊓ κ.ker).subgroupOf Wj)
    hZ' hcommV hcomp_res
  refine ⟨Wj, hW, rfl, honto, hinto, ?_⟩
  rcases hdich with hZbot | ⟨hZcard, hWjcard, hreal⟩
  · left
    rw [eq_bot_iff]
    intro x hx
    have hx' : (⟨x, hx.1⟩ : ↥Wj) ∈ (Wj ⊓ κ.ker).subgroupOf Wj :=
      (Subgroup.mem_subgroupOf).2 hx
    rw [hZbot, Subgroup.mem_bot] at hx'
    exact Subtype.ext_iff.mp hx'
  · right
    refine ⟨?_, hWjcard, hreal⟩
    have h := Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (inf_le_left : Wj ⊓ κ.ker ≤ Wj)).toEquiv
    rw [hZcard] at h
    exact h.symm

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
