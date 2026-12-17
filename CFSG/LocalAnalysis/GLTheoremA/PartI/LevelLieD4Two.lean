module

public import CFSG.LocalAnalysis.GLTheoremA.CatC.LieCompHolds
public import CFSG.LocalAnalysis.GLTheoremA.PartI.LevelLie
public import CFSG.LocalAnalysis.GLTheoremA.CatA.D4TLevel
public import CFSG.LocalAnalysis.GLTheoremA.CatA.D4TCount
public import CFSG.LocalAnalysis.GLTheoremA.CatA.D4TOuter
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Shared.HardMathSupport.Solomon.Coordinator.LieComp.Exc.TriA2Minus

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

namespace D4T

section Row

set_option linter.unusedSectionVars false


theorem exists_model (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.D 4 q).Valid)
    (hq2 : q.card = 2) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 2 ∧
      Nonempty ((TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group ≃*
        StatedProj (StatedOmega (StatedQuadPlus 4 F))) := by
  have hp : q.p = 2 := by
    have h1 : q.p ∣ q.p ^ q.exponent := dvd_pow_self q.p q.exponent_pos.ne'
    rw [← TauCeti.PrimePower.card_def, hq2] at h1
    exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h1
  have he : q.exponent = 1 := by
    have h2 : 2 ^ q.exponent = 2 ^ 1 := by
      have h3 := hq2
      rw [TauCeti.PrimePower.card_def, hp] at h3
      rw [h3]
      norm_num
    exact Nat.pow_right_injective (le_refl 2) h2
  have hmodel := CFSG.RankThree.PartTwo.Census.statedClassicalModel_typeD 4 q hv
    (MulEquiv.refl (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group)
  rw [hp, he] at hmodel
  obtain ⟨-, F, hF, hfin, hcard, ⟨e⟩⟩ := hmodel
  exact ⟨F, hF, hfin, by simpa using hcard, ⟨e⟩⟩

theorem noA8_inner (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.D 4 q).Valid) (hq2 : q.card = 2)
    (a : (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group) (ha3 : a ^ 3 = 1) (ha1 : a ≠ 1)
    (J : Subgroup (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group)
    (hJ : GLAPComponent 3 (fixSubgroup (MulAut.conj a)) J) :
    ¬ Nonempty (PSimple 3 J ≃* alternatingGroup (Fin 8)) := by
  rintro ⟨f⟩
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := exists_model q hv hq2
  obtain ⟨hfin, -⟩ := CFSG.Assembly.lie_finite_simple ⟨.D 4 q, hv⟩
  have h7 : 7 ∣ Nat.card J := by
    have h1 : Nat.card (PSimple 3 J) = 20160 := by
      rw [Nat.card_congr f.toEquiv, CFSG.card_alt8]
    have h2 := H1420.card_pSimple_dvd_card 3 J
    rw [h1] at h2
    exact (by norm_num : 7 ∣ 20160).trans h2
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := J) 7 h7
  have hu7 : (u : (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group) ^ 7 = 1 := by
    have := pow_orderOf_eq_one u
    rw [hu] at this
    exact congrArg Subtype.val this
  have hu1 : (u : (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group) ≠ 1 := by
    intro h
    have : u = 1 := Subtype.ext h
    rw [this, orderOf_one] at hu
    omega
  have hcomm : a * (u : (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group) =
      (u : (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group) * a := by
    have : (u : (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group) ∈ fixSubgroup (MulAut.conj a) := hJ.1 u.2
    rw [u42_fix_conj, Subgroup.mem_centralizer_singleton_iff] at this
    exact this.symm
  have : CharP F 2 :=
    HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' (f := 1) (by rw [hF]; norm_num)
  let ψ := e.trans (CFSG.HardMathSupport.Curtis.Coordinator.projEquivElementary F hF (by norm_num : 3 ≤ 4))
  have hmem : ∀ g, ((ψ g : ↥(CFSG.ClassicalGroups.Orthogonal.elementaryGroup
      (CFSG.LieType.Universal.Spin.quadPlus 4 F))) : (Fin 4 ⊕ Fin 4 → F) ≃ₗ[F] (Fin 4 ⊕ Fin 4 → F)) ∈
      TauCeti.QuadraticMap.orthogonalGroup (CFSG.LieType.Universal.Spin.quadPlus 4 F) := fun g =>
    CFSG.ClassicalGroups.Orthogonal.elementaryGroup_le_orthogonalGroup _ (ψ g).2
  have key := no_commuting_three_seven hF (hmem a) (hmem (u : _))
    (by rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul, ← map_mul, hcomm])
    (by rw [← Subgroup.coe_pow, ← map_pow, ha3, map_one]; rfl)
    (by rw [← Subgroup.coe_pow, ← map_pow, hu7, map_one]; rfl)
  rcases key with h | h
  · exact ha1 (ψ.injective (Subtype.ext (by rw [map_one]; exact h)))
  · exact hu1 (ψ.injective (Subtype.ext (by rw [map_one]; exact h)))

theorem noA8_outer (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.D 4 q).Valid) (hq2 : q.card = 2)
    (β : MulAut (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group) (hβ3 : β ^ 3 = 1)
    (hout : ∀ a : (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group, MulAut.conj a ≠ β)
    (J : Subgroup (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group)
    (hJ : GLAPComponent 3 (fixSubgroup β) J) :
    ¬ Nonempty (PSimple 3 J ≃* alternatingGroup (Fin 8)) := by
  rintro ⟨f⟩
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := exists_model q hv hq2
  obtain ⟨hfin, -⟩ := CFSG.Assembly.lie_finite_simple ⟨.D 4 q, hv⟩
  obtain ⟨eC⟩ :=
    CFSG.HardMathSupport.Lang.Coordinator.D4Bridge.nonempty_statedProj_equiv_adjointGroup F
  let e₂ := e.trans eC
  have hα : MulAut.congr e₂ β ^ 3 = 1 := by rw [← map_pow, hβ3, map_one]
  have hout' : ∀ h : adjointGroup Tag.D4 F, MulAut.conj h ≠ MulAut.congr e₂ β := by
    intro h hh
    apply hout (e₂.symm h)
    refine MulEquiv.ext fun y => e₂.injective ?_
    have h1 := congrArg (fun φ : MulAut (adjointGroup Tag.D4 F) => φ (e₂ y)) hh
    simp only [MulAut.conj_apply, MulAut.congr_apply] at h1
    simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]
    simpa using h1
  have hdvd := outer_card_dvd hF (MulAut.congr e₂ β) hα hout'
  have hcardβ : Nat.card ↥(fixSubgroup β) = Nat.card ↥(fixSubgroup (MulAut.congr e₂ β)) :=
    Nat.card_congr (CFSG.HardMathSupport.Solomon.Coordinator.LieComp.fixSubgroupCongrEquiv e₂ β).toEquiv
  have h5 : 5 ∣ Nat.card (PSimple 3 J) := by
    rw [Nat.card_congr f.toEquiv, CFSG.card_alt8]
    norm_num
  have hdiv : Nat.card (PSimple 3 J) ∣ Nat.card ↥(fixSubgroup β) :=
    (H1420.card_pSimple_dvd_card 3 J).trans (Subgroup.card_dvd_of_le hJ.1)
  have h5' : 5 ∣ CFSG.Open.ordTrialityD4 2 := h5.trans (hdiv.trans (hcardβ ▸ hdvd))
  revert h5'
  unfold CFSG.Open.ordTrialityD4
  decide +kernel

theorem hcard_S (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.D 4 q).Valid) (hq2 : q.card = 2) :
    Nat.card (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group = N8 := by
  have hp : q.p = 2 := by
    have h1 : q.p ∣ q.p ^ q.exponent := dvd_pow_self q.p q.exponent_pos.ne'
    rw [← TauCeti.PrimePower.card_def, hq2] at h1
    exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h1
  have he : q.exponent = 1 := by
    have h2 : 2 ^ q.exponent = 2 ^ 1 := by
      have h3 := hq2
      rw [TauCeti.PrimePower.card_def, hp] at h3
      rw [h3]
      norm_num
    exact Nat.pow_right_injective (le_refl 2) h2
  have hmodel := CFSG.RankThree.PartTwo.Census.statedClassicalModel_typeD 4 q hv
    (MulEquiv.refl (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group)
  rw [hp, he] at hmodel
  have := (CFSG.Timmesfeld.card_statedClassicalModel_two hmodel).2.2.2.1 rfl
  rw [this]
  decide +kernel

theorem noA8_holds :
    ∀ (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.D 4 q).Valid), q.card = 2 →
      ∀ β : MulAut (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group, β ^ 3 = 1 → β ≠ 1 →
        ∀ J : Subgroup (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group,
          GLAPComponent 3 (fixSubgroup β) J → ¬ Nonempty (PSimple 3 J ≃* alternatingGroup (Fin 8)) := by
  intro q hv hq2 β hβ3 hβ1 J hJ
  by_cases hin : ∃ a : (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group, MulAut.conj a = β
  · obtain ⟨a, rfl⟩ := hin
    obtain ⟨hfin, hsimp⟩ := CFSG.Assembly.lie_finite_simple ⟨.D 4 q, hv⟩
    have hcardS : Nat.card (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group = N8 :=
      hcard_S q hv hq2
    have hnc : ∃ x y : (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group, x * y ≠ y * x :=
      exists_noncomm_of_simple_not_prime (by rw [hcardS]; unfold N8; norm_num)
    set_option synthInstance.maxHeartbeats 800000 in
    have ha3 : a ^ 3 = 1 := by
      have h1 : MulAut.conj (a ^ 3) = 1 := by rw [map_pow]; exact hβ3
      have h2 := ii4_mem_center_of_conj_eq_one h1
      rw [center_eq_bot_of_nonabelian hnc, Subgroup.mem_bot] at h2
      exact h2
    set_option synthInstance.maxHeartbeats 800000 in
    have ha1 : a ≠ 1 := fun h => hβ1 (by rw [h, map_one])
    exact noA8_inner q hv hq2 a ha3 ha1 J hJ
  · push Not at hin
    exact noA8_outer q hv hq2 β hβ3 hin J hJ

theorem kdLieRowOmega8PlusTwo_of_noA8 :
    KDLieRowOmega8PlusTwo := by
  have hno := noA8_holds
  intro q hv hq2
  have hp : q.p = 2 := by
    have h1 : q.p ∣ q.p ^ q.exponent := dvd_pow_self q.p q.exponent_pos.ne'
    rw [← TauCeti.PrimePower.card_def, hq2] at h1
    exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h1
  have he : q.exponent = 1 := by
    have h2 : 2 ^ q.exponent = 2 ^ 1 := by
      have h3 := hq2
      rw [TauCeti.PrimePower.card_def, hp] at h3
      rw [h3]
      norm_num
    exact Nat.pow_right_injective (le_refl 2) h2
  obtain ⟨hfin, hsimp⟩ := CFSG.Assembly.lie_finite_simple ⟨.D 4 q, hv⟩
  have hmodel : CFSG.Assembly.LowTwoRank.StatedClassicalModel
      (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group .POmegaPlus 4 2 1 := by
    have := CFSG.RankThree.PartTwo.Census.statedClassicalModel_typeD 4 q hv
      (MulEquiv.refl (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group)
    rwa [hp, he] at this
  have hcardS : Nat.card (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group = N8 := by
    have := (CFSG.Timmesfeld.card_statedClassicalModel_two hmodel).2.2.2.1 rfl
    rw [this]
    decide +kernel
  have hnc : ∃ a b : (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group, a * b ≠ b * a :=
    exists_noncomm_of_simple_not_prime (by rw [hcardS]; unfold N8; norm_num)
  intro α hα J hJ
  by_cases hα1 : α = 1
  · subst hα1
    rw [kdc_fixSubgroup_one] at hJ
    obtain ⟨f⟩ := rtd_nonempty_pSimple_equiv_top Nat.prime_three hnc hJ
    rw [kLevel_congr 3 f]
    exact kLevel_le_two_of_k2 ⟨TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩, ⟨rfl, hq2⟩, ⟨MulEquiv.refl _⟩⟩
  · have hLC := lieComp_holds (TauCeti.CFSGIndex.lie ⟨.D 4 q, hv⟩).Group hsimp hnc ⟨.D 4 q, hv⟩
      ⟨MulEquiv.refl _⟩ α hα J hJ
    have hchev : IsChevSimple 2 (PSimple 3 J) := by
      have h1 := hLC.1.chev
      rw [show CFSG.HardMathSupport.Solomon.Coordinator.lieIndexChar (TauCeti.LieTypeIndex.D 4 q) = 2
        from hp] at h1
      exact h1
    refine kLevel_le_two_of_chev2 hchev ?_ (hno q hv hq2 α hα hα1 J hJ)
    rw [← hcardS]
    exact (H1420.card_pSimple_dvd_card 3 J).trans (Subgroup.card_subgroup_dvd_card J)

end Row

end D4T

end CFSG.LocalAnalysis.GLTheoremA
