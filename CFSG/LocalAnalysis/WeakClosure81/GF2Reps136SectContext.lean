module

public import CFSG.LocalAnalysis.WeakClosure81.GF2Reps136Sec
import CFSG.Quasithin.Background.B5Sec
import CFSG.Quasithin.Vol2.Ch4Sec2Thm4213J4KXQS
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.GF2RepsDefs
public import CFSG.Monster.B.Fischer.Fi22Order
import CFSG.Shared.Foundations.Basic
import CFSG.Shared.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps136

open CFSG.Quasithin CFSG.Open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Blueprint (LieModel)
open scoped commutatorElement Pointwise Matrix
open CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

variable {W : Type} [CommGroup W] [Finite W]

theorem w1369_isQuasisimple_secSub_open {U Z : Subgroup W} {L : Subgroup (MulAut W)}
    (hL : StabPair L U Z) (hf : FaithOn L U Z) (hq : CFSG.Open.IsQuasisimple ↥L) :
    CFSG.Open.IsQuasisimple ↥(secSub U Z L) := by
  obtain ⟨e⟩ := mulEquiv_secSub hL hf
  exact CFSG.Open.IsQuasisimple.of_mulEquiv e.symm hq

theorem w1369_o2Trivial_of_odd_centralizer {M : Type} [CommGroup M] [Finite M]
    {Y L : Subgroup (MulAut M)} (hLY : L ≤ Y) (hN : (L.subgroupOf Y).Normal)
    (hq : CFSG.Open.IsQuasisimple ↥L)
    (hZ : Odd (Nat.card ↥((Subgroup.center ↥L).map L.subtype)))
    (hC : Odd (Nat.card ↥(Subgroup.centralizer (L : Set (MulAut M)) ⊓ Y))) :
    O2Trivial Y := by
  have hq' : CFSG.IsQuasisimple ↥L := B1Red.isQuasisimple_of_open hq
  intro P hPY hPN hP2
  have hNPL : ((P ⊓ L).subgroupOf L).Normal := by
    have h1 : ((P.subgroupOf Y).comap (Subgroup.inclusion hLY)).Normal :=
      hPN.comap (Subgroup.inclusion hLY)
    have h2 : (P ⊓ L).subgroupOf L = (P.subgroupOf Y).comap (Subgroup.inclusion hLY) := by
      ext x
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_inf]
      constructor
      · rintro ⟨hxP, -⟩; exact hxP
      · intro hxP; exact ⟨hxP, x.2⟩
    rw [h2]; exact h1
  have hPL2 : IsPGroup 2 (P ⊓ L : Subgroup (MulAut M)) := hP2.to_le inf_le_left
  have hPLbot : P ⊓ L = ⊥ := by
    rcases UniquenessCase.PartOne.Section8.k89kf_normal_dichotomy hq'
      ((P ⊓ L).subgroupOf L) with hcenter | htop
    · have hle : P ⊓ L ≤ (Subgroup.center ↥L).map L.subtype := by
        intro x hx
        exact Subgroup.mem_map.mpr ⟨⟨x, hx.2⟩, hcenter (Subgroup.mem_subgroupOf.mpr hx),
          rfl⟩
      have hinf := LargeExtraspecial.S4.inf_eq_bot_of_odd_of_isPGroup
        (F := (Subgroup.center ↥L).map L.subtype) (P := P ⊓ L) hZ hPL2
      rwa [inf_eq_right.mpr hle] at hinf
    · exfalso
      have hLP : L ≤ P := by
        intro x hx
        have hx' : (⟨x, hx⟩ : ↥L) ∈ (P ⊓ L).subgroupOf L := by rw [htop]; trivial
        simpa using (Subgroup.mem_subgroupOf.mp hx').1
      have : IsSimpleGroup (↥L ⧸ Subgroup.center ↥L) := hq.2
      have : Nontrivial ↥L := (QuotientGroup.mk'_surjective (Subgroup.center ↥L)).nontrivial
      have : Group.IsPerfect ↥L := Group.isPerfect_def.mpr hq.1
      exact (Group.IsPerfect.not_isNilpotent ↥L) (hP2.to_le hLP).isNilpotent
  have hPYnorm : Y ≤ Subgroup.normalizer (P : Set (MulAut M)) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hPY).mp hPN
  have hLYnorm : Y ≤ Subgroup.normalizer (L : Set (MulAut M)) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hLY).mp hN
  have hcomm_le : ⁅P, L⁆ ≤ P ⊓ L := by
    rw [Subgroup.commutator_le]
    intro p hp l hl
    have hpY : p ∈ Y := hPY hp
    have hlY : l ∈ Y := hLY hl
    have hPmem : ⁅p, l⁆ ∈ P := by
      have hconj : l * p⁻¹ * l⁻¹ ∈ P :=
        (Subgroup.le_normalizer_iff.mp hPYnorm l hlY) p⁻¹ (P.inv_mem hp)
      rw [commutatorElement_def]
      simpa only [mul_assoc] using P.mul_mem hp hconj
    have hLmem : ⁅p, l⁆ ∈ L := by
      have hconj : p * l * p⁻¹ ∈ L :=
        (Subgroup.le_normalizer_iff.mp hLYnorm p hpY) l hl
      rw [commutatorElement_def]
      simpa only [mul_assoc] using L.mul_mem hconj (L.inv_mem hl)
    exact ⟨hPmem, hLmem⟩
  have hcomm_eq_bot : ⁅P, L⁆ = ⊥ := eq_bot_iff.mpr (hcomm_le.trans_eq hPLbot)
  have hPcent : P ≤ Subgroup.centralizer (L : Set (MulAut M)) :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm_eq_bot
  have hPle : P ≤ Subgroup.centralizer (L : Set (MulAut M)) ⊓ Y := le_inf hPcent hPY
  have hbot : (Subgroup.centralizer (L : Set (MulAut M)) ⊓ Y) ⊓ P = ⊥ :=
    LargeExtraspecial.S4.inf_eq_bot_of_odd_of_isPGroup
      (F := Subgroup.centralizer (L : Set (MulAut M)) ⊓ Y) (P := P) hC hP2
  rwa [inf_eq_right.mpr hPle] at hbot

theorem w1369_isKGroup_secSub {Y A : Subgroup (MulAut W)} {U Z : Subgroup W}
    (hY : CFSG.Open.IsKGroup ↥Y) (hA : A ≤ Y) (hstab : StabPair A U Z) :
    CFSG.IsKGroup ↥(secSub U Z A) := by
  have hAU : A ≤ stabSub U := fun a ha =>
    mem_stabSub_of_invariant (hstab a ha).1 (inv_mem_of_forall_mem a (hstab a ha).1)
  have hAZ : A ≤ stabSub Z := fun a ha =>
    mem_stabSub_of_invariant (hstab a ha).2 (inv_mem_of_forall_mem a (hstab a ha).2)
  let f : ↥A →* ↥(secSub U Z A) :=
    (B5.secHom A hAU hAZ).codRestrict (secSub U Z A) (fun a => by
      change (B5.secHom A hAU hAZ) a ∈ autSec A U Z
      rw [← B5.range_secHom A hAU hAZ]
      exact MonoidHom.mem_range.mpr ⟨a, rfl⟩)
  have hf : Function.Surjective f := by
    intro y
    have hy : (y : MulAut (Sect U Z)) ∈ (B5.secHom A hAU hAZ).range := by
      rw [B5.range_secHom A hAU hAZ]
      exact y.2
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp hy
    exact ⟨a, Subtype.ext ha⟩
  have hA_K : CFSG.Open.IsKGroup ↥A := CFSG.Open.IsKGroup.of_le hY hA
  have hsec : CFSG.Open.IsKGroup ↥(secSub U Z A) :=
    CFSG.Open.IsKGroup.of_surjective hA_K f hf
  have hsec' : CFSG.KCore.KGroupNonab CFSG.Assembly.InCatalog ↥(secSub U Z A) := hsec
  exact hsec'.kGroupAllSimple CFSG.Assembly.inCatalog_isoInvariant
    CFSG.Assembly.inCatalog_containsAbelianSimple

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps136
