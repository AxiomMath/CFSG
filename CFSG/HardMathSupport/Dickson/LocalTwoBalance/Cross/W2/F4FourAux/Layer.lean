module

public import CFSG.HardMathSupport.Timmesfeld.CrossChar.Basic
public import CFSG.HardMathSupport.Timmesfeld.CrossChar.Families
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.Algebra.Group.End

public section

namespace CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2

open Subgroup CFSG.Open CFSG.HardMathSupport.Solomon.LocalBalance
  CFSG.HardMathSupport.Timmesfeld.CrossChar
open scoped commutatorElement

variable {C : Type*} [Group C]

theorem isComponent_image_derivedCentralizer
    (hinj : Function.Injective (MulAut.conj : C →* MulAut C)) {H : Subgroup (MulAut C)}
    (hH : innerAut C ≤ H) (x : C)
    (hq : CFSG.IsQuasisimple
      (⁅centralizer ({x} : Set C), centralizer ({x} : Set C)⁆ : Subgroup C)) :
    (⁅centralizer ({x} : Set C), centralizer ({x} : Set C)⁆.map
        (MulAut.conj : C →* MulAut C)) ≤
        H ⊓ centralizer ({MulAut.conj x} : Set (MulAut C)) ∧
      CFSG.IsComponent
        (((⁅centralizer ({x} : Set C), centralizer ({x} : Set C)⁆).map
          (MulAut.conj : C →* MulAut C)).subgroupOf
            (H ⊓ centralizer ({MulAut.conj x} : Set (MulAut C)))) := by
  set R : Subgroup C := ⁅centralizer ({x} : Set C), centralizer ({x} : Set C)⁆ with hR
  set M : Subgroup (MulAut C) := H ⊓ centralizer ({MulAut.conj x} : Set (MulAut C)) with hM
  have hRD : R ≤ centralizer ({x} : Set C) := derivedCentralizer_le x
  have hRM : R.map (MulAut.conj : C →* MulAut C) ≤ M := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨hH ⟨r, rfl⟩, mem_centralizer_singleton_iff.2 ?_⟩
    have := mem_centralizer_singleton_iff.1 (hRD hr)
    rw [commute_iff_eq, ← map_mul, ← map_mul, this.eq]
  refine ⟨hRM, CFSG.LocalCores.isQuasisimple_of_mulEquiv
    ((Subgroup.equivMapOfInjective R (MulAut.conj : C →* MulAut C) hinj).trans
      (Subgroup.subgroupOfEquivOfLe hRM).symm) hq, ?_⟩
  have hN : ((R.map (MulAut.conj : C →* MulAut C)).subgroupOf M).Normal := by
    refine ⟨fun n hn m => ?_⟩
    obtain ⟨r, hr, hrn⟩ := hn
    have hmx : (m : MulAut C) x = x := by
      apply hinj
      have h1 := mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 m.2).2
      rw [← Fischer.mul_conj_mul_inv, h1, mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨(m : MulAut C) r, apply_mem_derivedCentralizer hmx hr, ?_⟩
    change MulAut.conj ((m : MulAut C) r) = (m : MulAut C) * ((n : M) : MulAut C) * (m : MulAut C)⁻¹
    rw [← Fischer.mul_conj_mul_inv, hrn]
    rfl
  exact hN.isSubnormal

theorem fixes_of_mem_localDeltaIn [Finite C] {p : ℕ} (hp : p.Prime)
    (hinj : Function.Injective (MulAut.conj : C →* MulAut C)) {H E : Subgroup (MulAut C)}
    (hH : innerAut C ≤ H) {z : MulAut C} (hz : z ∈ localDeltaIn p H E) {b : C}
    (hbE : MulAut.conj b ∈ E) (hb1 : b ≠ 1)
    (hq : CFSG.IsQuasisimple
      (⁅centralizer ({b} : Set C), centralizer ({b} : Set C)⁆ : Subgroup C))
    (hpR : ¬ Nat.Coprime p
      (Nat.card (⁅centralizer ({b} : Set C), centralizer ({b} : Set C)⁆ : Subgroup C))) :
    z b = b ∧ ∀ r ∈ ⁅centralizer ({b} : Set C), centralizer ({b} : Set C)⁆, z r = r := by
  have hb1' : MulAut.conj b ≠ 1 := fun h => hb1 (hinj (by rw [h, map_one]))
  obtain ⟨hTC, hcomp⟩ := isComponent_image_derivedCentralizer hinj hH b hq
  have hle := le_fixSub_of_component hp hinj hz hbE hb1' hTC hcomp hpR
  refine ⟨mem_fixSub_of_commute hinj (commute_of_mem_localDeltaIn hz hbE), fun r hr => ?_⟩
  exact hle hr

end CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2
