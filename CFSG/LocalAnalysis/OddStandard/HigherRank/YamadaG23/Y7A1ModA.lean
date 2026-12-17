module

public import Mathlib.Tactic.Group
public import Aesop.Frontend
public import Aesop.Frontend.Basic
public import Mathlib.Init
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.OddStandard.HigherRank.YamadaG23

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]

theorem y7a_commhom {A V W Z : Subgroup G} {t : G} [hZ : (Z.subgroupOf A).Normal]
    (hAV : ∀ a ∈ A, ∀ v ∈ V, a * v = v * a) (_hVV : ∀ v ∈ V, ∀ v' ∈ V, v * v' = v' * v)
    (hAA : ∀ a ∈ A, ∀ a' ∈ A, ⁅a, a'⁆ ∈ V) (hAVZ : A ⊓ V = Z)
    (hWAV : ∀ m ∈ W, ∀ x ∈ A ⊔ V, ⁅m, x⁆ ∈ V) (hmt : ∀ m ∈ W, ⁅m, t⁆ ∈ A ⊔ V) :
    ∃ f : ↥W →* ↥A ⧸ Z.subgroupOf A,
      (∀ (m : ↥W) (a : ↥A), (a : G)⁻¹ * ⁅(m : G), t⁆ ∈ V → f m = (a : ↥A ⧸ Z.subgroupOf A)) ∧
      ∀ m : ↥W, ∃ a : ↥A, (a : G)⁻¹ * ⁅(m : G), t⁆ ∈ V := by
  classical
  have hex : ∀ m : ↥W, ∃ a : ↥A, (a : G)⁻¹ * ⁅(m : G), t⁆ ∈ V := by
    intro m
    obtain ⟨a, ha, v, hv, huv⟩ := exists_mul_of_mem_sup_of_comm hAV (hmt (m : G) m.2)
    refine ⟨⟨a, ha⟩, ?_⟩
    have hv' : (a : G)⁻¹ * (a * v) = v := by group
    rw [huv, hv']
    exact hv
  have hex' := hex
  choose aM haM using hex
  have huniq : ∀ (m : ↥W) (a a' : ↥A),
      (a : G)⁻¹ * ⁅(m : G), t⁆ ∈ V → (a' : G)⁻¹ * ⁅(m : G), t⁆ ∈ V →
      (a : ↥A ⧸ Z.subgroupOf A) = (a' : ↥A ⧸ Z.subgroupOf A) := by
    intro m a a' ha ha'
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have hmemV : (a : G)⁻¹ * (a' : G) ∈ V := by
      have h1 : ((a : G)⁻¹ * ⁅(m : G), t⁆) * ((a' : G)⁻¹ * ⁅(m : G), t⁆)⁻¹ ∈ V :=
        V.mul_mem ha (V.inv_mem ha')
      have h2 : ((a : G)⁻¹ * ⁅(m : G), t⁆) * ((a' : G)⁻¹ * ⁅(m : G), t⁆)⁻¹
          = (a : G)⁻¹ * (a' : G) := by group
      rwa [h2] at h1
    have hmemA : (a : G)⁻¹ * (a' : G) ∈ A :=
      A.mul_mem (A.inv_mem a.2) a'.2
    have hmemZ : (a : G)⁻¹ * (a' : G) ∈ Z := by
      rw [← hAVZ]
      exact ⟨hmemA, hmemV⟩
    simpa using hmemZ
  have hclass_comm : ∀ a a' : ↥A,
      ((a' * a : ↥A) : ↥A ⧸ Z.subgroupOf A) = ((a * a' : ↥A) : ↥A ⧸ Z.subgroupOf A) := by
    intro a a'
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have hmemV : (a : G)⁻¹ * (a' : G)⁻¹ * (a : G) * (a' : G) ∈ V := by
      have hdV : (a' : G)⁻¹ * (a : G) * (a' : G) * (a : G)⁻¹ ∈ V := by
        have h1 : (a' : G)⁻¹ * (a : G) * (a' : G) * (a : G)⁻¹
            = (a' : G)⁻¹ * ⁅(a : G), (a' : G)⁆ * (a' : G) := by
          rw [commutatorElement_def]; group
        rw [h1, conj_eq_of_commute (hAV a' a'.2 _ (hAA a a.2 a' a'.2))]
        exact hAA a a.2 a' a'.2
      have h2 : (a : G)⁻¹ * (a' : G)⁻¹ * (a : G) * (a' : G)
          = (a : G)⁻¹ * ((a' : G)⁻¹ * (a : G) * (a' : G) * (a : G)⁻¹) * (a : G) := by
        group
      rw [h2, conj_eq_of_commute (hAV a a.2 _ hdV)]
      exact hdV
    have hmemA : (a : G)⁻¹ * (a' : G)⁻¹ * (a : G) * (a' : G) ∈ A :=
      A.mul_mem (A.mul_mem (A.mul_mem (A.inv_mem a.2) (A.inv_mem a'.2)) a.2) a'.2
    have hmemZ : (a : G)⁻¹ * (a' : G)⁻¹ * (a : G) * (a' : G) ∈ Z := by
      rw [← hAVZ]
      exact ⟨hmemA, hmemV⟩
    simpa [mul_assoc] using hmemZ
  refine ⟨MonoidHom.mk' (fun m : ↥W => ((aM m : ↥A) : ↥A ⧸ Z.subgroupOf A)) ?_, ?_, hex'⟩
  · intro m m'
    have hprop : ((aM m' * aM m : ↥A) : G)⁻¹ * ⁅((m * m' : ↥W) : G), t⁆ ∈ V := by
      simp only [Subgroup.coe_mul]
      set a : G := (aM m : G) with ha_def
      set a' : G := (aM m' : G) with ha'_def
      set u : G := ⁅(m : G), t⁆ with hu_def
      set u' : G := ⁅(m' : G), t⁆ with hu'_def
      set w : G := ⁅(m : G), u'⁆ with hw_def
      set v : G := a⁻¹ * u with hv_def
      set v' : G := a'⁻¹ * u' with hv'_def
      have ha : a⁻¹ * u ∈ V := by simpa [ha_def, hu_def] using haM m
      have ha' : a'⁻¹ * u' ∈ V := by simpa [ha'_def, hu'_def] using haM m'
      have hv : v ∈ V := by simpa [hv_def] using ha
      have hv' : v' ∈ V := by simpa [hv'_def] using ha'
      have hmemA : a ∈ A := by simp [ha_def]
      have hmemA' : a' ∈ A := by simp [ha'_def]
      have hmemAV : u' ∈ A ⊔ V := by simpa [hu'_def] using hmt m' m'.2
      have hw : w ∈ V := by
        rw [hw_def]
        exact hWAV m m.2 u' hmemAV
      have hcomm1 : w * a' = a' * w := (hAV a' hmemA' w hw).symm
      have hcomm2 : v' * a = a * v' := (hAV a hmemA v' hv').symm
      have hcomm3 : w * a = a * w := (hAV a hmemA w hw).symm
      have hkey : ⁅(m : G) * (m' : G), t⁆ = w * a' * v' * a * v := by
        rw [hw_def, hv_def, hv'_def, hu_def, hu'_def, ha_def, ha'_def]
        simp only [commutatorElement_def]
        group
      have hkey2 : (a' * a)⁻¹ * (w * a' * v' * a * v) = w * v' * v := by
        calc (a' * a)⁻¹ * (w * a' * v' * a * v)
            = a⁻¹ * a'⁻¹ * (w * a') * v' * a * v := by group
          _ = a⁻¹ * a'⁻¹ * (a' * w) * v' * a * v := by rw [hcomm1]
          _ = a⁻¹ * a'⁻¹ * a' * w * (v' * a) * v := by group
          _ = a⁻¹ * a'⁻¹ * a' * w * (a * v') * v := by rw [hcomm2]
          _ = a⁻¹ * (w * a) * v' * v := by group
          _ = a⁻¹ * (a * w) * v' * v := by rw [hcomm3]
          _ = w * v' * v := by group
      have hgoal : (a' * a)⁻¹ * ⁅(m : G) * (m' : G), t⁆ ∈ V := by
        rw [hkey, hkey2]
        exact V.mul_mem (V.mul_mem hw hv') hv
      simpa [ha_def, ha'_def] using hgoal
    have h1 : ((aM (m * m') : ↥A) : ↥A ⧸ Z.subgroupOf A)
        = ((aM m' * aM m : ↥A) : ↥A ⧸ Z.subgroupOf A) :=
      huniq (m * m') (aM (m * m')) (aM m' * aM m) (haM (m * m')) hprop
    have h2 : ((aM m' * aM m : ↥A) : ↥A ⧸ Z.subgroupOf A)
        = ((aM m * aM m' : ↥A) : ↥A ⧸ Z.subgroupOf A) :=
      hclass_comm (aM m) (aM m')
    rw [h1, h2]
    rfl
  · intro m a ha
    exact huniq m (aM m) a (haM m) ha

end CFSG.OddStandard.HigherRank.YamadaG23
