module

public import CFSG.Open.FusionDefs
public import CFSG.Open.StandardComponentRecognitionMilestoneDefs
public import CFSG.LocalAnalysis.EvenSporadicStandard.HSStd.Zassenhaus.Wreath
import CFSG.Mathlib.Data.ZMod.Defs
import CFSG.Shared.Mathlib.Algebra.Field.ZMod_2

public section

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA

open Subgroup Wreath

section Vocabulary

variable {G : Type*} [Group G]

abbrev Cen (a : G) : Subgroup G := centralizer ({a} : Set G)

theorem mem_Cen {a g : G} : g ∈ Cen a ↔ g * a = a * g :=
  mem_centralizer_singleton_iff

abbrev OQuot (H : Subgroup G) : Type _ := ↥H ⧸ Open.fusionOddCore ↥H

@[expose] def oMk (H : Subgroup G) : ↥H →* OQuot H := QuotientGroup.mk' _

@[expose] def derivedIn (A : Subgroup G) : Subgroup G := (commutator ↥A).map A.subtype

theorem derivedIn_le (A : Subgroup G) : derivedIn A ≤ A := by
  rintro _ ⟨a, -, rfl⟩
  exact a.2

abbrev Vsub (t u : G) : Subgroup G := zpowers t ⊔ zpowers u

theorem oMk_surjective (H : Subgroup G) : Function.Surjective (oMk H) :=
  QuotientGroup.mk'_surjective _

end Vocabulary

section OddCore

variable {G : Type*} [Group G]

theorem fusionOddCore_eq_standardComponentOddCore (H : Type*) [Group H] :
    Open.fusionOddCore H = Open.standardComponentOddCore H := rfl

theorem fusionOddCoreOf_eq (H : Subgroup G) :
    Open.fusionOddCoreOf H = (Open.fusionOddCore ↥H).map H.subtype := rfl

end OddCore

section SgnProd

open Equiv

@[expose] noncomputable def sgnProd : Wr2 (Perm (Fin 5)) →* ℤˣ :=
  SemidirectProduct.lift
    ((Perm.sign : Perm (Fin 5) →* ℤˣ).comp (MonoidHom.fst _ _) *
      (Perm.sign : Perm (Fin 5) →* ℤˣ).comp (MonoidHom.snd _ _))
    1 (by
      intro g
      ext ⟨a, b⟩
      simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MulEquiv.coe_toMonoidHom,
        MonoidHom.one_apply]
      obtain h | h := zmodTwo_cases g
      · subst h
        simp [swapHom]
      · subst h
        rw [swapHom_one']
        simp [swapEquiv, mul_comm])

theorem sgnProd_base (a b : Perm (Fin 5)) : sgnProd (base a b) = Perm.sign a * Perm.sign b := by
  simp [sgnProd, base]

theorem sgnProd_tau : sgnProd (tau : Wr2 (Perm (Fin 5))) = 1 := by
  simp [sgnProd, tau]

@[expose] noncomputable def DE4 : Subgroup (Wr2 (Perm (Fin 5))) := sgnProd.ker

theorem mem_DE4 {w : Wr2 (Perm (Fin 5))} : w ∈ DE4 ↔ sgnProd w = 1 := MonoidHom.mem_ker

end SgnProd

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA

end

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem mem_Vsub_iff {t u : G} (ht : t * t = 1) (hu : u * u = 1) (htu : t * u = u * t) {y : G} :
    y ∈ Vsub t u ↔ y = 1 ∨ y = t ∨ y = u ∨ y = t * u := by
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hui : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  have hut : u * t = t * u := htu.symm
  have e1 : t * (t * u) = u := by rw [← mul_assoc, ht, one_mul]
  have e2 : u * (t * u) = t := by rw [← mul_assoc, hut, mul_assoc, hu, mul_one]
  have e3 : t * u * t = u := by rw [mul_assoc, hut, ← mul_assoc, ht, one_mul]
  have e4 : t * u * u = t := by rw [mul_assoc, hu, mul_one]
  have e5 : t * u * (t * u) = 1 := by rw [← mul_assoc, e3, hu]
  constructor
  · intro hy
    let M : Subgroup G :=
      { carrier := {y | y = 1 ∨ y = t ∨ y = u ∨ y = t * u}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
            simp [ht, hu, hut, e1, e2, e3, e4, e5]
        inv_mem' := by
          rintro x (rfl | rfl | rfl | rfl)
          · simp
          · simp [hti]
          · simp [hui]
          · simp [mul_inv_rev, hti, hui, hut] }
    have hle : Vsub t u ≤ M :=
      sup_le ((zpowers_le).2 (Or.inr (Or.inl rfl))) ((zpowers_le).2 (Or.inr (Or.inr (Or.inl rfl))))
    exact hle hy
  · rintro (h | h | h | h) <;> subst h
    · exact one_mem _
    · exact Subgroup.mem_sup_left (mem_zpowers _)
    · exact Subgroup.mem_sup_right (mem_zpowers _)
    · exact mul_mem (Subgroup.mem_sup_left (mem_zpowers _)) (Subgroup.mem_sup_right (mem_zpowers _))

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem commute_Vsub {t u c : G} (h1 : c * t = t * c) (h2 : c * u = u * c) :
    ∀ y ∈ Vsub t u, c * y = y * c := by
  have hle : Vsub t u ≤ Cen c :=
    sup_le ((zpowers_le).2 (mem_Cen.2 h1.symm)) ((zpowers_le).2 (mem_Cen.2 h2.symm))
  intro y hy
  exact (mem_Cen.1 (hle hy)).symm

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem mem_centralizer_Vsub {t u c : G} :
    c ∈ centralizer ((Vsub t u : Subgroup G) : Set G) ↔ c * t = t * c ∧ c * u = u * c := by
  constructor
  · intro hc
    exact ⟨(mem_centralizer_iff.1 hc t (Subgroup.mem_sup_left (mem_zpowers t))).symm,
      (mem_centralizer_iff.1 hc u (Subgroup.mem_sup_right (mem_zpowers u))).symm⟩
  · rintro ⟨h1, h2⟩
    exact mem_centralizer_iff.2 fun y hy => (commute_Vsub h1 h2 y hy).symm

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA
