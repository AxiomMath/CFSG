module

public import CFSG.CGT.PushingUpLit.CGT6.Emb5CompY
public import CFSG.CGT.PushingUpLit.CGT6.Emb5FourT
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.Nilpotent
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Shared.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore_2

public section

namespace CFSG.CGT.PushingUpLit.CGT6

open CFSG

section Fitting

variable {X : Type*} [Group X] [Finite X]

theorem fitting_eq_pCore_sup (p : ℕ) [Fact p.Prime] :
    fittingSubgroup X = pCore p X ⊔
      (pPrimeCore p ↥(fittingSubgroup X)).map (fittingSubgroup X).subtype := by
  set F := fittingSubgroup X with hF
  apply le_antisymm
  · have h1 : (⊤ : Subgroup ↥F) ≤ pCore p ↥F ⊔ pPrimeCore p ↥F :=
      GorensteinWalter.top_le_pCore_sup_pPrimeCore inferInstance
    have h2 : (⊤ : Subgroup ↥F).map F.subtype ≤
        (pCore p ↥F).map F.subtype ⊔ (pPrimeCore p ↥F).map F.subtype := by
      rw [← Subgroup.map_sup]
      exact Subgroup.map_mono h1
    have h4 : (pCore p ↥F).map F.subtype ≤ pCore p X :=
      RouteC.routeC_pCore_map_le_of_isSubnormal (Subgroup.Normal.isSubnormal inferInstance)
    intro x hx
    have hxm : x ∈ (⊤ : Subgroup ↥F).map F.subtype := ⟨⟨x, hx⟩, trivial, rfl⟩
    exact (sup_le_sup_right h4 _) (h2 hxm)
  · exact sup_le (pCore_le_fitting X p) (Subgroup.map_subtype_le _)

theorem exists_fitting_decomp (h2 : pCore 2 X = ⊥) :
    ∃ M : Subgroup X, M.Characteristic ∧ Nat.Coprime (Nat.card ↥M) 6 ∧
      fittingSubgroup X = pCore 3 X ⊔ M := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set F := fittingSubgroup X with hF
  have hFn : F.Normal := inferInstance
  have hM' : (pPrimeCore 3 ↥F).map F.subtype ≤ pPrimeCore 3 X ⊓ F := by
    refine le_inf ?_ (Subgroup.map_subtype_le _)
    have hnormal : ((pPrimeCore 3 ↥F).map F.subtype).Normal :=
      ⟨fun n hn g => conj_mem_map_of_characteristic' (X := F) (D := pPrimeCore 3 ↥F)
        ((Subgroup.normalizer_eq_top_iff.mpr hFn).symm ▸ Subgroup.mem_top g) hn⟩
    have hcop : Nat.Coprime 3 (Nat.card ↥((pPrimeCore 3 ↥F).map F.subtype)) := by
      rw [Subgroup.card_map_of_injective F.subtype_injective]
      exact pPrimeCore_coprime_card
    exact le_sSup ⟨hnormal, hcop⟩
  refine ⟨pPrimeCore 3 X ⊓ F, inferInstance, ?_, ?_⟩
  · have h3 : Nat.Coprime 3 (Nat.card ↥(pPrimeCore 3 X)) := pPrimeCore_coprime_card
    have hodd : Odd (Nat.card ↥F) := ThmOne.odd_card_fittingSubgroup_of_pCore_two_eq_bot h2
    have hd1 : Nat.card ↥(pPrimeCore 3 X ⊓ F) ∣ Nat.card ↥(pPrimeCore 3 X) :=
      Subgroup.card_dvd_of_le inf_le_left
    have hd2 : Nat.card ↥(pPrimeCore 3 X ⊓ F) ∣ Nat.card ↥F := Subgroup.card_dvd_of_le inf_le_right
    have hc3 : Nat.Coprime (Nat.card ↥(pPrimeCore 3 X ⊓ F)) 3 :=
      Nat.Coprime.coprime_dvd_left hd1 h3.symm
    have hc2 : Nat.Coprime (Nat.card ↥(pPrimeCore 3 X ⊓ F)) 2 :=
      Nat.Coprime.coprime_dvd_left hd2 (Nat.coprime_two_left.mpr hodd).symm
    exact Nat.Coprime.mul_right hc2 hc3
  · apply le_antisymm
    · calc F = pCore 3 X ⊔ (pPrimeCore 3 ↥F).map F.subtype := fitting_eq_pCore_sup 3
        _ ≤ pCore 3 X ⊔ (pPrimeCore 3 X ⊓ F) := sup_le_sup_left hM' _
    · exact sup_le (pCore_le_fitting X 3) inf_le_right

end Fitting

section Layer

variable {A Γ : Type*} [Group A] [Group Γ]

theorem layer_eq_bot (f : A →* Γ) (hf : Function.Injective f) (hn : f.range.Normal)
    (hcent : ∀ L : Subgroup Γ, CFSG.IsComponent L → ∀ a : A, ∀ l ∈ L, f a * l = l * f a) :
    CFSG.layer A = ⊥ := by
  refine sSup_eq_bot.mpr fun K hK => ?_
  exfalso
  have hKc := GH74.GLS.Stage1.Thm3.Sec6.L65.isComponent_map_of_injective_of_normal f hf hn hK
  obtain ⟨a, b, hab⟩ := HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_exists_noncomm hK.1
  apply hab
  apply Subtype.ext
  apply hf
  have := hcent _ hKc (b : A) (f a) ⟨a, a.2, rfl⟩
  simp only [Subgroup.coe_mul, map_mul]
  exact this.symm

end Layer

end CFSG.CGT.PushingUpLit.CGT6
