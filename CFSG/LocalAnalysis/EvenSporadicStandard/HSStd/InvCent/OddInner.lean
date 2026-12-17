module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import CFSG.LocalAnalysis.EvenSporadicStandard.SolomonRed.Out
import CFSG.LocalAnalysis.EvenSporadicStandard.SolomonRed.A6
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.EvenSporadicStandard.HSStd.InvCent

open Subgroup

@[expose] def OddInner (A : Type*) [Group A] : Prop :=
  ∀ σ : MulAut A, Odd (orderOf σ) → σ ∈ (MulAut.conj : A →* MulAut A).range

theorem OddInner.of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) (h : OddInner A) :
    OddInner B := by
  intro σ hodd
  let τ : MulAut A := MulAut.congr e.symm σ
  have hoddτ : Odd (orderOf τ) := by
    have h1 : orderOf τ = orderOf σ := MulEquiv.orderOf_eq (MulAut.congr e.symm) σ
    rwa [h1]
  obtain ⟨a, ha⟩ := h τ hoddτ
  refine ⟨e a, ?_⟩
  ext y
  have ha' := congrArg (fun φ : MulAut A => φ (e.symm y)) ha
  simp only [MulAut.conj_apply] at ha'
  have h2 : τ (e.symm y) = e.symm (σ y) := by
    show e.symm (σ ((e.symm).symm (e.symm y))) = e.symm (σ y)
    simp
  rw [h2] at ha'
  have h3 := congrArg e ha'
  simpa [MulAut.conj_apply] using h3

theorem oddInner_of_outSq {A : Type*} [Group A] (h : CFSG.EvenSporadicStandard.SolomonRed.OutSq A) :
    OddInner A := by
  intro σ hodd
  have hsq : σ * σ ∈ (MulAut.conj : A →* MulAut A).range := by
    obtain ⟨a, ha⟩ := h σ
    refine ⟨a, ?_⟩
    ext x
    simp only [MulAut.conj_apply, MulAut.mul_apply]
    exact (ha x).symm
  obtain ⟨m, hm⟩ := exists_pow_eq_pow_two_mul (pow_orderOf_eq_one σ) hodd 1
  have hσ : σ = (σ * σ) ^ m := by
    calc σ = σ ^ 1 := (pow_one σ).symm
      _ = σ ^ (2 * m) := hm
      _ = (σ ^ 2) ^ m := pow_mul σ 2 m
      _ = (σ * σ) ^ m := by rw [pow_two]
  rw [hσ]
  exact ((MulAut.conj : A →* MulAut A).range).pow_mem hsq m

theorem oddInner_alternatingGroup_six : OddInner (alternatingGroup (Fin 6)) :=
  oddInner_of_outSq CFSG.EvenSporadicStandard.SolomonRed.outSq_alternatingGroup_six

end CFSG.EvenSporadicStandard.HSStd.InvCent
