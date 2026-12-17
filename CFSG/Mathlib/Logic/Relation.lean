module

public import Mathlib.Logic.Relation
public import Init.Core

/-!
# Supplementary lemmas for `Mathlib.Logic.Relation`

Lemmas about notions from `Mathlib.Logic.Relation` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem eqvGen_map {X : Type*} {r : X → X → Prop} (f : X → X)
    (hf : ∀ x y, r x y → r (f x) (f y)) {x y : X} (h : Relation.EqvGen r x y) :
    Relation.EqvGen r (f x) (f y) := by
  induction h with
  | rel x y h => exact .rel _ _ (hf x y h)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem reflTransGen_symm {α : Type*} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hs _ _ hbc) ih

theorem tenLinAux_reflTransGen_symm {α : Type} {r : α → α → Prop} (hr : ∀ x y, r x y → r y x) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

section

theorem ggQ2mcr_reflTransGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (h : ∀ a b, r a b → s (f a) (f b)) :
    ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen s (f a) (f b) := by
  intro a b hab
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih => exact ih.tail (h _ _ hbc)

lemma ggQ2wd_reflTransGen_eq {α R : Type*} (r : α → α → Prop) (g : α → R)
    (hstep : ∀ a b, r a b → g a = g b) {a b : α} (h : Relation.ReflTransGen r a b) :
    g a = g b := by
  induction h with
  | refl => rfl
  | tail hab hbc ih => exact ih.trans (hstep _ _ hbc)

lemma l04fD1_eqvGen_of_reflTransGen {ι α : Type*} (f : ι → α) {rel : ι → ι → Prop}
    {p : α → α → Prop} (h : ∀ a b, rel a b → p (f a) (f b)) {a b : ι}
    (hab : Relation.ReflTransGen rel a b) : Relation.EqvGen p (f a) (f b) := by
  induction hab with
  | refl => exact Relation.EqvGen.refl _
  | tail hab hbc ih =>
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (h _ _ hbc))

lemma l04fD2_eqvGen_mem {α : Type*} {S : Set α} {R : α → α → Prop}
    (hR : ∀ {x y : α}, R x y → x ∈ S ∧ y ∈ S) :
    ∀ {x y : α}, Relation.EqvGen R x y → (x ∈ S ↔ y ∈ S) := by
  intro x y h
  exact Relation.EqvGen.rec (motive := fun a b _ => a ∈ S ↔ b ∈ S)
    (fun a b hab => ⟨fun _ => (hR hab).2, fun _ => (hR hab).1⟩)
    (fun a => Iff.rfl)
    (fun a b hab ih => ih.symm)
    (fun a b c hab hbc ihab ihbc => ihab.trans ihbc)
    h

theorem l05nC2c_reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ a b, r a b → r b a) :
    ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
  intro a b h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih => exact (Relation.ReflTransGen.single (hsymm _ _ hbc)).trans ih

theorem lr7ef_reflTransGen_of_closed {α : Type*} {r : α → α → Prop} {P : α → Prop}
    {a : α} (hcl : ∀ x y, P x → r x y → P y) (ha : P a) :
    ∀ b, Relation.ReflTransGen r a b → P b := by
  intro b hb
  induction hb with
  | refl => exact ha
  | tail hprev hr ih => exact hcl _ _ ih hr

theorem rtg_map_of {α β : Type*} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → p (f a) (f b)) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen p (f a) (f b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hf _ _ hbc)

end

end CFSG
