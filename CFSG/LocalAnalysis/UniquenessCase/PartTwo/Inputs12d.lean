module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.DefsModule

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup

section Vocabulary

variable {W : Type*} [CommGroup W]

@[expose] def SecIsoOn (X : Subgroup (MulAut W)) (A A₀ B B₀ : Subgroup W) : Prop :=
  A₀ ≤ A ∧ B₀ ≤ B ∧ StableUnder X A ∧ StableUnder X A₀ ∧ StableUnder X B ∧ StableUnder X B₀ ∧
    ∃ β : ↥A →* W, (∀ a : ↥A, β a ∈ B) ∧ (∀ a : ↥A, β a ∈ B₀ ↔ (a : W) ∈ A₀) ∧
      (∀ b ∈ B, ∃ a : ↥A, β a * b⁻¹ ∈ B₀) ∧
      ∀ x ∈ X, ∀ a a' : ↥A, (a' : W) = x a → β a' * (x (β a))⁻¹ ∈ B₀

@[expose] def IsIndivisible (Y : Subgroup (MulAut W)) : Prop :=
  ∀ U₁ U₂ : Subgroup W, StableUnder Y U₁ → StableUnder Y U₂ → U₁ ⊔ U₂ = ⊤ → U₁ = ⊤ ∨ U₂ = ⊤

@[expose] def IsBasicModule (Y : Subgroup (MulAut W)) : Prop :=
  IsIndivisible Y ∧
    ∀ U : Subgroup W, StableUnder Y U → (∀ y ∈ Y, (∀ u ∈ U, y u = u) → y = 1) → U = ⊤

@[expose] def IrrSpanTrans (Y H : Subgroup (MulAut W)) : Prop :=
  (⨆ I ∈ irrSet H, I) = ⊤ ∧
    ∀ I ∈ irrSet H, ∀ J ∈ irrSet H, ∃ g ∈ Y,
      SecIsoOn H (I.map (g : MulAut W).toMonoidHom ⊔ fixV H) (fixV H) (J ⊔ fixV H) (fixV H)

end Vocabulary

@[expose] def W4Lem12_5 : Prop :=
  ∀ (W : Type) [CommGroup W] [Finite W], (∀ w : W, w ^ 2 = 1) →
    ∀ Y : Subgroup (MulAut W),
      (∀ P : Subgroup (MulAut W), P ≤ Y → (P.subgroupOf Y).Normal → IsPGroup 2 P → P = ⊥) →
      IsBasicModule Y →
      ∀ H : Subgroup (MulAut W), H ≠ ⊥ → H ≤ Y → (H.subgroupOf Y).Normal →
        (Odd (Nat.card H) → IrrSpanTrans Y H) ∧
        ∀ L : Subgroup (MulAut W), IsComponentOf L Y →
          H = ⨆ φ ∈ Y, L.map (MulAut.conj φ).toMonoidHom →
            IrrSpanTrans Y H ∧ (⨆ I ∈ irrSet L, I) ⊔ fixV L = ⊤

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public lemma s16e_e9_ptStab_eq_of_secIsoOn {L : Subgroup (MulAut W)} {I J : Subgroup W}
    (h : SecIsoOn L I ⊥ J ⊥) : L ⊓ centSub I = L ⊓ centSub J := by
  rcases h with ⟨-, -, hstabI, -, hstabJ, -, β, hβJ, hβker, hβsurj, hβint⟩
  have hβinj : Function.Injective β := by
    intro a b hab
    have h1 : a * b⁻¹ = 1 := by
      have hb : β (a * b⁻¹) ∈ (⊥ : Subgroup W) := by
        rw [Subgroup.mem_bot, map_mul, map_inv, hab, mul_inv_cancel]
      exact Subtype.ext (Subgroup.mem_bot.mp ((hβker (a * b⁻¹)).mp hb))
    exact mul_inv_eq_one.mp h1
  ext x
  rw [Subgroup.mem_inf, Subgroup.mem_inf]
  constructor
  · rintro ⟨hxL, hxI⟩
    refine ⟨hxL, ?_⟩
    rw [mem_centSub] at hxI ⊢
    intro y hy
    obtain ⟨a, ha⟩ := hβsurj y hy
    rw [Subgroup.mem_bot, mul_inv_eq_one] at ha
    rw [← ha]
    have hxa : x a ∈ I := hstabI x hxL a a.2
    have hkey := hβint x hxL a ⟨x a, hxa⟩ rfl
    rw [Subgroup.mem_bot, mul_inv_eq_one] at hkey
    rw [← hkey]
    congr 1
    exact Subtype.ext (hxI a a.2)
  · rintro ⟨hxL, hxJ⟩
    refine ⟨hxL, ?_⟩
    rw [mem_centSub] at hxJ ⊢
    intro a ha
    have hxa : x a ∈ I := hstabI x hxL a ha
    have hkey := hβint x hxL ⟨a, ha⟩ ⟨x a, hxa⟩ rfl
    rw [Subgroup.mem_bot, mul_inv_eq_one] at hkey
    have h1 : β ⟨x a, hxa⟩ = β ⟨a, ha⟩ := by
      rw [hkey, hxJ (β ⟨a, ha⟩) (hβJ ⟨a, ha⟩)]
    exact congrArg Subtype.val (hβinj h1)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem w16g_secIsoOn_symm {X : Subgroup (MulAut W)} {A B : Subgroup W}
    (h : SecIsoOn X A ⊥ B ⊥) : SecIsoOn X B ⊥ A ⊥ := by
  classical
  obtain ⟨-, -, hSA, -, hSB, -, β, hβB, hβiff, hβsurj, hβeq⟩ := h
  have hβone : ∀ a : ↥A, β a = 1 ↔ (a : W) = 1 := fun a => by simpa using hβiff a
  have hβinj : Function.Injective β := by
    intro a b hab
    have h1 : β (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab, mul_inv_cancel]
    have h2 : ((a * b⁻¹ : ↥A) : W) = 1 := (hβone (a * b⁻¹)).mp h1
    exact Subtype.ext (mul_inv_eq_one.mp h2)
  have haux : ∀ b : ↥B, ∃ a : ↥A, β a = (b : W) := by
    intro b
    obtain ⟨a, ha⟩ := hβsurj (b : W) b.2
    exact ⟨a, mul_inv_eq_one.mp (by simpa using ha)⟩
  let aOf : ↥B → ↥A := fun b => Classical.choose (haux b)
  have haOf : ∀ b : ↥B, β (aOf b) = (b : W) := fun b => Classical.choose_spec (haux b)
  let γ : ↥B →* W :=
    { toFun := fun b => ((aOf b : ↥A) : W)
      map_one' := by
        have h1 : aOf 1 = 1 := by
          apply hβinj
          rw [haOf, map_one]
          rfl
        rw [h1]
        rfl
      map_mul' := by
        intro b b'
        have h1 : aOf (b * b') = aOf b * aOf b' := by
          apply hβinj
          rw [map_mul, haOf, haOf, haOf]
          rfl
        rw [h1]
        rfl }
  have hγ : ∀ b : ↥B, γ b = ((aOf b : ↥A) : W) := fun b => rfl
  refine ⟨bot_le, bot_le, hSB, w16g_stableUnder_bot, hSA, w16g_stableUnder_bot, γ, ?_, ?_,
    ?_, ?_⟩
  · intro b
    exact (aOf b).2
  · intro b
    rw [Subgroup.mem_bot, Subgroup.mem_bot, hγ]
    exact (hβone (aOf b)).symm.trans (by rw [haOf])
  · intro a ha
    refine ⟨⟨β ⟨a, ha⟩, hβB ⟨a, ha⟩⟩, ?_⟩
    have h1 : aOf ⟨β ⟨a, ha⟩, hβB ⟨a, ha⟩⟩ = ⟨a, ha⟩ := by
      apply hβinj
      rw [haOf]
    rw [hγ, h1, mul_inv_cancel]
    simp
  · intro x hx b b' hb'
    let a : ↥A := aOf b
    let a' : ↥A := aOf b'
    let a'' : ↥A := ⟨x (a : W), hSA x hx (a : W) a.2⟩
    have ha'' : (a'' : W) = x (a : W) := rfl
    have h1 : β a'' * (x (β a))⁻¹ ∈ ⊥ := hβeq x hx a a'' ha''
    have h2 : β a'' = x (β a) := mul_inv_eq_one.mp (by simpa using h1)
    have h3 : a'' = a' := by
      apply hβinj
      rw [h2, haOf b, haOf b']
      exact hb'.symm
    have h4 : ((aOf b' : ↥A) : W) = x ((aOf b : ↥A) : W) := by
      have h5 : (aOf b' : ↥A) = a'' := h3.symm
      rw [h5]
    have hgoal : γ b' * (x (γ b))⁻¹ = 1 := by
      rw [hγ b', hγ b, h4, mul_inv_cancel]
    simpa using hgoal

end CFSG.LocalAnalysis.WeakClosure81
