module

public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.FreeModule.PID`

Lemmas about notions from `Mathlib.LinearAlgebra.FreeModule.PID` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma finrank_range_add_of_orth {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] {a b : Matrix ι ι F} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hab : a * b = 0) (hba : b * a = 0) :
    Module.finrank F (LinearMap.range (Matrix.toLin' (a + b))) =
      Module.finrank F (LinearMap.range (Matrix.toLin' a)) +
        Module.finrank F (LinearMap.range (Matrix.toLin' b)) := by
  have hp : LinearMap.range (Matrix.toLin' a) ≤ LinearMap.range (Matrix.toLin' (a + b)) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨Matrix.toLin' a y, ?_⟩
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.add_mul, Matrix.mulVec_mulVec,
      ha.eq, hba, add_zero]
  have hq : LinearMap.range (Matrix.toLin' b) ≤ LinearMap.range (Matrix.toLin' (a + b)) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨Matrix.toLin' b y, ?_⟩
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.add_mul, Matrix.mulVec_mulVec,
      hb.eq, hab, zero_add]
  have hsup : LinearMap.range (Matrix.toLin' (a + b)) =
      LinearMap.range (Matrix.toLin' a) ⊔ LinearMap.range (Matrix.toLin' b) := by
    refine le_antisymm ?_ (sup_le hp hq)
    rintro _ ⟨y, rfl⟩
    change Matrix.mulVec (a + b) y ∈
      LinearMap.range (Matrix.toLin' a) ⊔ LinearMap.range (Matrix.toLin' b)
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨y, by rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]⟩
      ⟨y, by rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]⟩
  have hdisj : LinearMap.range (Matrix.toLin' a) ⊓ LinearMap.range (Matrix.toLin' b) = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨⟨z, rfl⟩, w, hw⟩
    have h1 : Matrix.mulVec a (Matrix.mulVec a z) = 0 := by
      rw [← Matrix.mulVecLin_apply a z, ← Matrix.toLin'_apply', ← hw, Matrix.toLin'_apply',
        Matrix.mulVecLin_apply b w, Matrix.mulVec_mulVec, hab, Matrix.zero_mulVec]
    have h2 : Matrix.mulVec a (Matrix.mulVec a z) = Matrix.mulVec a z := by
      rw [Matrix.mulVec_mulVec, ha.eq]
    rw [h2] at h1
    exact h1
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (Matrix.toLin' a))
    (LinearMap.range (Matrix.toLin' b))
  rw [hdisj, ← hsup] at hfin
  simp only [finrank_bot, add_zero] at hfin
  omega

lemma ggJSt1_finrank_range_toLin'_ne_zero {K : Type} [Field K] {m : Type}
    [Fintype m] [DecidableEq m] {e : Matrix m m K} (he : e ≠ 0) :
    Module.finrank K (LinearMap.range (Matrix.toLin' e)) ≠ 0 := by
  intro h0
  have : Subsingleton ↥(LinearMap.range (Matrix.toLin' e)) := (Module.finrank_zero_iff).mp h0
  have hbot : LinearMap.range (Matrix.toLin' e) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨v, hv⟩ : ↥(LinearMap.range (Matrix.toLin' e))) ⟨0, Submodule.zero_mem _⟩)
  rw [LinearMap.range_eq_bot] at hbot
  exact he (Matrix.toLin'.injective (hbot.trans (map_zero Matrix.toLin').symm))

lemma nbrPSUx_rank_lt {n : ℕ} {F : Type} [Field F]
    {a b : Matrix (Fin n) (Fin n) F} (ha : IsIdempotentElem a) (hab : a * b = a)
    (hba : b * a = a) (hne : a ≠ b) :
    Module.finrank F (LinearMap.range (Matrix.toLin' a)) <
      Module.finrank F (LinearMap.range (Matrix.toLin' b)) := by
  have hle : LinearMap.range (Matrix.toLin' a) ≤ LinearMap.range (Matrix.toLin' b) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨Matrix.toLin' a y, by
      simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, hba]⟩
  have hlt : LinearMap.range (Matrix.toLin' a) < LinearMap.range (Matrix.toLin' b) := by
    refine lt_of_le_of_ne hle fun heq => hne ?_
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    have hx : Matrix.toLin' b x ∈ LinearMap.range (Matrix.toLin' a) := by
      rw [heq]
      exact ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hx
    have h1 : Matrix.toLin' a (Matrix.toLin' b x) = Matrix.toLin' a x := by
      simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, hab]
    have h2 : Matrix.toLin' a (Matrix.toLin' a z) = Matrix.toLin' a z := by
      simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, ha.eq]
    rw [← h1, ← hz, h2]
  exact Submodule.finrank_lt_finrank_of_lt hlt

lemma rank_lt_of_mul_eq {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {a b : Matrix ι ι F} (ha : IsIdempotentElem a) (hab : a * b = a) (hba : b * a = a)
    (hne : a ≠ b) :
    Module.finrank F (LinearMap.range (Matrix.toLin' a)) <
      Module.finrank F (LinearMap.range (Matrix.toLin' b)) := by
  have hle : LinearMap.range (Matrix.toLin' a) ≤ LinearMap.range (Matrix.toLin' b) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨Matrix.toLin' a y, by
      simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, hba]⟩
  have hlt : LinearMap.range (Matrix.toLin' a) < LinearMap.range (Matrix.toLin' b) := by
    refine lt_of_le_of_ne hle fun heq => hne ?_
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    have hx : Matrix.toLin' b x ∈ LinearMap.range (Matrix.toLin' a) := by
      rw [heq]
      exact ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hx
    have h1 : Matrix.toLin' a (Matrix.toLin' b x) = Matrix.toLin' a x := by
      simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, hab]
    have h2 : Matrix.toLin' a (Matrix.toLin' a z) = Matrix.toLin' a z := by
      simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, ha.eq]
    rw [← h1, ← hz, h2]
  exact Submodule.finrank_lt_finrank_of_lt hlt

end CFSG
