module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec4Basic
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec3Statements

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

structure Sec4Setting (G : Type) [Group G] [Finite G] (t : G) (L : Subgroup G) : Prop
    extends Sec3SettingLB G t L where
  omega7 : LieModel (L ⧸ oddCore L) .POmegaOdd 3 3 1

structure Sec4Ctx (G : Type) [Group G] [Finite G] (t : G) (L S : Subgroup G) (z : G) : Prop
    extends Sec4Setting G t L, Asc82Notation t L S z

@[expose] def SLC {G : Type} [Group G] (S L : Subgroup G) : Subgroup G :=
  S ⊓ (L ⊔ centralizer (L : Set G))

@[expose] def vecWeight {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

@[expose] def IsEvenVec {n : ℕ} (v : Fin n → ZMod 2) : Prop :=
  ∑ i, v i = 0

@[expose] def permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  v ∘ ⇑σ.symm

variable {G : Type} [Group G]

@[expose] def IsPermModuleVia {n : ℕ} (P : (Fin n → ZMod 2) → Prop) (φ : (Fin n → ZMod 2) → G)
    (E H : Subgroup G) (Alt : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  (∀ v w, P v → P w → φ (v + w) = φ v * φ w) ∧
    (∀ v w, P v → P w → φ v = φ w → v = w) ∧
    (∀ x : G, x ∈ E ↔ ∃ v, P v ∧ φ v = x) ∧
    (∀ h ∈ H, ∃ σ ∈ Alt, ∀ v, P v → h * φ v * h⁻¹ = φ (permVec σ v)) ∧
    (∀ σ ∈ Alt, ∃ h ∈ H, ∀ v, P v → h * φ v * h⁻¹ = φ (permVec σ v))

end CFSG.OddStandard.SmallF3.Omega

end

namespace CFSG.OddStandard.SmallF3.Omega

public lemma _root_.CFSG.OddStandard.SmallF3.Omega.l16f4_permVec_single (σ : Equiv.Perm (Fin 8)) (i : Fin 8) :
    permVec σ (Pi.single i (1 : ZMod 2)) = Pi.single (σ i) 1 := by
  funext j
  simp only [permVec, Function.comp_apply, Pi.single_apply]
  by_cases h : j = σ i
  · have h' : σ.symm j = i := by rw [Equiv.symm_apply_eq]; exact h
    simp [h]
  · have h' : σ.symm j ≠ i := fun hh => h ((Equiv.symm_apply_eq σ).mp hh)
    simp [h, h']

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem weight_two_even (w : Fin 5 → ZMod 2) (hw : vecWeight w = 2) : IsEvenVec w := by
  revert w
  unfold vecWeight IsEvenVec
  decide +kernel

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec1011_isEvenVec_add {n : ℕ} {v w : Fin n → ZMod 2} (hv : IsEvenVec v) (hw : IsEvenVec w) :
    IsEvenVec (v + w) := by
  unfold IsEvenVec at *
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, hv, hw, add_zero]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem sec5cn_isEvenVec_add {v w : Fin 8 → ZMod 2} (hv : IsEvenVec v) (hw : IsEvenVec w) :
    IsEvenVec (v + w) := by
  unfold IsEvenVec at *
  simp only [Pi.add_apply, Finset.sum_add_distrib, hv, hw, add_zero]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem sec5b_isEvenVec_zero : IsEvenVec (0 : Fin 8 → ZMod 2) := by
  unfold IsEvenVec
  simp

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem sec5c_permVec_single (σ : Equiv.Perm (Fin 6)) (j : Fin 6) :
    permVec σ (Pi.single j 1) = Pi.single (σ j) 1 := by
  funext k
  by_cases hk : k = σ j
  · subst hk
    simp [permVec]
  · have : σ.symm k ≠ j := fun h => hk (by rw [← h]; simp)
    simp [permVec, hk, this]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem sec5c_permVec_add (σ : Equiv.Perm (Fin 6)) (v w : Fin 6 → ZMod 2) :
    permVec σ (v + w) = permVec σ v + permVec σ w := rfl

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem isEvenVec_permVec_five :
    ∀ (σ : Equiv.Perm (Fin 5)) (v : Fin 5 → ZMod 2), IsEvenVec v → IsEvenVec (permVec σ v) := by
  unfold IsEvenVec permVec
  decide +kernel

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem kl_even_perm (σ : Equiv.Perm (Fin 5)) {v : Fin 5 → ZMod 2} (hv : IsEvenVec v) :
    IsEvenVec (permVec σ v) := by
  unfold IsEvenVec permVec at *
  simpa [Function.comp] using (Equiv.sum_comp σ.symm v).trans hv

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem kl_even_zero : IsEvenVec (0 : Fin 5 → ZMod 2) := by
  simp [IsEvenVec]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem permVec_injective_five {σ σ' : Equiv.Perm (Fin 5)}
    (h : ∀ v : Fin 5 → ZMod 2, IsEvenVec v → permVec σ v = permVec σ' v) : σ = σ' := by
  let ev : Fin 5 → Fin 5 → Fin 5 → ZMod 2 := fun a b x => if x = a ∨ x = b then 1 else 0
  have hev : ∀ a b : Fin 5, a ≠ b → IsEvenVec (ev a b) := by
    unfold IsEvenVec
    decide
  have key : ∀ a b : Fin 5, a ≠ b → ∀ x : Fin 5,
      (σ'.symm (σ x) = a ∨ σ'.symm (σ x) = b) ↔ (x = a ∨ x = b) := by
    intro a b hab x
    have h1 := congrFun (h _ (hev a b hab)) (σ x)
    simp only [permVec, Function.comp_apply, Equiv.symm_apply_apply, ev] at h1
    by_cases hx : x = a ∨ x = b
    · simp only [hx, ite_true] at h1
      by_cases hy : σ'.symm (σ x) = a ∨ σ'.symm (σ x) = b
      · simp [hx, hy]
      · simp [hy] at h1
    · simp only [hx, ite_false] at h1
      by_cases hy : σ'.symm (σ x) = a ∨ σ'.symm (σ x) = b
      · simp [hy] at h1
      · simp [hx, hy]
  refine Equiv.ext fun i => ?_
  have hne : ∀ i : Fin 5, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide
  obtain ⟨h1, h2, h3⟩ := hne i
  have e1 := (key i (i + 1) h1 i).2 (Or.inl rfl)
  have e2 := (key i (i + 2) h2 i).2 (Or.inl rfl)
  have : σ'.symm (σ i) = i := by
    rcases e1 with e1 | e1
    · exact e1
    · rcases e2 with e2 | e2
      · exact e2
      · exact absurd (e1.symm.trans e2) h3
  have := congrArg σ' this
  simpa using this

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem s8_permVec_mul (σ τ : Equiv.Perm (Fin 5)) (v : Fin 5 → ZMod 2) :
    permVec (σ * τ) v = permVec σ (permVec τ v) := rfl

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem s8_permVec_one (v : Fin 5 → ZMod 2) : permVec 1 v = v := rfl

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public lemma permVec_even {n : ℕ} (σ : Equiv.Perm (Fin n)) {v : Fin n → ZMod 2}
    (hv : IsEvenVec v) : IsEvenVec (permVec σ v) := by
  show ∑ i, v (σ.symm i) = 0
  rw [Equiv.sum_comp σ.symm v]
  exact hv

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem kl_even_add {v w : Fin 5 → ZMod 2} (hv : IsEvenVec v) (hw : IsEvenVec w) :
    IsEvenVec (v + w) := by
  unfold IsEvenVec at *
  simp [Finset.sum_add_distrib, hv, hw]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem permVec_one {n : ℕ} (v : Fin n → ZMod 2) : permVec (1 : Equiv.Perm (Fin n)) v = v := rfl

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.s8d_permVec_add (σ : Equiv.Perm (Fin 5)) (v w : Fin 5 → ZMod 2) :
    permVec σ (v + w) = permVec σ v + permVec σ w := by
  funext i
  simp [permVec, Pi.add_apply]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public lemma sec4F_permVec_add {n : ℕ} (σ : Equiv.Perm (Fin n)) (v w : Fin n → ZMod 2) :
    permVec σ (v + w) = permVec σ v + permVec σ w := by
  funext k
  simp only [permVec, Function.comp_apply, Pi.add_apply]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public lemma _root_.CFSG.OddStandard.SmallF3.Omega.s8d_permVec_zero (σ : Equiv.Perm (Fin 5)) :
    permVec σ (0 : Fin 5 → ZMod 2) = 0 := by
  funext i; simp [permVec]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem weight_four_eq_sum_weight_two (w : Fin 5 → ZMod 2) (hw : vecWeight w = 4) :
    ∃ x y : Fin 5 → ZMod 2, vecWeight x = 2 ∧ vecWeight y = 2 ∧ w = x + y := by
  revert w
  unfold vecWeight
  decide +kernel

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public lemma sec4F_permVec_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    permVec σ (Pi.single a (1 : ZMod 2)) = Pi.single (σ a) 1 := by
  funext k
  simp only [permVec, Function.comp_apply, Pi.single_apply]
  by_cases h : k = σ a
  · rw [ite_eq_left h, ite_eq_left ((Equiv.symm_apply_eq σ).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h ((Equiv.symm_apply_eq σ).mp hh))]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec4F_permVec_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) :
    permVec (σ * τ) v = permVec σ (permVec τ v) := rfl

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public lemma permVec_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) :
    permVec (τ * σ) v = permVec τ (permVec σ v) := by
  funext i
  simp only [permVec, Function.comp_apply]
  congr 1

end CFSG.OddStandard.SmallF3.Omega
