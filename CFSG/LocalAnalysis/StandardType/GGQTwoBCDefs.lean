module

public import CFSG.LocalAnalysis.StandardType.GGQTwoLin
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Matrix.Mul

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly Module QTwoLin

abbrev GGBCV (n : ℕ) : Type := Fin n → ZMod 3

instance ggBCModule (n : ℕ) : @Module (ZMod 3) (Fin n → ZMod 3) _ (AddCommGroup.toAddCommMonoid) :=
  Pi.module _ _ _

@[expose] def ggBCWt {n : ℕ} (v : GGBCV n) : ℕ := (Finset.univ.filter fun i => v i ≠ 0).card

@[expose] def ggBCRoots (n : ℕ) : Set (GGBCV n) := {v | 1 ≤ ggBCWt v ∧ ggBCWt v ≤ 2}

@[expose] noncomputable def ggBCDot {n : ℕ} (c : GGBCV n) : Module.Dual (ZMod 3) (GGBCV n) :=
  ∑ i, c i • LinearMap.proj i

@[expose] noncomputable def ggBCRefl {n : ℕ} (c : GGBCV n) (hc : c ⬝ᵥ c ≠ 0) :
    GGBCV n ≃ₗ[ZMod 3] GGBCV n :=
  Module.reflection (show ((2 / (c ⬝ᵥ c)) • ggBCDot c) c = 2 by
    simp only [LinearMap.smul_apply, ggBCDot, LinearMap.sum_apply, LinearMap.proj_apply,
      smul_eq_mul]
    rw [show (∑ i, c i * c i) = c ⬝ᵥ c from rfl]
    field_simp)

@[expose] def ggBCReflSet {n : ℕ} (S : Set (GGBCV n)) : Set (GGBCV n ≃ₗ[ZMod 3] GGBCV n) :=
  {t | ∃ c ∈ S, ∃ hc : c ⬝ᵥ c ≠ 0, t = ggBCRefl c hc}

@[expose] noncomputable def ggBCW (n : ℕ) : Subgroup (GGBCV n ≃ₗ[ZMod 3] GGBCV n) :=
  Subgroup.closure (ggBCReflSet (ggBCRoots n))

@[expose] def ggBCRootsLam1 (n : ℕ) [NeZero n] : Set (GGBCV n) :=
  {v | v ∈ ggBCRoots n ∧ v 0 = 0}

@[expose] def ggBCRootsLamN (n : ℕ) : Set (GGBCV n) := {v | ggBCWt v = 2 ∧ ∑ i, v i = 0}

end CFSG.StandardType

end

namespace CFSG.StandardType

public lemma ggQ2x_wt_sub_single {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ggBCWt (Pi.single a 1 - Pi.single b 1 : GGBCV n) = 2 := by
  unfold ggBCWt
  have hset : Finset.univ.filter
      (fun j => (Pi.single a 1 - Pi.single b 1 : GGBCV n) j ≠ 0) = {a, b} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨hja, hjb⟩ := hcon
      exact h (by rw [Pi.sub_apply,
        Pi.single_eq_of_ne (M := fun _ => ZMod 3) hja,
        Pi.single_eq_of_ne (M := fun _ => ZMod 3) hjb, sub_self])
    · rintro (rfl | rfl)
      · refine ⟨Finset.mem_univ _, ?_⟩
        rw [Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (M := fun _ => ZMod 3) hab]
        decide
      · refine ⟨Finset.mem_univ _, ?_⟩
        rw [Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (M := fun _ => ZMod 3) (Ne.symm hab)]
        decide
  rw [hset, Finset.card_pair hab]

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2x_Wt_eq_two {n : ℕ} {v : GGBCV n} (h : ggBCWt v = 2) :
    ∃ a b : Fin n, a ≠ b ∧ ∃ c d : ZMod 3, c ≠ 0 ∧ d ≠ 0 ∧
      v = c • Pi.single a 1 + d • Pi.single b 1 := by
  unfold ggBCWt at h
  obtain ⟨a, b, hab, ha⟩ : ∃ a b : Fin n, a ≠ b ∧
      Finset.univ.filter (fun i => v i ≠ 0) = {a, b} := Finset.card_eq_two.mp h
  have hma : a ∈ Finset.univ.filter (fun i => v i ≠ 0) := by rw [ha]; simp
  have hmb : b ∈ Finset.univ.filter (fun i => v i ≠ 0) := by rw [ha]; simp
  have hva : v a ≠ 0 := by simpa using hma
  have hvb : v b ≠ 0 := by simpa using hmb
  refine ⟨a, b, hab, v a, v b, hva, hvb, ?_⟩
  funext i
  by_cases hia : i = a
  · subst hia
    simp [hab]
  · by_cases hib : i = b
    · subst hib
      simp [hab]
    · have hm : i ∉ Finset.univ.filter (fun i => v i ≠ 0) := by rw [ha]; simp [hia, hib]
      have hvi : v i = 0 := by simpa using hm
      simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, hvi]

end CFSG.StandardType

namespace CFSG.StandardType

public lemma _root_.CFSG.StandardType.ggQ2x_ggBCDot_apply {n : ℕ} (c v : GGBCV n) : ggBCDot c v = c ⬝ᵥ v := by
  simp only [ggBCDot, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, dotProduct]

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2xQD_refl_congr {n : ℕ} {c c' : GGBCV n} (h : c = c')
    (hc : c ⬝ᵥ c ≠ 0) (hc' : c' ⬝ᵥ c' ≠ 0) :
    ggBCRefl c hc = ggBCRefl c' hc' := by
  subst h
  exact rfl

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2x_dot_self_eq_wt {n : ℕ} (v : GGBCV n) : v ⬝ᵥ v = (ggBCWt v : ZMod 3) := by
  have hsq : ∀ x : ZMod 3, x * x = if x = 0 then 0 else 1 := by decide
  simp only [ggBCWt]
  rw [Finset.natCast_card_filter]
  rw [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsq]
  by_cases h : v i = 0 <;> simp [h]

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2x_dot_smul {n : ℕ} (a : ZMod 3) (v w : GGBCV n) :
    (a • v) ⬝ᵥ w = a * (v ⬝ᵥ w) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring_nf

end CFSG.StandardType

namespace CFSG.StandardType

public lemma dot_single {n} (a : Fin n) (x : ZMod 3) (v : GGBCV n) :
    (Pi.single a x) ⬝ᵥ v = x * v a := by
  simp only [dotProduct]
  rw [Finset.sum_eq_single a]
  · simp [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    simp
  · intro ha
    exact absurd (Finset.mem_univ a) ha

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2x_dot_smul_right {n : ℕ} (a : ZMod 3) (v w : GGBCV n) :
    v ⬝ᵥ (a • w) = a * (v ⬝ᵥ w) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring_nf

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2x_wt_single {n : ℕ} (i : Fin n) :
    ggBCWt (Pi.single i (1 : ZMod 3) : GGBCV n) = 1 := by
  unfold ggBCWt
  have hset : Finset.univ.filter (fun j => (Pi.single i (1 : ZMod 3) : GGBCV n) j ≠ 0)
      = {i} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      by_contra hji
      exact h (Pi.single_eq_of_ne (M := fun _ => ZMod 3) hji (1 : ZMod 3))
    · rintro rfl
      exact ⟨Finset.mem_univ _, by simp⟩
  rw [hset, Finset.card_singleton]

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2xN_dot_diff {n : ℕ} (z : GGBCV n) (i m : Fin n) :
    z ⬝ᵥ ((Pi.single i (1 : ZMod 3) : GGBCV n) -
      (Pi.single m (1 : ZMod 3) : GGBCV n)) = z i - z m := by
  rw [dotProduct_sub, dotProduct_single_one, dotProduct_single_one]

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2gd_single_dot {n : ℕ} (a : Fin n) (y : GGBCV n) :
    (Pi.single a (1 : ZMod 3) : GGBCV n) ⬝ᵥ y = y a := by
  rw [dotProduct, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    simp
  · intro ha
    exact absurd (Finset.mem_univ a) ha

end CFSG.StandardType

namespace CFSG.StandardType

public lemma dot_single_self {n} (a : Fin n) :
    (Pi.single a (1:ZMod 3) : GGBCV n) ⬝ᵥ (Pi.single a (1:ZMod 3) : GGBCV n) = 1 := by
  rw [dot_single, Pi.single_eq_same]; ring

end CFSG.StandardType
