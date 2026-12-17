module

public import CFSG.LocalAnalysis.StandardType.PhanELocalAdm
public import CFSG.LocalAnalysis.StandardType.PhanELocalGate

public section

namespace CFSG.ClassicalInvolution.Phan.PhanE

open CFSG.Monster.B.Geometry Module

variable {K : Type} [Field K] [Finite K] (f : ℕ) [CharP K 2]

@[expose] noncomputable def Adm13c (p L H : Submodule K (Fin 4 → K)) : Prop :=
  H ⊓ Vsub 4 1 = ⊥ ∧ (p ⊔ Vsub 4 1) ⊓ sgS K f 4 (L ⊔ Vsub 4 1) = Vsub 4 1 ∧
    (L ⊔ Vsub 4 1) ⊓ sgS K f 4 (p ⊔ Vsub 4 1) = Vsub 4 1

private theorem plh_blockOK_a3_13c_iff (x : FlagK K 4) (hfar : x ∈ farSet 4 [0, 1, 4]) :
    blockOK K f 4 [0, 1, 4] [] x.E 1 ↔
      (x.E 1 ⊔ Vsub (K := K) 4 1) ⊓ sgS K f 4 (x.E 2 ⊔ Vsub (K := K) 4 1) =
          Vsub (K := K) 4 1 ∧
      (x.E 2 ⊔ Vsub (K := K) 4 1) ⊓ sgS K f 4 (x.E 1 ⊔ Vsub (K := K) 4 1) =
          Vsub (K := K) 4 1 := by
  have hd : ∀ i, i < ([0, 1, 4] : List ℕ).length →
      ([0, 1, 4] : List ℕ).getD i 0 ≤ 4 := by
    intro i hi
    have hi3 : i < 3 := by simpa using hi
    interval_cases i <;> decide
  have hmono : ∀ i, i + 1 < ([0, 1, 4] : List ℕ).length →
      ([0, 1, 4] : List ℕ).getD i 0 ≤ ([0, 1, 4] : List ℕ).getD (i + 1) 0 := by
    intro i hi
    have hi2 : i < 2 := by
      have : i + 1 < 3 := by simpa using hi
      omega
    interval_cases i <;> decide
  have hget : ([0, 1, 4] : List ℕ).getD (1 + 1) 0 = 4 := rfl
  have hget1 : ([0, 1, 4] : List ℕ).getD 1 0 = 1 := rfl
  rw [blockOK_iff_of_far (K := K) (f := f) hd hmono hfar (i := 1) (by decide)]
  simp only [plh_blockU_a3_13c, hget, hget1, List.getD_nil, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    have h1 := h 1 (by norm_num) (by norm_num)
    have h2 := h 2 (by norm_num) (by norm_num)
    rw [show (4 : ℕ) - 1 - 1 = 2 from rfl] at h1
    rw [show (4 : ℕ) - 1 - 2 = 1 from rfl] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ r hr0 hr3
    have hr : r = 1 ∨ r = 2 := by omega
    rcases hr with rfl | rfl
    · rw [show (4 : ℕ) - 1 - 1 = 2 from rfl]
      exact h1
    · rw [show (4 : ℕ) - 1 - 2 = 1 from rfl]
      exact h2

theorem genSet_a3_13c_eq :
    genSet K f 4 [0, 1, 4] [] = admSet (Adm13c (K := K) f) := by
  ext x
  simp only [genSet, Set.mem_ofPred_eq, admSet, Adm13c]
  have hfar_iff := plh_mem_farSet_a3_13c_iff (K := K) x
  have hd : ∀ i, i < ([0, 1, 4] : List ℕ).length →
      ([0, 1, 4] : List ℕ).getD i 0 ≤ 4 := by
    intro i hi
    have hi3 : i < 3 := by simpa using hi
    interval_cases i <;> decide
  have hmono : ∀ i, i + 1 < ([0, 1, 4] : List ℕ).length →
      ([0, 1, 4] : List ℕ).getD i 0 ≤ ([0, 1, 4] : List ℕ).getD (i + 1) 0 := by
    intro i hi
    have hi2 : i < 2 := by
      have : i + 1 < 3 := by simpa using hi
      omega
    interval_cases i <;> decide
  constructor
  · rintro ⟨hfar, hblock⟩
    have hb := (plh_blockOK_a3_13c_iff (K := K) (f := f) x hfar).mp (hblock 1 (by decide))
    exact ⟨hfar_iff.mp hfar, hb.1, hb.2⟩
  · rintro ⟨hH, h2, h3⟩
    refine ⟨hfar_iff.mpr hH, ?_⟩
    intro i hi
    have hi2 : i < 2 := by
      have : i + 1 < 3 := by simpa using hi
      omega
    interval_cases i
    · exact blockOK_of_size_one (K := K) (f := f) hd hmono (hfar_iff.mpr hH)
        (i := 0) (by decide) (by decide)
    · exact (plh_blockOK_a3_13c_iff (K := K) (f := f) x (hfar_iff.mpr hH)).mpr ⟨h2, h3⟩

end CFSG.ClassicalInvolution.Phan.PhanE

end
