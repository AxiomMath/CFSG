module

public import CFSG.LocalAnalysis.StandardType.GGBlockEmbed
public import CFSG.LocalAnalysis.StandardType.GGPSLGraphDefs
public import CFSG.LocalAnalysis.StandardType.GGGraphNonePrimFamily
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.LocalAnalysis.StandardType.GGPSLGraphDefs

public section

namespace CFSG.StandardType

open CFSG.StandardType.ClassicalPosition Matrix

private lemma pslB2d_SL_nontrivial {F : Type} [Field F] (k : ℕ) (hk : 2 ≤ k) :
    Nontrivial (Matrix.SpecialLinearGroup (Fin k) F) := by
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  refine ⟨⟨SpecialLinearGroup.transvection h01 (1 : F), 1, ?_⟩⟩
  intro h
  have hmat := congrArg (fun x : Matrix.SpecialLinearGroup (Fin k) F =>
    (x : Matrix (Fin k) (Fin k) F)) h
  rw [CFSG.LinearGroups.coe_transvection, Matrix.SpecialLinearGroup.coe_one] at hmat
  have hentry : (1 : F) = 0 := by
    have := congrFun (congrFun hmat ⟨0, by omega⟩) ⟨1, by omega⟩
    simp at this
  exact one_ne_zero hentry

private lemma pslB2d_SL_not_solvable {F : Type} [Field F] [Finite F] [CharP F 2]
    (k : ℕ) (hk : 2 ≤ k) (hnot : ¬ (k = 2 ∧ Nat.card F = 2)) :
    ¬ Group.IsSolvable (Matrix.SpecialLinearGroup (Fin k) F) := by
  have : Nontrivial (Matrix.SpecialLinearGroup (Fin k) F) :=
    pslB2d_SL_nontrivial k hk
  have : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin k) F) :=
    pslB2d_perfect k hk hnot
  exact Group.IsPerfect.not_isSolvable _

private lemma pslB2d_not_solvable_of_SL_le {n : ℕ} {K : Type} [Field K]
    {B : GL (Fin n) K} {e : Matrix (Fin n) (Fin n) K}
    {F : Type} [Field F] {k : ℕ}
    (φ : Matrix.SpecialLinearGroup (Fin k) F →* ↥(pslBlock B e))
    (hφ : Function.Injective φ)
    (hns : ¬ Group.IsSolvable (Matrix.SpecialLinearGroup (Fin k) F)) :
    ¬ Group.IsSolvable ↥(pslBlock B e) := by
  intro hsol
  let : Group.IsSolvable ↥(pslBlock B e) := hsol
  exact hns (Group.isSolvable_of_isSolvable_injective hφ)

theorem pslGraph_block_solvable_cases {n : ℕ} {K : Type} [Field K] [Finite K] [CharP K 2]
    {G : Matrix (Fin n) (Fin n) K} {B : GL (Fin n) K} (S : PSLGraphSetting n K G B)
    (P : Finset (Matrix (Fin n) (Fin n) K)) (hP : PrimFamily (pslAlg B) P)
    (e : Matrix (Fin n) (Fin n) K) (he : e ∈ P) :
    Group.IsSolvable ↥(pslBlock B e) →
      (Matrix.rank e = blockDegree (pslAlg B) e ∨
        (Matrix.rank e = 2 * blockDegree (pslAlg B) e ∧
          Nat.card K ^ blockDegree (pslAlg B) e = 2)) := by
  intro hsol
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hne, hnot2⟩ := hcon
  obtain ⟨F, hFld, hFin, hChar, k, hcard, hrank, hkpos, hφ⟩ := pslBTg3_SL_embed S P hP e he
  let := hFld
  let := hFin
  let := hChar
  have hk1 : k ≠ 1 := by
    intro hk
    rw [hk, mul_one] at hrank
    exact hne hrank
  have hk2 : 2 ≤ k := by omega
  have hnot : ¬ (k = 2 ∧ Nat.card F = 2) := by
    rintro ⟨hk, hF2⟩
    apply hnot2
    refine ⟨?_, ?_⟩
    · rw [hrank, hk]; ring
    · rw [← hcard]; exact hF2
  have hperf : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin k) F) :=
    pslB2d_perfect k hk2 hnot
  obtain ⟨φ, hφinj⟩ := hφ hperf
  exact pslB2d_not_solvable_of_SL_le φ hφinj (pslB2d_SL_not_solvable k hk2 hnot) hsol

end CFSG.StandardType
