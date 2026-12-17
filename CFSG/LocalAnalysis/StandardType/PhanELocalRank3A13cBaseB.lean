module

public import CFSG.LocalAnalysis.StandardType.PhanELocalRank3A13cBaseA
import CFSG.Mathlib.LinearAlgebra.Dimension.Finrank
import CFSG.Shared.LocalAnalysis.StandardType.PhanELocalClsT

public section

namespace CFSG.ClassicalInvolution.Phan.PhanE

open CFSG.Monster.B.Geometry Module

variable {K : Type} [Field K] [Finite K] (f : ℕ) [CharP K 2]

omit [Finite K] [CharP K 2] in
private lemma plh_line_of_pts {u v : Submodule K (Fin 4 → K)} (hu : BPt u) (hv : BPt v)
    (huv : u ≠ v) : u ⊔ v ≤ Vtail ∧ finrank K ↥(u ⊔ v) = 2 :=
  ⟨sup_le hu.1 hv.1, finrank_sup_of_ne_pts hu.2 hv.2 huv⟩

private lemma plh_line_sgS (hK : Nat.card K = (2 ^ f) ^ 2) {u : Submodule K (Fin 4 → K)}
    (hu : BPt u) (hnu : sgS K f 4 u ≠ u) :
    u ⊔ sgS K f 4 u ≤ Vtail ∧ finrank K ↥(u ⊔ sgS K f 4 u) = 2 := by
  refine ⟨sup_le hu.1 (plh_sgS_le_Vtail f hu.1), ?_⟩
  exact finrank_sup_of_ne_pts hu.2
    (by rw [finrank_sgS (K := K) (f := f) (n := 4) hK u, hu.2]) (Ne.symm hnu)

theorem a13c_cone (hK : Nat.card K = (2 ^ f) ^ 2) (hq : 4 ≤ 2 ^ f) :
    ∀ x y z : Submodule K (Fin 4 → K), BPt x → BPt y → BPt z →
      BAdj (D13c (K := K) f) x y → BAdj (D13c (K := K) f) y z → BAdj (D13c (K := K) f) z x →
      ∃ t, BPt t ∧ BAdj (D13c (K := K) f) x t ∧ BAdj (D13c (K := K) f) y t ∧
        BAdj (D13c (K := K) f) z t ∧ finrank K ↥(x ⊔ y ⊔ t) = 3 ∧
        finrank K ↥(y ⊔ z ⊔ t) = 3 ∧ finrank K ↥(z ⊔ x ⊔ t) = 3 := by
  classical
  intro x y z hx hy hz hxy hyz hzx
  have hnx : sgS K f 4 x ≠ x := nonrat_of_okL f hK le_sup_left hx.2 hxy.2.1
  have hny : sgS K f 4 y ≠ y := nonrat_of_okL f hK le_sup_right hy.2 hxy.2.2
  have hnz : sgS K f 4 z ≠ z := nonrat_of_okL f hK le_sup_right hz.2 hyz.2.2
  let S : Finset (Submodule K (Fin 4 → K)) :=
    {x ⊔ sgS K f 4 x, y ⊔ sgS K f 4 y, z ⊔ sgS K f 4 z, x ⊔ y, y ⊔ z, z ⊔ x}
  have hS : ∀ T ∈ S, T ≤ Vtail ∧ finrank K T = 2 := by
    intro T hT
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · exact plh_line_sgS f hK hx hnx
    · exact plh_line_sgS f hK hy hny
    · exact plh_line_sgS f hK hz hnz
    · exact plh_line_of_pts hx hy hxy.1
    · exact plh_line_of_pts hy hz hyz.1
    · exact plh_line_of_pts hz hx hzx.1
  have hcard : S.card ≤ 6 :=
    Finset.card_le_six (a := x ⊔ sgS K f 4 x) (b := y ⊔ sgS K f 4 y)
      (c := z ⊔ sgS K f 4 z) (d := x ⊔ y) (e := y ⊔ z) (f := z ⊔ x)
  obtain ⟨t, htV, ht1, htnt, hT⟩ := exists_nonrat_point_avoid f hK hq S hS hcard
  have ht : BPt t := ⟨htV, ht1⟩
  have hxt : BAdj (D13c (K := K) f) x t :=
    badj_a3_13c f hK hx ht hnx htnt (hT (x ⊔ sgS K f 4 x) (by simp [S]))
  have hyt : BAdj (D13c (K := K) f) y t :=
    badj_a3_13c f hK hy ht hny htnt (hT (y ⊔ sgS K f 4 y) (by simp [S]))
  have hzt : BAdj (D13c (K := K) f) z t :=
    badj_a3_13c f hK hz ht hnz htnt (hT (z ⊔ sgS K f 4 z) (by simp [S]))
  exact ⟨t, ht, hxt, hyt, hzt,
    plh_finrank_three hx hy ht hxy.1 (hT (x ⊔ y) (by simp [S])),
    plh_finrank_three hy hz ht hyz.1 (hT (y ⊔ z) (by simp [S])),
    plh_finrank_three hz hx ht hzx.1 (hT (z ⊔ x) (by simp [S]))⟩

end CFSG.ClassicalInvolution.Phan.PhanE

end
