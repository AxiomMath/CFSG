module

public import CFSG.Quasithin.Vol2.GoldschmidtF431BNYam

public section

namespace CFSG.Quasithin.H13.F431.BN

open CFSG.GH74.BNPair CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique

section Gen

variable {D : Type} [Group D]

end Gen

section Main

variable {X : Type} [Group X] [Finite X] {n : ℕ} (R : RankTwoSystem X n)

omit [Finite X] in
theorem P₁_sup_P₂ : R.P₁ ⊔ R.P₂ = ⊤ := by
  by_contra hne
  have hB : R.B ≤ R.P₁ ⊔ R.P₂ := (B_le_P R true).trans le_sup_left
  rcases over_of_ne_top R hB hne with h | h
  · exact not_le_P R false (le_sup_right.trans h)
  · exact not_le_P R true (le_sup_left.trans h)

theorem generation_of_rankTwo [IsSimpleGroup X] (hU : IsSylowTwoOf R.U ⊤) {D : Type} [Group D]
    (e : X ≃* D) (A : LieAmalgamExt D) : A.P1 ⊔ A.P2 = ⊤ := by
  obtain ⟨e', -, hP | hP⟩ := exists_iso_of_yam R hU e A
  · rw [hP.1, hP.2, ← Subgroup.map_sup, P₁_sup_P₂ R]
    exact Subgroup.map_top_of_surjective _ e'.surjective
  · rw [hP.1, hP.2, ← Subgroup.map_sup, sup_comm, P₁_sup_P₂ R]
    exact Subgroup.map_top_of_surjective _ e'.surjective

theorem range_conj_le_of_rankTwo [IsSimpleGroup X] (hU : IsSylowTwoOf R.U ⊤) {D : Type} [Group D]
    (e : X ≃* D) (A : LieAmalgamExt D) : (MulAut.conj : D →* MulAut D).range ≤ A.K :=
  D4q.Hex.range_conj_le_K_of_sup A (generation_of_rankTwo R hU e A)

end Main

end CFSG.Quasithin.H13.F431.BN
