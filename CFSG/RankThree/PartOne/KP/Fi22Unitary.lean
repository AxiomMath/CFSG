module

public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Fischer.T46Unitary

public section

namespace CFSG.RankThree.PartOne

open CFSG.Fischer CFSG.Assembly.LowTwoRank Matrix

theorem statedSU_eq_SU0 : StatedSU 6 (2 ^ 1) F4 = SU0 := by
  apply le_antisymm
  · rw [StatedSU, Subgroup.closure_le]
    rintro A ⟨hdet, hcond⟩
    rw [SetLike.mem_coe, mem_SU0]
    refine ⟨Units.ext ?_, isIsom_iff_stated.2 ?_⟩
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hdet]
      rfl
    · simpa using hcond
  · intro g hg
    rw [mem_SU0] at hg
    refine Subgroup.subset_closure ⟨?_, ?_⟩
    · rw [← Matrix.GeneralLinearGroup.val_det_apply, hg.1]
      rfl
    · simpa using isIsom_iff_stated.1 hg.2

theorem card_center_SU0_le : Nat.card (Subgroup.center SU0) ≤ 3 := by
  have h1 := card_SU0_eq
  rw [range_piSU, card_T46, ker_piSU] at h1
  have h2 := card_SU0_mul_three_le
  have h3 := card_GU0_le
  omega

theorem scalarGL_eq_scalar (c : F4ˣ) :
    scalarGL c = Matrix.GeneralLinearGroup.scalar (Fin 6) c := by
  apply Units.ext
  rw [scalarGL_val, Matrix.GeneralLinearGroup.coe_scalar]
  simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

theorem center_SU0_eq_scalars :
    Subgroup.center SU0 = (StatedScalars (Fin 6) F4).subgroupOf SU0 := by
  have hle : (StatedScalars (Fin 6) F4).subgroupOf SU0 ≤ Subgroup.center SU0 := by
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro g
    have hz' : (z : GL (Fin 6) F4) ∈ StatedScalars (Fin 6) F4 := hz
    rw [StatedScalars, ← Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz'
    exact Subtype.ext (Subgroup.mem_center_iff.1 hz' (g : GL (Fin 6) F4))
  have h3 : 3 ≤ Nat.card ((StatedScalars (Fin 6) F4).subgroupOf SU0) := by
    classical
    let f : F4ˣ → (StatedScalars (Fin 6) F4).subgroupOf SU0 := fun c =>
      ⟨⟨scalarGL c, scalarGL_mem c⟩, by
        show scalarGL c ∈ StatedScalars (Fin 6) F4
        rw [scalarGL_eq_scalar]
        exact ⟨c, rfl⟩⟩
    have hf : Function.Injective f := fun c d h =>
      scalarGL_injective (congrArg
        (fun z : (StatedScalars (Fin 6) F4).subgroupOf SU0 => ((z : SU0) : GL (Fin 6) F4)) h)
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_units] at this
    have h4 : Nat.card F4 - 1 = 3 := by rw [Nat.card_eq_fintype_card, F4.card]
    omega
  exact (Subgroup.eq_of_le_of_card_ge hle (le_trans card_center_SU0_le h3)).symm

@[expose] noncomputable def statedProjCongr {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [Field K] {H H' : Subgroup (GL ι K)} (h : H = H') : StatedProj H ≃* StatedProj H' := by
  subst h
  exact MulEquiv.refl _

@[expose] noncomputable def statedProjEquivT46 :
    StatedProj (StatedSU 6 (2 ^ 1) F4) ≃* T46 :=
  (statedProjCongr statedSU_eq_SU0).trans
    ((QuotientGroup.quotientMulEquivOfEq center_SU0_eq_scalars.symm).trans suQuotEquiv)

end CFSG.RankThree.PartOne
