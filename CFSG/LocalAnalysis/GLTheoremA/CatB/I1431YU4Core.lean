module

public import CFSG.LocalAnalysis.GLTheoremA.CatB.I1431YU4Line
public import CFSG.LocalAnalysis.AGLEmbedding.ToralCensusUnitaryBasic

public section

namespace CFSG.LocalAnalysis.GLTheoremA.CatB.I1431YU4

open Matrix CFSG.Open CFSG.LocalAnalysis.ComponentInitial CFSG.ClassicalGroups.UnitaryFlag CFSG.LinearGroups
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher CFSG.AGLEmbedding
open scoped Pointwise

theorem core_hyp4 {K : Type} [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 64)
    {h : UnitaryFieldData 2 3 K} {W : Submodule K (HypIndex 2 0 → K)} (hW0 : W ≠ ⊥)
    (hWiso : ∀ x ∈ W, ∀ y ∈ W, hypForm h 2 0 x y = 0)
    (X : Subgroup (hypSU h 2 0)) (hX : X ≤ isoStabilizer h 2 0 W)
    (T : Type) [Group T] [Finite T] [IsSimpleGroup T] (hT : Nat.card T = 360)
    (hT3 : ¬ ∀ Q : Sylow 3 T, IsCyclic ↥(↑Q : Subgroup T)) :
    ¬ ∃ φ : X →* T, Function.Surjective φ := by
  have hle2 := finrank_le_two_of_isotropic_four h W hWiso
  have hge1 : 1 ≤ Module.finrank K W := Submodule.one_le_finrank_iff.mpr hW0
  rcases (show Module.finrank K W = 1 ∨ Module.finrank K W = 2 by omega) with hk | hk
  · rintro ⟨φ, hφ⟩
    have hd : Nat.card T ∣ Nat.card X := by
      have h1 := Subgroup.card_map_dvd (⊤ : Subgroup X) φ
      rw [Subgroup.map_top_of_surjective φ hφ, Subgroup.card_top, Subgroup.card_top] at h1
      exact h1
    have h5 : 5 ∣ Nat.card X := by
      rw [hT] at hd
      exact (by norm_num : (5 : ℕ) ∣ 360).trans hd
    exact not_five_dvd_of_le_isoStab_point h W hWiso hk X hX h5
  · exact no_surj_line hWiso hk hK X hX T hT hT3

theorem core_stated4 {K : Type} [Field K] [Finite K] [CharP K 2] (hK : Nat.card K = 64)
    (W : Submodule K (Fin 4 → K)) (hW0 : W ≠ ⊥) (hWiso : CFSG.AGLEmbedding.IsTotallyIsotropicSU 8 W)
    (X : Subgroup (StatedSU 4 8 K))
    (hXW : ∀ y ∈ X, ∀ w ∈ W, ((y : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) *ᵥ w ∈ W)
    (T : Type) [Group T] [Finite T] [IsSimpleGroup T] (hT : Nat.card T = 360)
    (hT3 : ¬ ∀ Q : Sylow 3 T, IsCyclic ↥(↑Q : Subgroup T)) :
    ¬ ∃ φ : X →* T, Function.Surjective φ := by
  rintro ⟨φ, hφ⟩
  have hK1 : Nat.card K = (2 ^ 3) ^ 2 := by rw [hK]; norm_num
  let h : UnitaryFieldData 2 3 K := ToralCensus.unitaryFieldData_of_card_eq_sq hK1 (by norm_num)
  obtain ⟨R, hR⟩ := exists_isHypTransport h (r := 2) (ε := 0)
  set Tr := transportSubspace h hR with hTdef
  set W' : Submodule K (HypIndex 2 0 → K) := Tr.symm W with hW'def
  have hTW : Tr W' = W := Tr.apply_symm_apply W
  have hW'0 : W' ≠ ⊥ := by
    intro hbot
    apply hW0
    rw [← hTW, hbot]
    exact map_bot Tr
  have hW'iso : ∀ x ∈ W', ∀ y ∈ W', hypForm h 2 0 x y = 0 := by
    refine (isTotallyIsotropic_transportSubspace hR W').mpr ?_
    rw [hTW]
    exact (ToralCensus.isTotallyIsotropicSU_iff h W).mp hWiso
  let Ψ : unitarySU 2 3 K (2 * 2 + 0) ≃* hypSU h 2 0 := (hypTransport h hR).symm
  let X₁ : Subgroup (unitarySU 2 3 K (2 * 2 + 0)) := X
  have hYQ : X₁.map Ψ.toMonoidHom ≤ isoStabilizer h 2 0 W' := by
    rintro _ ⟨x, hx, rfl⟩
    refine MulAction.mem_stabilizer_iff.mpr ?_
    apply (transportSubspace h hR).injective
    rw [transportSubspace_smul hR, hTW]
    have hxΨ : hypTransport h hR (Ψ x) = x := (hypTransport h hR).apply_symm_apply x
    rw [MulEquiv.coe_toMonoidHom, hxΨ]
    exact LieType.BorelTits.smul_eq_self_of_mulVec_stable (x : GL (Fin 4) K) W
      (fun w hw => hXW x hx w hw)
      (fun w hw => hXW _ (inv_mem hx) w hw)
  let φ' : X₁.map Ψ.toMonoidHom →* T := φ.comp (MulEquiv.subgroupMap Ψ X₁).symm.toMonoidHom
  have hφ' : Function.Surjective φ' := by
    intro t
    obtain ⟨x, hx⟩ := hφ t
    refine ⟨(MulEquiv.subgroupMap Ψ X₁) x, ?_⟩
    show φ (((MulEquiv.subgroupMap Ψ X₁).symm) ((MulEquiv.subgroupMap Ψ X₁) x)) = t
    rw [MulEquiv.symm_apply_apply]
    exact hx
  exact core_hyp4 hK hW'0 hW'iso (X₁.map Ψ.toMonoidHom) hYQ T hT hT3 ⟨φ', hφ'⟩

end CFSG.LocalAnalysis.GLTheoremA.CatB.I1431YU4

end
