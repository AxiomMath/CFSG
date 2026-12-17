module

public import CFSG.LocalAnalysis.StandardType.GGL45TorusPackageP4
public import CFSG.LocalAnalysis.StandardType.GGFieldCaseL45RankXTriality
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.Algebra.Group.End

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

public theorem ggL45_isSimpleGroup_recipe (K : Type) [Field K] [Finite K] [CharP K 2] :
    IsSimpleGroup (LargeEvenProj (LargeEvenOmega (LargeEvenQPlus K 4))) :=
  CFSG.ClassicalGroups.Orthogonal.isSimpleGroup_statedProj_statedOmega_quadPlus
    (K := K) (n := 4) (by norm_num)

private theorem ggL45_labelAll_isSimpleGroup {lab : LargeEvenLabel} (ht : lab.tag = .D)
    (h4 : lab.rank = 4) :
    LargeEvenLabelAll lab (fun R _ _ _ => IsSimpleGroup R) :=
  largeEvenLabelAll_omegaPlus ht (by omega) (fun K _ _ _ _ => by
    rw [h4]
    exact ggL45_isSimpleGroup_recipe K)

private theorem ggL45HFour_d4_three_H4 {R : Type} [Group R] {I F : Set (MulAut R)}
    (hfix : GGRawThreeFixCyclic R I F) (hsimple : IsSimpleGroup R)
    (K : Type) [Group K] [Finite K] (θ : K ⧸ Subgroup.center K ≃* R)
    (hK : commutator K = ⊤) (E : Subgroup (MulAut K)) (hE : IsElemAbelian 3 E)
    (h27 : 27 ≤ Nat.card E) (hEI : ∀ e ∈ E, GGL45InducesIn θ I e) :
    GGL45HFour 3 I θ E := by
  classical
  have : IsSimpleGroup R := hsimple
  have hperfR : commutator R = ⊤ := ggL45_commutator_eq_top_of_centerQuot hK θ
  have hnc : ∃ a b : R, a * b ≠ b * a := exists_ne_comm hperfR
  have hconj_inj : Function.Injective (MulAut.conj : R →* MulAut R) := conj_injective_of_simple hnc
  obtain ⟨hIeq, S, hInnS, hcyc, hSfix⟩ := hfix hsimple hnc
  refine ⟨S, ?_, ?_, ?_⟩
  · intro u hu
    exact hInnS (by
      rw [hIeq] at hu
      simpa [LargeEvenInnSet, MonoidHom.mem_range] using hu)
  · obtain ⟨g, hgS, hg⟩ := hcyc
    refine ⟨g, hgS, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := hg x hx
    exact ⟨k, by rw [hIeq]; simpa [LargeEvenInnSet, MonoidHom.mem_range] using hk⟩
  · intro α hα hαE
    let U : Subgroup (MulAut R) := E.map (ggInducedAut θ)
    let E₀ : Subgroup R := U.comap (MulAut.conj : R →* MulAut R)
    have hUle : U ≤ (MulAut.conj : R →* MulAut R).range := by
      rintro x hx
      rw [Subgroup.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      have hmem : ggInducedAut θ e ∈ I := (ggL45_inducesIn_iff θ I e).mp (hEI e he)
      rw [hIeq] at hmem
      simpa [LargeEvenInnSet, MonoidHom.mem_range] using hmem
    have hUab : IsElemAbelian 3 U := ggIsElemAbelian_map hE (ggInducedAut θ)
    have hE₀ab : IsElemAbelian 3 E₀ := LocalAnalysis.UniquenessCase.PartTwo.s16g_isElemAbelian_comap hconj_inj hUab
    have hcardU : Nat.card U = Nat.card E :=
      Subgroup.card_map_of_injective (ggInducedAut_injective_of_perfect hK θ)
    have hcardE₀ : Nat.card E₀ = Nat.card U := by
      have hmap : Subgroup.map (MulAut.conj : R →* MulAut R)
          (U.comap (MulAut.conj : R →* MulAut R)) = U := Subgroup.map_comap_eq_self hUle
      calc Nat.card E₀ = Nat.card (U.comap (MulAut.conj : R →* MulAut R)) := rfl
        _ = Nat.card (Subgroup.map (MulAut.conj : R →* MulAut R)
              (U.comap (MulAut.conj : R →* MulAut R))) :=
              (Subgroup.card_map_of_injective hconj_inj).symm
        _ = Nat.card U := by rw [hmap]
    have hE₀9 : 9 < Nat.card E₀ := by rw [hcardE₀, hcardU]; omega
    have hE₀fix : ∀ e ∈ E₀, α e = e := by
      intro r hr
      have hr' : MulAut.conj r ∈ U := hr
      rw [Subgroup.mem_map] at hr'
      obtain ⟨e, he, heq⟩ := hr'
      have hcomm : α * MulAut.conj r = MulAut.conj r * α := by
        rw [← heq]
        exact hαE e he
      have hconj : MulAut.conj (α r) = MulAut.conj r := by
        calc MulAut.conj (α r) = α * MulAut.conj r * α⁻¹ := (Fischer.mul_conj_mul_inv α r).symm
          _ = (MulAut.conj r * α) * α⁻¹ := by rw [hcomm]
          _ = MulAut.conj r := by group
      exact hconj_inj hconj
    exact hSfix α hα E₀ hE₀ab hE₀9 hE₀fix

private theorem ggL45HFour_d4_three_H4Mod {R : Type} [Group R] {I F : Set (MulAut R)}
    (hfix : GGRawThreeFixCyclic R I F) (hsimple : IsSimpleGroup R)
    (K : Type) [Group K] [Finite K] (θ : K ⧸ Subgroup.center K ≃* R)
    (hK : commutator K = ⊤) (E : Subgroup (MulAut K)) (hE : IsElemAbelian 3 E)
    (h27 : 27 ≤ Nat.card E) (hEI : ∀ e ∈ E, GGL45InducesIn θ I e)
    (f : MulAut R) (hf3 : f ^ 3 = 1) (hfI : f ∉ I)
    (hfE : ∀ e ∈ E, f * ggInducedAut θ e = ggInducedAut θ e * f) :
    GGL45HFourMod 3 I θ E f := by
  have : IsSimpleGroup R := hsimple
  have hperfR : commutator R = ⊤ := ggL45_commutator_eq_top_of_centerQuot hK θ
  have hnc : ∃ a b : R, a * b ≠ b * a := exists_ne_comm hperfR
  obtain ⟨hIeq, S, hInnS, hcyc, hSfix⟩ := hfix hsimple hnc
  let I' : Subgroup (MulAut R) := (MulAut.conj : R →* MulAut R).range
  have hI'eq : (I' : Set (MulAut R)) = I := by
    rw [hIeq]
    rfl
  have : I'.Normal := ggInnNormal R
  have hfI' : f ∉ I' := fun hf => hfI (hI'eq ▸ hf)
  have hH4 : GGL45HFour 3 I θ E :=
    ggL45HFour_d4_three_H4 hfix hsimple K θ hK E hE h27 hEI
  have hH4' : GGL45HFour 3 (I' : Set (MulAut R)) θ E := by
    rw [hI'eq]
    exact hH4
  have hres := ggL45HFourMod_of_HFour (p := 3) Nat.prime_three I' hf3 hfI' hfE hH4'
  rwa [hI'eq] at hres

theorem ggL45HFourMod_d4_three {lab : LargeEvenLabel} (ht : lab.tag = .D) (h4 : lab.rank = 4) :
    LargeEvenLabelAll lab fun R _ I _ =>
      ∀ (K : Type) [Group K] [Finite K] (θ : K ⧸ Subgroup.center K ≃* R), commutator K = ⊤ →
        ∀ E : Subgroup (MulAut K), IsElemAbelian 3 E → 27 ≤ Nat.card E →
          (∀ e ∈ E, GGL45InducesIn θ I e) → ∀ f : MulAut R, f ^ 3 = 1 → f ∉ I →
            (∀ e ∈ E, f * ggInducedAut θ e = ggInducedAut θ e * f) → GGL45HFourMod 3 I θ E f := by
  refine LargeEvenLabelAll.mono ?_
    (largeEvenLabelAll_and (largeEvenLabelAll_d4ThreeFixCyclic ht h4)
      (ggL45_labelAll_isSimpleGroup ht h4))
  rintro R _ I F ⟨hfix, hsimple⟩
  intro K _ _ θ hK E hE h27 hEI f hf3 hfI hfE
  exact ggL45HFour_d4_three_H4Mod hfix hsimple K θ hK E hE h27 hEI f hf3 hfI hfE

end CFSG.StandardType
