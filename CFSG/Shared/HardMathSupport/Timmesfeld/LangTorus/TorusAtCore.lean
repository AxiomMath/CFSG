module

public import CFSG.HardMathSupport.Timmesfeld.LangTorus.TorusAtCore
public import CFSG.RankThree.PartOne.KGD.D4Frame
import CFSG.Mathlib.GroupTheory.Solvable

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.RankThree.PartOne.KGD
open scoped Matrix commutatorElement
set_option linter.unusedSectionVars false
variable {ℓ : ℕ} {f : ℕ} {K : Type} {L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]

public theorem langDescent_triD4 (hℓ : ℓ.Prime) (hf : 1 ≤ f) (hK : Nat.card K = (ℓ ^ f) ^ 3)
    (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (ℓ ^ f)) {Fr : L →+* L} (hFr : ∀ c, Fr c = c ^ (ℓ ^ f))
    (D : LangDatum Tag.D4 L) (hΦ : D.Φ = twistHom TwistTag.D4 L Fr) {p : ℕ} :
    LangDescent D p (triEmb K σ L) := by
  classical
  have hK0 : Nat.card K ≠ 0 := by
    rw [hK]
    exact pow_ne_zero _ (pow_ne_zero _ hℓ.ne_zero)
  have : Finite K := Nat.finite_of_card_ne_zero hK0
  have : Finite (ModGL TwistTag.D4.tag K) := finite_modGL
  have hrange := triEmb_range (K := K) (σ := σ) (L := L) hℓ hf hK hσ Fr hFr
  have hfix : D.fix = (triEmb K σ L).range := by
    rw [hrange]
    ext x
    rw [LangDatum.mem_fix, hΦ]
    rfl
  obtain ⟨-, -, -, hsimple, hnc⟩ :=
    triality_both_field_orientations_simple_full_ambient_fixed_group ℓ f hℓ hf K hK L 1
      (Or.inl rfl) σ.toRingHom (fun c => by rw [pow_one]; exact hσ c) Fr hFr
  have := hsimple
  have hperf := commutator_eq_top_of_simple hnc
  have hperfI : ⁅(triEmb K σ L).range, (triEmb K σ L).range⁆ = (triEmb K σ L).range := by
    have h1 : (triEmb K σ L).range = Subgroup.map (triEmb K σ L) ⊤ := MonoidHom.range_eq_map _
    calc ⁅(triEmb K σ L).range, (triEmb K σ L).range⁆
        = ⁅Subgroup.map (triEmb K σ L) ⊤, Subgroup.map (triEmb K σ L) ⊤⁆ := by rw [← h1]
      _ = Subgroup.map (triEmb K σ L) ⁅(⊤ : Subgroup (graphFixedRootGroup TwistTag.D4 K σ.toRingHom)),
          (⊤ : Subgroup (graphFixedRootGroup TwistTag.D4 K σ.toRingHom))⁆ :=
          (Subgroup.map_commutator _ _ _).symm
      _ = Subgroup.map (triEmb K σ L) ⊤ := by rw [← commutator_def, hperf]
      _ = (triEmb K σ L).range := h1.symm
  refine ⟨?_, hfix.ge, fun P hP _ => hfix ▸ hP, ?_⟩
  · rw [hfix]
    exact Finite.of_surjective (triEmb K σ L).rangeRestrict (triEmb K σ L).rangeRestrict_surjective
  · rw [hfix]
    exact hperfI

end CFSG.HardMathSupport.Timmesfeld.LangTorus
