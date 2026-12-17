module

public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6KI2320Red
public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6KI2320L
public import CFSG.Quasithin.Background.P4SL34Core
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6KI2320

open Matrix CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag
  CFSG.RankThree.PartTwo.KFacts.L34

local notation "conjAut'" => CFSG.LocalAnalysis.ComponentInitial.LinearFlag.conjAut
local notation "slConj" => CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation

variable {k : Type} [Field k]

theorem descend_slConj (B : GL (Fin 3) k) : descendAut 3 k (slConj 3 k B) = conjAut' 3 k B := rfl

theorem exists_lift (hk : Nat.card k = 4) {A : Subgroup (MulAut (SpecialLinearGroup (Fin 3) k))}
    (hA : CFSG.Open.IsElemAbelian 3 A) (h9 : Nat.card A = 9)
    (hinn : ¬ A ≤ (MulAut.conj : SpecialLinearGroup (Fin 3) k →*
      MulAut (SpecialLinearGroup (Fin 3) k)).range) :
    ∃ (u : kˣ) (_ : u ≠ 1) (g : GL (Fin 3) k) (i : Fin 4), (i = 0 ∨ i = 2) ∧
      ∃ M' : Subgroup (MulAut (SpecialLinearGroup (Fin 3) k)),
        M'.map (descendAut 3 k) = pglSylowMax u i ∧
        A = M'.map (MulAut.congr (slConj 3 k g)).toMonoidHom := by
  have hDinj : Function.Injective (descendAut 3 k) :=
    CFSG.Quasithin.G11.P4SL34.descendAut_injective k
  have hAbar : CFSG.Open.IsElemAbelian 3 (A.map (descendAut 3 k)) :=
    LocalAnalysis.RankThreeTheoremC.r1s_isElemAbelian_map _ hA
  have h9bar : Nat.card (A.map (descendAut 3 k)) = 9 := by
    rw [Subgroup.card_map_of_injective hDinj, h9]
  have hinnbar : ¬ A.map (descendAut 3 k) ≤
      (MulAut.conj : projectiveSL 3 k →* MulAut (projectiveSL 3 k)).range := by
    intro hle
    apply hinn
    intro a ha
    obtain ⟨p, hp⟩ := hle ⟨a, ha, rfl⟩
    obtain ⟨g, rfl⟩ := proj_surjective 3 k p
    refine ⟨g, hDinj ?_⟩
    rw [descend_conj]
    exact hp
  obtain ⟨u, hu, g, i, hi, hAeq⟩ := exists_conj_pglSylowMax hk hAbar h9bar hinnbar
  refine ⟨u, hu, g, i, hi, A.map (MulAut.conj (slConj 3 k g)⁻¹).toMonoidHom, ?_, ?_⟩
  · have hcomp : (descendAut 3 k).comp (MulAut.conj (slConj 3 k g)⁻¹).toMonoidHom =
        (MulAut.conj (conjAut' 3 k g)⁻¹).toMonoidHom.comp (descendAut 3 k) := by
      ext a x
      simp [map_mul, map_inv, descend_slConj]
    rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, hAeq, ← map_inv]
    exact conj_conj_inv _ _
  · rw [Subgroup.map_map]
    ext a
    constructor
    · intro ha
      refine ⟨a, ha, ?_⟩
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        mulAut_congr_eq]
      group
    · rintro ⟨b, hb, rfl⟩
      have : ((MulAut.congr (slConj 3 k g)).toMonoidHom.comp
          (MulAut.conj (slConj 3 k g)⁻¹).toMonoidHom) b = b := by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          mulAut_congr_eq]
        group
      rw [this]
      exact hb

end CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6KI2320
