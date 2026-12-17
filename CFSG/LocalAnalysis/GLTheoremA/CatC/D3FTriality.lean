module

public import CFSG.LocalAnalysis.GLTheoremA.CatC.D3FStable
public import CFSG.LocalAnalysis.GLTheoremA.CatC.YS04D3
public import CFSG.HardMathSupport.Dickson.Bal207.D4GraphBridgeIso
public import CFSG.HardMathSupport.Timmesfeld.DefChar.CoreDFour
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataModelWitness
public import Certificates.Certificate76
public import Certificates.Certificate77
public import Certificates.Certificate115
public import Certificates.Certificate116
public import Certificates.Certificate118
public import Certificates.Certificate122
public import Certificates.Certificate123
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Algebra.Group.End

set_option linter.unusedSectionVars false

public noncomputable section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.HardMathSupport.Dickson.Bal207.D4Graph CFSG.ComponentClassification.CatalogueBOrthogonalPointData
local notation "Inn" => CFSG.ComponentClassification.OuterAutomorphisms.inner


theorem d3TrialityCentRank_holds : D3TrialityCentRank := by
  intro K _ _ n hK t ht3 htE A hA hfix
  have := charP_three_of_card hK
  let φ : D4Model K ≃* ↥(adjointGroup Tag.D4 K) :=
    (coordinatePlusWitnessEquiv K (isoAdj K).symm).symm
  set α : MulAut ↥(adjointGroup Tag.D4 K) := MulAut.congr φ t with hα
  have hα3 : α ^ 3 = 1 := by rw [hα, ← map_pow, ht3, map_one]
  have hαnot : α ∉ Inn ↥(adjointGroup Tag.D4 K) := by
    rintro ⟨y, hy⟩
    apply htE
    have h1 : t = MulAut.conj (φ.symm y) := by
      apply (MulAut.congr φ).injective
      rw [← hα, ← hy, congr_conj_eq, MulEquiv.apply_symm_apply]
    rw [h1]
    exact CFSG.HardMathSupport.Timmesfeld.DefChar.Orth.inner_mem_matrixProjectiveImage _ _
  have hA' := d3f_isElemAbelian_map φ hA
  have hfix' : ∀ a ∈ A.map φ.toMonoidHom, α a = a := by
    rintro _ ⟨a, ha, rfl⟩
    change α (φ a) = φ a
    rw [hα, MulAut.congr_apply]
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, hfix a ha]
  have hcard : Nat.card (A.map φ.toMonoidHom) = Nat.card A :=
    Subgroup.card_map_of_injective φ.injective
  have h := chev_card_le α hα3 hαnot _ hA' hfix'
  rw [hcard] at h
  calc Nat.card A ≤ Nat.card K ^ 4 := h
    _ = 3 ^ (4 * n) := by rw [hK, ← pow_mul]; ring_nf

end CFSG.LocalAnalysis.GLTheoremA
