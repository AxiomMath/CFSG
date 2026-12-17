module

public import CFSG.LocalAnalysis.StandardType.GGTableBCoverMarked
public import CFSG.LocalAnalysis.StandardType.GGNbrLangTypeALift
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Shared.LocalAnalysis.StandardType.GGFieldCaseL48TBPosition

public section

namespace CFSG.StandardType

theorem ggTableBFieldRepresentativeAt_of_mulEquiv {p : ℕ} {R R' : Type} [Group R] [Group R']
    {I : Set (MulAut R)} {I' : Set (MulAut R')} (e : R ≃* R')
    (hI : ∀ φ ∈ I, MulAut.congr e φ ∈ I') (hI' : ∀ φ' ∈ I', (MulAut.congr e).symm φ' ∈ I)
    {f : MulAut R} (h : GGTableBFieldRepresentativeAt p I' (MulAut.congr e f)) :
    GGTableBFieldRepresentativeAt p I f := by
  intro M _ _ L' E θ hE hpos
  obtain ⟨u', hu', hcomm⟩ :=
    h M L' E (θ.trans e) hE (ggTableBPosition_of_mulEquiv e hI hpos)
  refine ⟨(MulAut.congr e).symm u', hI' u' hu', fun e' => ?_⟩
  have hcongr : MulAut.congr e ((MulAut.congr e).symm u' * f) = u' * MulAut.congr e f := by
    rw [map_mul, MulEquiv.apply_symm_apply]
  have hcomm' := (hcomm e').eq
  have htrans := NbrLangTypeA.ggLAut_trans θ e ⟨e', hE e'.2⟩
  rw [← hcongr, htrans] at hcomm'
  exact (MulAut.congr e).injective (by simpa only [map_mul] using hcomm')

theorem ggTableBAbsorptionAt_of_mulEquiv {p : ℕ} {R R' : Type} [Group R] [Group R']
    {I : Set (MulAut R)} {I' : Set (MulAut R')} (e : R ≃* R')
    (hI : ∀ φ ∈ I, MulAut.congr e φ ∈ I') (h : GGTableBAbsorptionAt p I') :
    GGTableBAbsorptionAt p I := by
  intro M _ _ L' E θ hE hpos i hi
  have hi' : MulAut.congr e i ∈ I' := hI i hi
  obtain ⟨ρ', t', hρt', ht'⟩ :=
    h M L' E (θ.trans e) hE (ggTableBPosition_of_mulEquiv e hI hpos) (MulAut.congr e i) hi'
  refine ⟨e.symm ρ', (MulAut.congr e).symm t', ?_, fun e' => ?_⟩
  · apply (MulAut.congr e).injective
    calc
      MulAut.congr e i = MulAut.conj ρ' * t' := hρt'
      _ = MulAut.conj (e (e.symm ρ')) * t' := by rw [MulEquiv.apply_symm_apply]
      _ = MulAut.congr e (MulAut.conj (e.symm ρ') * (MulAut.congr e).symm t') := by
        rw [map_mul, congr_conj', MulEquiv.apply_symm_apply,
          MulEquiv.apply_symm_apply]
  · have hcomm' := (ht' e').eq
    have hcongr : MulAut.congr e ((MulAut.congr e).symm t') = t' :=
      MulEquiv.apply_symm_apply (MulAut.congr e) t'
    have htrans := NbrLangTypeA.ggLAut_trans θ e ⟨e', hE e'.2⟩
    rw [← hcongr, htrans] at hcomm'
    exact (MulAut.congr e).injective (by simpa only [map_mul] using hcomm')

end CFSG.StandardType
