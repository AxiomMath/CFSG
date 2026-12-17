module

public import CFSG.Open.LocalVocabulary
import CFSG.GroupTheory.ElemAbelianClosure
import CFSG.LocalAnalysis.GL83PartI.I_33

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.AlmostSimple
open CFSG
open CFSG.Open
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem le_normalizer_inf_centralizer {p : ℕ} {D T A : Subgroup X} (hD : IsElemAbelian p D)
    (hAD : A ≤ D) (hDT : D ≤ normalizer (T : Set X)) :
    D ≤ normalizer ((T ⊓ centralizer (A : Set X) : Subgroup X) : Set X) := by
  have hDcomm : ∀ b ∈ D, ∀ a ∈ A, Commute a b := fun b hb a ha =>
    CFSG.Open.IsElemAbelian.comm hD (hAD ha) hb
  intro b hb
  rw [Subgroup.mem_normalizer_iff]
  intro h
  have hbT := Subgroup.mem_normalizer_iff.1 (hDT hb) h
  constructor
  · rintro ⟨hhT, hhC⟩
    exact ⟨hbT.1 hhT, GL83.mul_mul_inv_mem_centralizer_of_commute (hDcomm b hb) hhC⟩
  · rintro ⟨hhT, hhC⟩
    refine ⟨hbT.2 hhT, ?_⟩
    have := GL83.mul_mul_inv_mem_centralizer_of_commute (A := A) (b := b⁻¹)
      (h := b * h * b⁻¹) (fun a ha => (hDcomm b hb a ha).inv_right) hhC
    simpa [mul_assoc] using this

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.AlmostSimple
