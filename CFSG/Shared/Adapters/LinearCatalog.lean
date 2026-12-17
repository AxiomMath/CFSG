module

public import CFSG.Yardstones.Md0ec50421ce4.Definitions
import CFSG.Adapters.LinearCatalog
import CFSG.Mathlib.Data.Nat.Prime.Defs

namespace CFSG.LocalAnalysis.GLTheoremA.KDL227Aux
open CFSG.Yardstones.Md0ec50421ce4
set_option linter.unusedSectionVars false

public theorem catalog_iso_psl {S : Type} [Group S] (h : catalogIs S (onLie (isL2 27))) :
    Nonempty (S ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 3 3)) := by
  obtain ⟨i, hi, ⟨e⟩⟩ := h
  cases i with
  | cyclic p hp => exact False.elim hi
  | alternating n hn => exact False.elim hi
  | lie d =>
    obtain ⟨ℓ, hv⟩ := d
    have hℓ : isL2 27 ℓ := hi
    obtain ⟨q, rfl, hq⟩ := KDL227Rows.isL2_elim hℓ
    obtain ⟨p, f, hpp, hff⟩ := q
    have hpf : p ^ f = 27 := (TauCeti.PrimePower.card_def _).symm.trans hq
    obtain ⟨rfl, rfl⟩ := prime_pow_27 hpp hff hpf
    have : Fact (Nat.Prime 3) := ⟨hpp⟩
    exact ⟨e.trans (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 ⟨3, 3, hpp, hff⟩ hv)⟩
  | sporadic name => exact False.elim hi

end CFSG.LocalAnalysis.GLTheoremA.KDL227Aux
