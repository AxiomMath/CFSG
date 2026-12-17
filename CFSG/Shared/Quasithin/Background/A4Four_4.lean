module

public import CFSG.Quasithin.Background.A3Structure312Defs
public import CFSG.Quasithin.Background.A4Four
public import CFSG.Quasithin.EmptyFaithful.S1421F112
import CFSG.LocalAnalysis.ComponentInitial.LinearCoverModel

namespace CFSG.Quasithin.QA24
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem sl2Equiv_of_isL2Quot {K : Subgroup G} {f : ℕ} (h : IsL2Quot f (OTwoQuot K)) :
    Nonempty (ModO2 K ≃* Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 f)) := by
  obtain ⟨e⟩ := h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨((QuotientGroup.quotientMulEquivOfEq (CFSG.pCore_eq_open ↥K 2)).trans e).trans
    ((CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSpecialLinearEquivProjectiveSL 2
      (GaloisField 2 f)).trans
      (CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSLTwoEquivSL (GaloisField 2 f)))⟩

end CFSG.Quasithin.QA24
