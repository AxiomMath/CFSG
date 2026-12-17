module

public import CFSG.HardMathSupport.Solomon.Coordinator.B3LieRes
public import CFSG.RankThree.PartOne.KC.OrthogonalSubfieldCentralizer
import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.LayerSimple

namespace CFSG.HardMathSupport.Dickson.DefCharOuter
open CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.RankThree.PartOne.KCOrthogonalSubfield
variable {K : Type} [Field K] [Finite K] {k : Subfield K} {d : ℕ} {Q₀ : QuadraticForm k (Fin d → k)} {Q : QuadraticForm K (Fin d → K)} {σ : K ≃+* K} {p : ℕ}

public theorem perfectInLayer_fieldAutT_omega (S : SubfieldSetup k Q₀ Q σ p) :
    PerfectInLayer (fieldAutT Q σ S.hQσ) := by
  have hd : 0 < d := three_le_of_totallySingular k S.hT₀
  obtain ⟨hsimp, hnonab⟩ := matrix_simple_nonabelian hd S.hnd₀ S.hT₀
  have hJq : CFSG.IsQuasisimple ↥(subfieldDerivedImage k S.hext) :=
    CFSG.IsQuasisimple.of_mulEquiv (inclEquiv k S.hext hd).symm
      (Quasithin.H13.S126T2.isQuasisimple_of_simple_nc hsimp hnonab)
  have hfix : fixSubgroup (fieldAutT Q σ S.hQσ) = subfieldFixedGroup k Q₀ Q :=
    Subgroup.ext fun t => fieldAutT_apply_iff S t
  have hJn := subfieldDerivedImage_normal k S.hext
  have := hJn
  have hquot := fixedGroup_quotient_isPGroup k S.hext S.hnd₀ S.hT₀
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := IsPGroup.isNilpotent hquot
  exact perfectInLayer_of_fix_eq_omega hfix (subfieldDerivedImage_le k S.hext) hJn hJq
    inferInstance

end CFSG.HardMathSupport.Dickson.DefCharOuter
