module

public import CFSG.Quasithin.Vol2.Ch10SecKGA318
public import CFSG.Open.StatedDefs
public import CFSG.Quasithin.Background.A3Structure319
public import CFSG.Quasithin.Vol2.Ch11SecAFacts02
public import CFSG.Quasithin.Vol2.Ch11SecAFacts03
public import CFSG.Quasithin.Vol2.Ch11StatementsB
public import CFSG.Quasithin.Vol2.Ch11StatementsC
import CFSG.Mathlib.Data.Matrix.Mul

public section

namespace CFSG.HardMathSupport.Solomon.Proving

open CFSG.Open CFSG.Quasithin.Vol2.Ch11.SecA.C10KG Matrix

variable {K : Type} [Field K]

theorem scalars_subgroupOf_le_center_statedSU {q : ℕ} :
    (StatedScalars (Fin 3) K).subgroupOf (StatedSU 3 q K) ≤
      Subgroup.center ↥(StatedSU 3 q K) := by
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro k
  apply Subtype.ext
  obtain ⟨c, hc⟩ := hz
  have hcz : Matrix.GeneralLinearGroup.scalar (Fin 3) c = (z : GL (Fin 3) K) := hc
  have hcen : (z : GL (Fin 3) K) ∈ Subgroup.center (GL (Fin 3) K) := by
    rw [← hcz, Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨c, rfl⟩
  exact Subgroup.mem_center_iff.mp hcen (k : GL (Fin 3) K)

end CFSG.HardMathSupport.Solomon.Proving
