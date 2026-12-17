module

public import CFSG.Blueprint.Chevalley
import CFSG.Blueprint.ChevalleyRootArtifact
import CFSG.LieType.Ree.FaithfulTriangular

namespace CFSG.HardMathSupport.Dickson.Sec6.I1431.FieldPart
open CFSG.Blueprint.Chevalley
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem height_le_five_d4 {v : Fin Tag.D4.rank → ℤ} (hv : IsRoot .D4 v) : height v ≤ 5 := by
  have hm := (d4_root_certificate.1 v).1 hv
  have key : ∀ l ∈ d4ArtifactRoots, l.sum ≤ 5 := by decide
  have h := key _ hm
  rw [List.sum_ofFn] at h
  rwa [height]

end CFSG.HardMathSupport.Dickson.Sec6.I1431.FieldPart
