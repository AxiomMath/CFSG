module

public import CFSG.LocalAnalysis.StandardType.GGLevTwoS3bBridge
public import CFSG.LocalAnalysis.StandardType.GGLevTwoS3bPackK

namespace CFSG.StandardType.LevTwo

public theorem f4_bfsMask_eq (perms : List (List ℕ)) : ∀ (f : ℕ) (q : List ℕ) (v : ℕ),
    levTwoS3b_bfsMask perms f q v =
      E8K.bfsG (fun b => perms.map (fun p => p.getD b 0)) Nat.testBit f q v := by
  intro f
  induction f with
  | zero => intro q v; simp [levTwoS3b_bfsMask, E8K.bfsG]
  | succ f ih =>
    intro q v
    cases q with
    | nil => simp [levTwoS3b_bfsMask, E8K.bfsG]
    | cons b rest =>
      simp only [levTwoS3b_bfsMask, E8K.bfsG]
      exact ih _ _

end CFSG.StandardType.LevTwo
