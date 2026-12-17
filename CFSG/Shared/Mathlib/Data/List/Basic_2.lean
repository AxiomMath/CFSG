module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1PipeNative
import CFSG.Mathlib.Data.List.Basic

namespace CFSG.QuasithinUnique.Setup.X1

public theorem blkSize_eq (N : ℕ) (b : Array Bool) :
    blkSize N b = ((List.range N).filter fun i => b.getD i false).length := by
  unfold blkSize
  rw [foldl_count]
  simp

end CFSG.QuasithinUnique.Setup.X1
