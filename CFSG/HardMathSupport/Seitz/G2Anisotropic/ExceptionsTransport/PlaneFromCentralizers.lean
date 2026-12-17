module

import CFSG.GroupTheory.ElemAbelianClosure
public import CFSG.Assembly.Defs
public import CFSG.LieType.SeitzGeneration.Basic
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient

public section

open CFSG.Open CFSG.LieType.SeitzGeneration

namespace CFSG.HardMathSupport.Seitz.G2Anisotropic.ExceptionsTransport

variable {G : Type*} [Group G]

@[expose] def CentralInSylow (p : ℕ) (z : G) : Prop :=
  ∃ P : Sylow p G, ∀ x ∈ P, x * z = z * x

end CFSG.HardMathSupport.Seitz.G2Anisotropic.ExceptionsTransport
