module

public import CFSG.LocalAnalysis.GLTheoremA.Sec5A

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.UniquenessMaximal

variable {G : Type} [Group G] [Finite G]

theorem four_le_glaTwoLocalRank_of_mem_mu {m : ℕ} (hctx : ThmACtx G m) {p : ℕ}
    (hp : p ∈ Mu G m) : 4 ≤ GLATwoLocalRank p G := by
  rw [hp.2.1]
  exact hctx.1.four_le

theorem sec5Ctx_of {m : ℕ} (hctx : ThmACtx G m) {p : ℕ} (hp : p ∈ Mu G m) (hS3 : Stage3 G p)
    (hS4o : Stage4Order G p) (hS4 : Stage4 G p) (h183 : Input18_3_4) : Sec5Ctx G p where
  prime := hp.1.1
  odd := hp.1.2.1
  simple := hctx.1.simple
  nonabelian := hctx.1.nonabelian
  kProper := hctx.1.kProper
  stage3 := hS3
  stage4Order := hS4o
  stage4 := hS4
  input18_3_4 := h183

end CFSG.LocalAnalysis.GLTheoremA
