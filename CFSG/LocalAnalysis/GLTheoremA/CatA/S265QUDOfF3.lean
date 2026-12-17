module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.S265FFam

public section

namespace CFSG.LocalAnalysis.GLTheoremA.S265

open CFSG.LocalAnalysis.GLTheoremA

theorem quFamDU3_of_f3 (h : QUFamF3) : QUFamDU3 := by
  intro p Ω _ _ S B T x b hN hp3 hU
  subst hp3
  exact h 3 Ω S B T x b hN rfl (S10.catalogIs_imp tyU38_imp_tyF3 hU)

end CFSG.LocalAnalysis.GLTheoremA.S265

end
