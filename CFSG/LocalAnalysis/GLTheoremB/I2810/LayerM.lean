module

public import CFSG.LocalAnalysis.GLTheoremB.I2810.LayerMAct
public import CFSG.LocalAnalysis.GLTheoremB.I2810.LayerMA7Comm
public import CFSG.LocalAnalysis.GLTheoremB.I2810.LayerMLift
public import CFSG.LocalAnalysis.GLTheoremB.I2810.LayerMNine
public import CFSG.LocalAnalysis.GLTheoremB.I2810.LayerMPerm

public section

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.LocalAnalysis.GLTheoremB.Prop95Iv
open scoped commutatorElement

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810

section LayerM
variable {V : Type} [Group V] [Finite V]
variable {Kh Eh : Subgroup (MulAut V)} {n : ℕ} {π : ↥Kh →* ↥(alternatingGroup (Fin n))}
  {Vv V₄ : Subgroup ↥(alternatingGroup (Fin n))}

theorem perm_gen_nine (hn : 9 ≤ n) (hV₄ : IsRootFour V₄) (hVv : Vv ≤ V₄)
    (hc : Nat.card ↥Vv = 2 ∨ Nat.card ↥Vv = 4) :
    ∃ (s : ℕ) (xs : Fin s → ↥(alternatingGroup (Fin n))), Nat.card ↥Vv ^ s ≤ 2 ^ 6 ∧
      ∃ F : Subgroup ↥(alternatingGroup (Fin n)),
        F ≤ ⨆ i, Vv.map (MulAut.conj (xs i)).toMonoidHom ∧
          Nonempty (↥F ≃* ↥(alternatingGroup (Fin 9))) :=
  LayerM.perm_gen_nine_of_base hn (fun hV hv hc => CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.LayerM.perm_gen_nine_base_aux hV hv hc) hV₄ hVv hc

end LayerM

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810
