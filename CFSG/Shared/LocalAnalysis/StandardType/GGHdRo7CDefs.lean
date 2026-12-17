module

public import CFSG.LocalAnalysis.StandardType.GGHdRo7CDefs
public import CFSG.LocalAnalysis.StandardType.GGSecFiveOrthSPerm

namespace CFSG.StandardType.HdRo7C
open CFSG.StandardType.OrthF3

public lemma hdRo7CCoefAux_signChange_mem
    {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) (ZMod 3) V) {i : Fin (n + 1)} (hi : i ≠ 0) :
    C2SP 3 b (ggOrthSignChange b i) := by
  refine ⟨1, fun j => if j = i then -1 else 1, by simp, ?_, ?_, ?_⟩
  · show (if (0 : Fin (n + 1)) = i then -1 else 1) = 1
    rw [ite_eq_right (Ne.symm hi)]
  · intro j
    dsimp only
    by_cases hj : j = i
    · rw [ite_eq_left hj]; right; rfl
    · rw [ite_eq_right hj]; left; rfl
  · intro j
    rw [Equiv.Perm.one_apply]
    show ggOrthSignChange b i (b j) = (if j = i then -1 else 1) • b j
    by_cases hj : j = i
    · rw [hj, ite_eq_left rfl, ggOrthSignChange_apply_self, neg_one_smul]
    · rw [ite_eq_right hj, ggOrthSignChange_apply_of_ne b hj, one_smul]

end CFSG.StandardType.HdRo7C
