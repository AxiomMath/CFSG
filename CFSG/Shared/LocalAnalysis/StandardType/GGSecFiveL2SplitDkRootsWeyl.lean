module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveL2SplitDefs
import CFSG.LocalAnalysis.StandardType.GGSecFiveL2SplitDkRootsPairs
import CFSG.LocalAnalysis.StandardType.GGSecFiveL2SplitDkRootsWeyl

namespace CFSG.StandardType
open CFSG.LieType.RootSystem
open CFSG.LieType.Universal.Spin

public theorem dot_of_comm {k : ℕ} (hk : 2 ≤ k) {t t' : ggWeylD k} {γ γ' : Fin k → ℤ}
    (h : GGDReflRoot k t γ) (h' : GGDReflRoot k t' γ') (hc : t * t' = t' * t) :
    ggDDot γ γ' = 0 ∨ γ' = γ ∨ γ' = -γ := by
  obtain ⟨w, i, -, hw⟩ := id h
  have key := congrArg (fun g => toStdD k (weylAction (isFiniteType_cartanD k) g
    (weylAction (isFiniteType_cartanD k) w (Pi.single i 1)))) hc
  simp only [weylAction_mul_apply, h.action hk, h'.action hk, hw] at key
  exact ggDReflect_comm_dot (ggDDot_self_of_mem (h.mem (by omega)))
    (ggDDot_self_of_mem (h'.mem (by omega))) key

end CFSG.StandardType
