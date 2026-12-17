module

public import CFSG.Sporadic.Fi24.Simple

public section

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

open CFSG.Perm

@[expose] def repWords : Fin 5 → List ℕ :=
  ![[18], [16, 19], [14, 16, 16, 14, 16, 16], [16], [2]]

@[expose] noncomputable def wordElt (w : List ℕ) :
    CFSG.Sporadic.Fi24.J :=
  (w.map (pairG CFSG.Sporadic.Fi24.gs)).prod

@[expose] noncomputable def fi24Rep3 (i : Fin 5) :
    CFSG.Sporadic.Fi24.J :=
  wordElt (repWords i)

@[expose] def Fi24ThreeClasses : Prop :=
  ∀ s : CFSG.Sporadic.Fi24.J, orderOf s = 3 → ∃ i : Fin 5, IsConj s (fi24Rep3 i)

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

end

namespace CFSG.KD.Fi24Pump
open CFSG.Perm
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

public theorem wordElt_cons (l : ℕ) (w : List ℕ) :
    wordElt (l :: w) = pairG CFSG.Sporadic.Fi24.gs l * wordElt w := by
  unfold wordElt
  rw [List.map_cons, List.prod_cons]

end CFSG.KD.Fi24Pump

namespace CFSG.KD.Fi24Ctl3
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

public theorem wordElt_zero : wordElt [0] = CFSG.Sporadic.Fi24.a := by
  simp [wordElt, CFSG.Perm.pairG, CFSG.Sporadic.Fi24.gs_zero]

end CFSG.KD.Fi24Ctl3

namespace CFSG.KD.Fi24Ctl3
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

public theorem wordElt_two : wordElt [2] = CFSG.Sporadic.Fi24.b := by
  simp [wordElt, CFSG.Perm.pairG, CFSG.Sporadic.Fi24.gs_one]

end CFSG.KD.Fi24Ctl3

namespace CFSG.KD.Fi24Pump
open CFSG.Perm
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

public theorem wordElt_append (u v : List ℕ) : wordElt (u ++ v) = wordElt u * wordElt v := by
  unfold wordElt
  rw [List.map_append, List.prod_append]

end CFSG.KD.Fi24Pump
