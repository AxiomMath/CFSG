module

public import CFSG.ClassicalInvolution.Q3.AE.Wreath
public import Mathlib.Algebra.Field.ZMod

namespace CFSG.ClassicalInvolution.Q3.AE
open Wr
variable {n : ℕ}

public theorem e16m_ofVec_eq_allOnes (u : Fin n → ZMod 2) :
    Wr.ofVec u = Wr.allOnes n ↔ u = fun _ => 1 :=
  ⟨fun h => congrArg Wr.vec h, fun h => by subst h; rfl⟩

end CFSG.ClassicalInvolution.Q3.AE

namespace CFSG.ClassicalInvolution.Q3.AE
open Wr
variable {n : ℕ}

public theorem e16m_ofVec_eq_one (u : Fin n → ZMod 2) : Wr.ofVec u = 1 ↔ u = 0 :=
  ⟨fun h => congrArg Wr.vec h, fun h => by subst h; rfl⟩

end CFSG.ClassicalInvolution.Q3.AE

namespace CFSG.ClassicalInvolution.Sp62Rec.I1
open Equiv
open CFSG.ClassicalInvolution.Q3.AE
open CFSG.ClassicalInvolution.Q3.AE.Wr
set_option maxRecDepth 100000

public theorem ofVec_mul_ofVec (u v : Fin 6 → ZMod 2) : ofVec u * ofVec v = ofVec (u + v) :=
  Wr.ext (funext fun _ => rfl) (mul_one 1)

end CFSG.ClassicalInvolution.Sp62Rec.I1

namespace CFSG.ClassicalInvolution.Q3.TL4.Mdl117
open CFSG.ClassicalInvolution.Q3.AE
open CFSG.ClassicalInvolution.Q3.AE.Wr
variable {n : ℕ}

public theorem ofVec_add (v v' : Fin n → ZMod 2) : ofVec (v + v') = ofVec v * ofVec v' :=
  Wr.ext (funext fun _ => rfl) rfl

end CFSG.ClassicalInvolution.Q3.TL4.Mdl117
