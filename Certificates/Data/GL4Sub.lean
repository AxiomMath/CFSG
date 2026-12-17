module

public import Certificates.Data.A5A7GL42

public section

namespace Certificates.GL4Sub

open Certificates.A5GL42 (Mat4)
open Certificates.A5A7GL42 (Pset)

abbrev GL4 : Type := GL (Fin 4) (ZMod 2)

@[expose] def sg (l : List ℕ) : Subgroup GL4 := Subgroup.closure {g : GL4 | (g : Mat4) ∈ Pset l}

end Certificates.GL4Sub

end

namespace CFSG.KC.Misc.GL4
open Matrix
open scoped commutatorElement
open Certificates.GL4Sub (GL4 sg)

public theorem card_gl4 : Nat.card GL4 = 20160 := by
  rw [Matrix.card_GL_field, ZMod.card]
  decide

end CFSG.KC.Misc.GL4
