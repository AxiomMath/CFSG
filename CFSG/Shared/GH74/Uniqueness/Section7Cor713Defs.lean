module

public import CFSG.GH74.Uniqueness.Section16Stmts
import CFSG.GH74.Uniqueness.Section7Cor713Defs

namespace CFSG.GH74.Uniqueness.Cor166
open Subgroup
variable {X : Type} [Group X] [Finite X] {Z : Set X} {M : Subgroup X} (c : Conf16 Z M)

public theorem B0_le_B : c.B0 ≤ c.B := Cor713.zHull_le _

end CFSG.GH74.Uniqueness.Cor166
