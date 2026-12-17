module

public import CFSG.GH74.GLS.IVK.Defs
public import CFSG.GH74.GLS.Stage1.Thm6.Glue.Dihedral

namespace CFSG.GH74.GLS.Stage1.Thm6.Glue.A7

public theorem isFourSubgroup_of_isEA {X : Type} [Group X] {U : Subgroup X} (hU : Dihedral.IsEA U)
    (hc : Nat.card U = 4) : IVK.IsFourSubgroup U := by
  refine ⟨?_, hc⟩
  have hcomm : IsMulCommutative ↥U := ⟨⟨fun a b => Subtype.ext ((hU a a.2).2 b b.2)⟩⟩
  exact { toIsMulCommutative := hcomm
          exponent_dvd_p := Monoid.exponent_dvd_iff_forall_pow_eq_one.2 (fun g => by
            have := (hU g g.2).1
            exact Subtype.ext (by simpa [pow_two] using this)) }

end CFSG.GH74.GLS.Stage1.Thm6.Glue.A7
