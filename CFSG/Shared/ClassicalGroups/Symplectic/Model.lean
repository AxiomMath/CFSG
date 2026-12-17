module

public import CFSG.Open.StatedDefs
import CFSG.ClassicalGroups.Symplectic.Model
import CFSG.ClassicalGroups.Symplectic.Perfect

namespace CFSG.Quasithin.MS93.Sp4L
open CFSG.Quasithin
open CFSG.Assembly.LowTwoRank
open CFSG.Quasithin.JonesParshall
open scoped Matrix

public theorem _root_.CFSG.SeitzReduction.F4Pilot.isPerfect_statedSp_two {F : Type} [Field F] (hF : 4 ≤ Nat.card F) :
    Group.IsPerfect (StatedSp 2 F) := by
  have : Group.IsPerfect (TauCeti.GLSymplecticFin 2 F) :=
    CFSG.ClassicalGroups.Symplectic.isPerfect_GLSymplecticFin F 2 (Or.inl (Or.inr hF))
  let e : TauCeti.GLSymplecticFin 2 F ≃* StatedSp 2 F :=
    (TauCeti.GLSymplecticFin.mulEquivGLSymplectic 2 F).trans
      (MulEquiv.subgroupCongr (CFSG.ClassicalGroups.Symplectic.statedSp_eq_GLSymplectic
        (n := 2) (K := F)).symm)
  exact Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective

end CFSG.Quasithin.MS93.Sp4L

namespace CFSG.LocalAnalysis.ComponentInitial.SymplecticSixCover
open Matrix
open CFSG.Assembly.LowTwoRank
variable {K : Type} [Field K]

public theorem isPerfect_statedSp_of_four_le (hK : 4 ≤ Nat.card K) (n : ℕ) :
    Group.IsPerfect (StatedSp n K) := by
  have : Group.IsPerfect (TauCeti.GLSymplecticFin n K) :=
    CFSG.ClassicalGroups.Symplectic.isPerfect_GLSymplecticFin K n (Or.inl (Or.inr hK))
  let e : TauCeti.GLSymplecticFin n K ≃* StatedSp n K :=
    (TauCeti.GLSymplecticFin.mulEquivGLSymplectic n K).trans
      (MulEquiv.subgroupCongr
        (CFSG.ClassicalGroups.Symplectic.statedSp_eq_GLSymplectic (n := n) (K := K)).symm)
  exact Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective

end CFSG.LocalAnalysis.ComponentInitial.SymplecticSixCover
