module

public import CFSG.Monster.B.Cbar.FourGroupSpin
public import CFSG.Monster.Visible.SignFixed

namespace CFSG.Monster.B.TwoA
open CFSG.Monster
open CFSG.Monster.Code
open CFSG.Monster.Spin
open CFSG.Monster.SpinLattice
open CFSG.Monster.Griess
open CFSG.Monster.Visible
open CFSG.Monster.B
open scoped commutatorElement

public theorem phi0_coordOf_wQ : phi0 (coordOf wQ) = twoΩCls := by
  rw [← toAdd_phi_mk wQ, phi_wQ, Griess.classOf_eq_cls two_omega_mem]
  rfl

end CFSG.Monster.B.TwoA
