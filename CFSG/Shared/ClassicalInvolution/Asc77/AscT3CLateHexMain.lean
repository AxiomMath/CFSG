module

public import CFSG.ClassicalInvolution.Asc77.AscT3CIIStmt
public import CFSG.ClassicalInvolution.Asc77.AscT3CLate8AEng
import CFSG.ClassicalInvolution.Asc77.AscT3CLateHexMain
import CFSG.ClassicalInvolution.Asc77.AscT3CLateSwap

namespace CFSG.ClassicalInvolution.Asc77.T3CII
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Asc77.T3
open CFSG.ClassicalInvolution.Disconnected
open CFSG.ClassicalInvolution.Disconnected.AschTight
open scoped commutatorElement
variable {p : ℕ} {f : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {K : Subgroup G} {K' : Subgroup G} {J : Subgroup G} {S : Sylow 2 G} {R : Subgroup G} {R' : Subgroup G} {W : Subgroup G} {V : Subgroup G} {z : G} {t : G}

public theorem Std20.late_toG (d : Std20 p f K K' J S R R' W V z t) :
    Std20G K K' J S R R' W V z t :=
  { toStd20F :=
      { d with
        hyp := d.late_hΩ
        late_ne_inv := d.late_ne_inv
        late_mnorm := mem_normalizer_of_mem_omegaStarNbr d.branch.odd d.hyp d.viol.star d.viol.hzJ
        late_card2 := fun hU hK hR =>
          Sec7.natCard_eq_two_mul_of_mem_USet d.branch.odd d.hyp hU hK hR }
    late_hWc := d.late_hWc
    late_t_mem_W := d.late_t_mem_W
    late_z_mem_W := d.late_z_mem_W
    late_hW := d.late_hW
    late_JW := d.late_JW
    late_exists_swap := d.late_exists_swap
    late_swap_data := fun hu huK => d.late_swap_data hu huK }

end CFSG.ClassicalInvolution.Asc77.T3CII
